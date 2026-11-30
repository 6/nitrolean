//! Definitional equality on values, following `is_def_eq_core` of
//! `type_checker.cpp` step by step.

use crate::env::{DeclKind, Hints};
use crate::expr::{ExprData, ExprNode};
use crate::level::{LevelId, LevelList};

use super::super::tc::R;
use super::super::univ;
use super::Nbe;
use super::val::{Elim, Env, LIMIT, Sp, V, Val};

/// The outcome of one lazy delta step: go on with the reduced pair, no
/// definition left to unfold, or a verdict.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Step {
    Continue,
    Unknown,
    Equal,
    Diff,
}

fn pair(a: V, b: V) -> u64 {
    let (a, b) = if a <= b { (a, b) } else { (b, a) };
    (u64::from(a.0) << 32) | u64::from(b.0)
}

/// Bits of `Nbe::pairs`: found definitionally equal, found not equal,
/// found not equal by the arguments of one head (`same_head_args_equal`), found
/// alike and found not alike by `syn_eq`.
const EQ: u8 = 1;
const NEQ: u8 = 2;
const EQ_FAIL: u8 = 4;
const SYN_OK: u8 = 8;
const SYN_FAIL: u8 = 16;

/// Exact pair facts. Collisions replace the previous entry. Both value ids
/// fit in 24 bits, leaving the low byte free after shifting the key left.
pub(super) struct PairCache {
    slots: Box<[u64; PairCache::SLOTS]>,
}

const _: () = assert!(LIMIT <= 1 << 24 && LIMIT.is_power_of_two());

impl Default for PairCache {
    fn default() -> Self {
        Self {
            slots: vec![0; Self::SLOTS].into_boxed_slice().try_into().unwrap(),
        }
    }
}

impl PairCache {
    const SLOTS: usize = 1 << 14;

    #[inline]
    fn index(key: u64) -> usize {
        crate::hash::hash_front(key, 0) as usize & (Self::SLOTS - 1)
    }

    #[inline]
    fn get(&self, key: u64) -> u8 {
        let slot = self.slots[Self::index(key)];
        if slot >> 8 == key { slot as u8 } else { 0 }
    }

    fn insert(&mut self, key: u64, bit: u8) {
        let slot = &mut self.slots[Self::index(key)];
        let bit = u64::from(bit);
        if *slot >> 8 == key {
            *slot |= bit;
        } else {
            *slot = (key << 8) | bit;
        }
    }

    pub(super) fn clear(&mut self) {
        self.slots.fill(0);
    }
}

/// Minimum work to memoize a failed value comparison.
const SYN_MEMO_MIN: u32 = 4;

/// Which side of a lazy delta step unfolds.
#[derive(Clone, Copy)]
enum Unfold {
    Left,
    Right,
    Both,
}

/// The side to unfold, by the reducibility hints of the definitions at
/// the heads (Lean's `compare`): an abbreviation before anything else,
/// anything before an opaque definition, and of two regular definitions
/// the greater height, as it may unfold to the other. Equal hints unfold
/// both.
fn unfold_order(left: Hints, right: Hints) -> Unfold {
    match (left, right) {
        (Hints::Regular(a), Hints::Regular(b)) => match a.cmp(&b) {
            std::cmp::Ordering::Greater => Unfold::Left,
            std::cmp::Ordering::Less => Unfold::Right,
            std::cmp::Ordering::Equal => Unfold::Both,
        },
        (Hints::Opaque, Hints::Opaque) | (Hints::Abbrev, Hints::Abbrev) => Unfold::Both,
        (Hints::Opaque, _) | (_, Hints::Abbrev) => Unfold::Right,
        (_, Hints::Opaque) | (Hints::Abbrev, _) => Unfold::Left,
    }
}

/// The spine of a neutral value: a constant or a free variable applied.
#[inline]
fn neutral_spine(v: Val) -> Option<Sp> {
    match v {
        Val::Const(_, _, sp) | Val::FVar(_, sp) => Some(sp),
        _ => None,
    }
}

/// The hints of `d`'s value; a constant other than a definition does not
/// unfold, like an opaque one.
fn decl_hints(d: &crate::env::Decl) -> Hints {
    match d.kind {
        DeclKind::Definition { hints, .. } => hints,
        _ => Hints::Opaque,
    }
}

impl Nbe<'_> {
    /// Whether `v` is a binder closure: `Some(true)` for a λ, `Some(false)`
    /// for a Π.
    fn binder_kind(&self, v: V) -> Option<bool> {
        match self.a.get(v) {
            Val::Lam(..) => Some(true),
            Val::Pi(..) | Val::PiInfer(..) => Some(false),
            _ => None,
        }
    }

    fn is_def_eq_binding(&mut self, t: V, s: V) -> R<bool> {
        let mut opened = Vec::new();
        let r = self.is_def_eq_binding_in(t, s, &mut opened);
        for &x in opened.iter().rev() {
            self.pop_fvar(x);
        }
        r
    }

    fn is_def_eq_binding_in(&mut self, mut t: V, mut s: V, opened: &mut Vec<V>) -> R<bool> {
        let lam = self.binder_kind(t) == Some(true);
        loop {
            let (tterm, senv_term) = match (self.a.get(t), self.a.get(s)) {
                (Val::Lam(a, ..), Val::Lam(b, ..)) => (a, b),
                (Val::Pi(a, ..) | Val::PiInfer(a, ..), Val::Pi(b, ..) | Val::PiInfer(b, ..)) => {
                    (a, b)
                }
                _ => break,
            };
            let td = self.binder_dom(t);
            let sd = self.binder_dom(s);
            if td != sd && !self.is_def_eq(td, sd)? {
                return Ok(false);
            }
            let (sn, sbi) = match self.st.node(senv_term) {
                ExprNode::Lam(bi, n, ..) | ExprNode::Pi(bi, n, ..) => (n, bi),
                _ => unreachable!(),
            };
            let uses = self.body_uses_var(t) || self.body_uses_var(s);
            let _ = tterm;
            let x = if uses {
                let x = self.push_fvar(sn, sd, None, sbi);
                opened.push(x);
                x
            } else {
                // Not referenced: any closed value will do (Lean: `dontcare`).
                self.a.mk(Val::Sort(LevelId::ZERO))
            };
            t = self.instantiate(t, x)?;
            s = self.instantiate(s, x)?;
            t = self.force(t);
            s = self.force(s);
            let same = match (self.binder_kind(t), self.binder_kind(s)) {
                (Some(a), Some(b)) => a == b && a == lam,
                _ => false,
            };
            if !same {
                break;
            }
        }
        self.is_def_eq(t, s)
    }

    pub fn is_def_eq_level(&mut self, a: LevelId, b: LevelId) -> bool {
        if a == b {
            return true;
        }
        let k = if a < b { (a, b) } else { (b, a) };
        if let Some(&r) = self.level_eq.get(&k) {
            return r;
        }
        let r = univ::equiv(&mut self.st, a, b);
        self.level_eq.insert(k, r);
        r
    }

    pub fn is_def_eq_levels(&mut self, a: LevelList, b: LevelList) -> bool {
        if a == b {
            return true;
        }
        let len = self.st.list(a).len();
        if len != self.st.list(b).len() {
            return false;
        }
        for i in 0..len {
            let x = self.st.list(a)[i];
            let y = self.st.list(b)[i];
            if !self.is_def_eq_level(x, y) {
                return false;
            }
        }
        true
    }

    /// What is known of `t` and `s` (bits `EQ` and the others).
    #[inline]
    fn pf(&self, t: V, s: V) -> u8 {
        self.pairs.get(pair(t, s))
    }

    /// Record `bit` for the pair `t`, `s` (in either order).
    fn pset(&mut self, t: V, s: V, bit: u8) {
        self.pairs.insert(pair(t, s), bit);
    }

    /// Whether `v` is a `Nat` or `String` literal.
    fn is_lit(v: &Val) -> bool {
        matches!(v, Val::Nat(..) | Val::NatBig(_) | Val::Str(_))
    }

    /// Lean's `quick_is_def_eq`: a verdict from what is known of the pair,
    /// a structural comparison, binders, sorts or literals, without
    /// reduction; `None` if none applies.
    fn quick_is_def_eq(&mut self, t: V, s: V) -> R<Option<bool>> {
        if t == s {
            return Ok(Some(true));
        }
        let known = self.pf(t, s);
        self.quick_known(t, s, known)
    }

    /// `quick_is_def_eq` of two different values, with what is `known` of
    /// them.
    fn quick_known(&mut self, t: V, s: V, known: u8) -> R<Option<bool>> {
        if known & EQ != 0 {
            return Ok(Some(true));
        }
        if self.syn_eq_known(t, s, known) {
            return Ok(Some(true));
        }
        let (nt, ns) = (self.a.get(t), self.a.get(s));
        Ok(match (nt, ns) {
            (Val::Lam(..), Val::Lam(..))
            | (Val::Pi(..) | Val::PiInfer(..), Val::Pi(..) | Val::PiInfer(..)) => {
                Some(self.is_def_eq_binding(t, s)?)
            }
            (Val::Sort(a), Val::Sort(b)) => Some(self.is_def_eq_level(a, b)),
            // Literals are canonical: equal values have equal ids.
            _ if Self::is_lit(&nt) && Self::is_lit(&ns) => Some(false),
            _ => None,
        })
    }

    /// The offset of the trailing arguments, past the last projection.
    fn trailing_args_start(&self, sp: Sp, len: u32) -> u32 {
        if self.a.sp_has_proj(sp) {
            for i in (0..len).rev() {
                if matches!(self.a.sp_elim(sp, i), Elim::Proj(..)) {
                    return i + 1;
                }
            }
        }
        0
    }

    /// Whether the term `d`, under binders whose domains are `ctx`
    /// (innermost last), is surely a proposition by its form alone: a Π
    /// into one, or a constant or bound variable applied to as many
    /// arguments as its type has Π binders, ending in `Prop`.
    fn surely_prop(&mut self, d: crate::expr::ExprId, ctx: &mut Vec<crate::expr::ExprId>) -> bool {
        use crate::expr::ExprNode;
        match self.st.node(d) {
            ExprNode::Pi(_, _, a, b) => {
                ctx.push(a);
                let r = self.surely_prop(b, ctx);
                ctx.pop();
                r
            }
            _ => {
                let mut f = d;
                let mut k = 0;
                while let ExprNode::App(g, _) = self.st.node(f) {
                    f = g;
                    k += 1;
                }
                let ty = match self.st.node(f) {
                    ExprNode::Const(n, _) => match self.find(n) {
                        Some(c) => {
                            // `autoParam T stx`, `optParam T v`: as `T`.
                            if let Some(j) = self.returns_param(&c, k) {
                                let mut a = d;
                                for _ in 0..k - 1 - j {
                                    let ExprNode::App(g, _) = self.st.node(a) else {
                                        return false;
                                    };
                                    a = g;
                                }
                                let ExprNode::App(_, x) = self.st.node(a) else {
                                    return false;
                                };
                                return self.surely_prop(x, ctx);
                            }
                            c.ty
                        }
                        None => return false,
                    },
                    ExprNode::BVar(j) => match (ctx.len() as u32).checked_sub(j + 1) {
                        Some(i) => ctx[i as usize],
                        None => return false,
                    },
                    _ => return false,
                };
                let mut t = ty;
                for _ in 0..k {
                    match self.st.node(t) {
                        ExprNode::Pi(_, _, _, b) => t = b,
                        _ => return false,
                    }
                }
                matches!(self.st.node(t), ExprNode::Sort(l) if l == crate::level::LevelId::ZERO)
            }
        }
    }

    /// If `c` is a definition `fun x_0 ... x_(k-1) => x_j` (as `autoParam`
    /// and `optParam` are), `j`.
    fn returns_param(&self, c: &crate::env::Decl, k: u32) -> Option<u32> {
        let DeclKind::Definition { value, .. } = c.kind else {
            return None;
        };
        if crate::env::is_lazy(value) {
            return None;
        }
        let mut e = value;
        let mut n = 0;
        while let ExprNode::Lam(_, _, _, b) = self.st.node(e) {
            e = b;
            n += 1;
        }
        match self.st.node(e) {
            ExprNode::BVar(i) if n == k && i < n => Some(n - 1 - i),
            _ => None,
        }
    }

    /// The argument positions (below 64) of constant `n` whose declared
    /// types are surely propositions.
    fn prop_positions(&mut self, n: crate::name::NameId) -> u64 {
        if let Some(&m) = self.prop_pos.get(&n) {
            return m;
        }
        let Some(d) = self.find(n) else {
            return 0;
        };
        use crate::expr::ExprNode;
        let mut ctx = Vec::new();
        let mut m = 0u64;
        let mut t = d.ty;
        let mut i = 0;
        while let ExprNode::Pi(_, _, a, b) = self.st.node(t) {
            if i >= 64 {
                break;
            }
            if self.surely_prop(a, &mut ctx) {
                m |= 1 << i;
            }
            ctx.push(a);
            t = b;
            i += 1;
        }
        self.prop_pos.insert(n, m);
        m
    }

    /// The argument positions (below 63) the value of the definition at
    /// the head of `t` does not read: its body past its leading lambdas
    /// does not mention them.
    fn unused_positions(&mut self, t: V) -> u64 {
        let Val::Const(n, _, _) = self.a.get(t) else {
            return 0;
        };
        if let Some(&m) = self.unused_pos.get(&n) {
            return m;
        }
        let m = match self.is_delta(t) {
            Some(d) if matches!(d.kind, DeclKind::Definition { .. }) => match self.unfold_value(&d)
            {
                Some(value) => {
                    let mut body = value;
                    let mut k = 0u32;
                    while let ExprNode::Lam(_, _, _, b) = self.st.node(body) {
                        body = b;
                        k += 1;
                    }
                    let used = self.used_bvars(body);
                    let mut m = 0u64;
                    for i in 0..k.min(63) {
                        let j = k - 1 - i;
                        if j < 63 && used & 1 << j == 0 {
                            m |= 1 << i;
                        }
                    }
                    m
                }
                None => 0,
            },
            _ => 0,
        };
        self.unused_pos.insert(n, m);
        m
    }

    /// Whether the applications `t` and `s` of constants have equal spines,
    /// compared from the last argument. For one constant, arguments that are
    /// proofs (`prop_positions`) or that its value does not read
    /// (`unused_positions`) are not compared.
    fn is_def_eq_args(&mut self, t: V, s: V) -> R<bool> {
        let (Val::Const(n, _, tsp), Val::Const(n_r, _, ssp)) = (self.a.get(t), self.a.get(s))
        else {
            return Ok(false);
        };
        // Same constant: a proof argument need not be compared, as the
        // arguments before it are (by induction from the left) equal, so
        // its type is the same proposition on both sides.
        let props = if n == n_r && !self.a.sp_has_proj(tsp) && !self.a.sp_has_proj(ssp) {
            self.prop_positions(n)
        } else {
            0
        };
        // Both sides unfold (the callers' heads are one definition at equal
        // levels) to its body, which does not read some arguments.
        let skip = if n == n_r {
            props | self.unused_positions(t)
        } else {
            props
        };
        let len = self.a.sp_len(tsp);
        if len != self.a.sp_len(ssp) {
            return Ok(false);
        }
        for pos in (0..len).rev() {
            let te = self.a.sp_elim(tsp, pos);
            let se = self.a.sp_elim(ssp, pos);
            match (te, se) {
                (Elim::Arg(_), Elim::Arg(_)) if pos < 64 && skip & 1 << pos != 0 => {}
                (Elim::Arg(a), Elim::Arg(b)) => {
                    if !self.is_def_eq(a, b)? {
                        return Ok(false);
                    }
                }
                _ => return Ok(false),
            }
        }
        Ok(true)
    }

    /// η for functions: a λ `t` and a value `s` that is not one are equal
    /// if the body of `t` equals `s` applied, under a new free variable.
    fn try_eta_expansion_core(&mut self, t: V, s: V) -> R<bool> {
        if self.binder_kind(t) == Some(true) && self.binder_kind(s) != Some(true) {
            let st_ = self.infer_value(s)?;
            let s_type = self.whnf(st_)?;
            let (Val::Pi(pt, ..) | Val::PiInfer(pt, ..)) = self.a.get(s_type) else {
                return Ok(false);
            };
            let (n, bi) = match self.st.node(pt) {
                ExprNode::Pi(bi, n, ..) | ExprNode::Lam(bi, n, ..) => (n, bi),
                _ => unreachable!(),
            };
            let d = self.binder_dom(s_type);
            let td = self.binder_dom(t);
            if td != d && !self.is_def_eq(td, d)? {
                return Ok(false);
            }
            let x = self.push_fvar(n, d, None, bi);
            let r = self.instantiate(t, x).and_then(|tb| {
                let sb = self.apply(s, x);
                self.is_def_eq(tb, sb)
            });
            self.pop_fvar(x);
            r
        } else {
            Ok(false)
        }
    }

    /// `try_eta_expansion_core` either way round.
    fn try_eta_expansion(&mut self, t: V, s: V) -> R<bool> {
        Ok(self.try_eta_expansion_core(t, s)? || self.try_eta_expansion_core(s, t)?)
    }

    /// η for structures: `s` a fully applied constructor of a structure that
    /// is not recursive, `t` of the same type, and each field of `s` equal
    /// to the projection of `t`.
    fn try_eta_struct_core(&mut self, t: V, s: V) -> R<bool> {
        let Val::Const(fname, _, ssp) = self.a.get(s) else {
            return Ok(false);
        };
        let Some(d) = self.find(fname) else {
            return Ok(false);
        };
        let DeclKind::Constructor {
            induct,
            num_params,
            num_fields,
            ..
        } = d.kind
        else {
            return Ok(false);
        };
        let mut s_args = Vec::new();
        if !self.a.args(ssp, &mut s_args) || s_args.len() != (num_params + num_fields) as usize {
            return Ok(false);
        }
        if !self.is_non_rec_structure(induct) {
            return Ok(false);
        }
        let tt = self.infer_value(t)?;
        let ts = self.infer_value(s)?;
        if !self.is_def_eq(tt, ts)? {
            return Ok(false);
        }
        // A proof field need not be compared: with the types and the fields
        // before it equal, both sides are proofs of one proposition.
        let props = self.prop_positions(fname);
        for (i, &a) in s_args.iter().enumerate().skip(num_params as usize) {
            if i < 64 && props & 1 << i != 0 {
                continue;
            }
            let p = self.proj(t, induct, (i - num_params as usize) as u32);
            if !self.is_def_eq(p, a)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// `try_eta_struct_core` either way round.
    fn try_eta_struct(&mut self, t: V, s: V) -> R<bool> {
        Ok(self.try_eta_struct_core(t, s)? || self.try_eta_struct_core(s, t)?)
    }

    /// Both neutrals end in arguments: compare what comes before them and
    /// the arguments, pairwise.
    fn is_def_eq_app(&mut self, t: V, s: V) -> R<bool> {
        let (th, tsp, sh, ssp) = match (self.a.get(t), self.a.get(s)) {
            (Val::Const(n_l, l_l, sp1), Val::Const(n_r, l_r, sp2)) => (
                Val::Const(n_l, l_l, Sp::NIL),
                sp1,
                Val::Const(n_r, l_r, Sp::NIL),
                sp2,
            ),
            (Val::FVar(k_l, sp1), Val::FVar(k_r, sp2)) => {
                (Val::FVar(k_l, Sp::NIL), sp1, Val::FVar(k_r, Sp::NIL), sp2)
            }
            (Val::Const(n_l, l_l, sp1), Val::FVar(k_r, sp2)) => (
                Val::Const(n_l, l_l, Sp::NIL),
                sp1,
                Val::FVar(k_r, Sp::NIL),
                sp2,
            ),
            (Val::FVar(k_l, sp1), Val::Const(n_r, l_r, sp2)) => (
                Val::FVar(k_l, Sp::NIL),
                sp1,
                Val::Const(n_r, l_r, Sp::NIL),
                sp2,
            ),
            _ => return Ok(false),
        };
        let tl = self.a.sp_len(tsp);
        let sl = self.a.sp_len(ssp);
        let ti = self.trailing_args_start(tsp, tl);
        let si = self.trailing_args_start(ssp, sl);
        let len = tl - ti;
        if len == 0 || len != sl - si {
            return Ok(false);
        }
        let tpre = if ti == 0 {
            Sp::NIL
        } else {
            self.a.sp_prefix(tsp, ti)
        };
        let spre = if si == 0 {
            Sp::NIL
        } else {
            self.a.sp_prefix(ssp, si)
        };
        if th != sh || tpre != spre {
            let tf = self.with_spine(th, tpre);
            let sf = self.with_spine(sh, spre);
            if !self.is_def_eq(tf, sf)? {
                return Ok(false);
            }
        }
        // The heads are equal, so (as in `is_def_eq_args`) proof arguments
        // of the same constant at the same levels need no comparison.
        let props = match (th, sh) {
            (Val::Const(n_l, l_l, _), Val::Const(n_r, l_r, _))
                if n_l == n_r && l_l == l_r && tpre == Sp::NIL && spre == Sp::NIL =>
            {
                self.prop_positions(n_l)
            }
            _ => 0,
        };
        for i in 0..len {
            if i < 64 && props & 1 << i != 0 {
                continue;
            }
            let (Elim::Arg(a), Elim::Arg(b)) =
                (self.a.sp_elim(tsp, ti + i), self.a.sp_elim(ssp, si + i))
            else {
                unreachable!("trailing arguments")
            };
            if !self.is_def_eq(a, b)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn with_spine(&mut self, head: Val, sp: Sp) -> V {
        match head {
            Val::Const(n, l, _) => self.a.mk(Val::Const(n, l, sp)),
            Val::FVar(k, _) => self.a.mk(Val::FVar(k, sp)),
            _ => unreachable!(),
        }
    }

    fn is_def_eq_proof_irrel(&mut self, t: V, s: V) -> R<Option<bool>> {
        if self.surely_not_proof(t) {
            return Ok(None);
        }
        let tt = self.infer_value(t)?;
        if !self.is_prop(tt)? {
            return Ok(None);
        }
        let ts = self.infer_value(s)?;
        Ok(Some(self.is_def_eq(tt, ts)?))
    }

    /// Whether `t` is no proof by its head constant's declared type alone:
    /// past its arguments that type ends in a sort, or in an application
    /// of a constant whose type ends in a sort that is never `Prop`.
    fn surely_not_proof(&mut self, t: V) -> bool {
        let (c, sp) = match self.a.get(t) {
            Val::Const(c, _, sp) => (c, sp),
            // Types and literals.
            Val::Sort(_) | Val::Pi(..) | Val::Nat(..) | Val::NatBig(_) | Val::Str(_) => {
                return true;
            }
            _ => return false,
        };
        if self.a.sp_has_proj(sp) {
            return false;
        }
        let k = self.a.sp_len(sp);
        if let Some(&r) = self.not_proof.get(&(c, k)) {
            return r;
        }
        let r = self.not_proof_by_type(c, k);
        self.not_proof.insert((c, k), r);
        r
    }

    fn not_proof_by_type(&self, c: crate::name::NameId, k: u32) -> bool {
        let Some(d) = self.find(c) else {
            return false;
        };
        let mut e = d.ty;
        let mut doms = Vec::new();
        while let ExprNode::Pi(_, _, dom, b) = self.st.node(e) {
            doms.push(dom);
            e = b;
        }
        if doms.len() < k as usize {
            return false;
        }
        while let ExprNode::App(f, _) = self.st.node(e) {
            e = f;
        }
        let head = match self.st.node(e) {
            ExprNode::Sort(_) => return true,
            ExprNode::Const(h, _) => h,
            // A variable of the telescope whose type is a sort, never `Prop`.
            ExprNode::BVar(j) if (j as usize) < doms.len() => {
                let mut t = doms[doms.len() - 1 - j as usize];
                while let ExprNode::Pi(_, _, _, b) = self.st.node(t) {
                    t = b;
                }
                return matches!(self.st.node(t), ExprNode::Sort(l) if univ::is_not_zero(&self.st, l));
            }
            _ => return false,
        };
        let Some(hd) = self.find(head) else {
            return false;
        };
        let mut e = hd.ty;
        while let ExprNode::Pi(_, _, _, b) = self.st.node(e) {
            e = b;
        }
        matches!(self.st.node(e), ExprNode::Sort(l) if univ::is_not_zero(&self.st, l))
    }

    /// Lean's `try_unfold_proj_app`: `e` reduced by core reduction if it is
    /// a neutral value whose spine has a projection, and that changes it.
    fn try_unfold_proj_app(&mut self, e: V) -> R<Option<V>> {
        let Some(sp) = neutral_spine(self.a.get(e)) else {
            return Ok(None);
        };
        if self.a.sp_has_proj(sp) {
            let n = self.whnf_core(e, false, false)?;
            return Ok((n != e).then_some(n));
        }
        Ok(None)
    }

    /// Whether to compare the arguments of `d`'s two applications (spines
    /// `a` and `b`) before unfolding both. It pays unless `d` only hands its
    /// arguments to an eliminator (`elim_headed`) and the spines disagree
    /// at a position where the eliminator could compute: there both sides
    /// unfold anyway, and the comparison is spent work. A free variable
    /// application or a λ closure stays as it is under an eliminator, so a
    /// disagreement there does not count.
    fn worth_probing_args(&mut self, d: &crate::env::Decl, a: Sp, b: Sp) -> bool {
        if !self.elim_headed(d.name) {
            return true;
        }
        let n = self.a.sp_len(a).min(self.a.sp_len(b));
        (0..n).all(|i| match (self.a.sp_elim(a, i), self.a.sp_elim(b, i)) {
            (Elim::Arg(x), Elim::Arg(y)) => x == y || (self.inert(x) && self.inert(y)),
            (x, y) => x == y,
        })
    }

    /// Whether an eliminator leaves `v` as it is: an application of a free
    /// variable, or a λ.
    fn inert(&self, v: V) -> bool {
        matches!(self.a.get(v), Val::FVar(..) | Val::Lam(..))
    }

    /// Whether the definition `n`, under its λs, is an application of a
    /// recursor, directly or through a chain of at most `ELIM_HOPS`
    /// definitions each of whose values is such an application of the next.
    fn elim_headed(&mut self, n: crate::name::NameId) -> bool {
        if let Some(&r) = self.elim_heads.get(&n) {
            return r;
        }
        let mut cur = n;
        let mut r = false;
        // A constant not visible yet may be later: no answer is kept then.
        let mut keep = true;
        for _ in 0..=ELIM_HOPS {
            let Some(d) = self.find(cur) else {
                keep = false;
                break;
            };
            if !matches!(d.kind, DeclKind::Definition { .. }) {
                break;
            }
            let Some(mut e) = self.unfold_value(&d) else {
                break;
            };
            while let ExprNode::Lam(_, _, _, body) = self.st.node(e) {
                e = body;
            }
            while let ExprNode::App(f, _) = self.st.node(e) {
                e = f;
            }
            let ExprNode::Const(h, _) = self.st.node(e) else {
                break;
            };
            match self.find(h).map(|hd| hd.kind) {
                Some(DeclKind::Recursor { .. }) => {
                    r = true;
                    break;
                }
                Some(DeclKind::Definition { .. }) if h != cur => cur = h,
                None => {
                    keep = false;
                    break;
                }
                _ => break,
            }
        }
        if keep {
            self.elim_heads.insert(n, r);
        }
        r
    }

    /// One step of lazy delta reduction (Lean's `lazy_delta_reduction_step`)
    /// on values in weak head normal form for core reduction, or prefixes of
    /// neutral values. `Unknown` if neither head is a definition to unfold;
    /// else the side with the greater height unfolds (both, at equal heights)
    /// and the step ends with `quick_is_def_eq` on the result.
    fn lazy_delta_reduction_step(&mut self, t: &mut V, s: &mut V) -> R<Step> {
        self.tick()?;
        self.decl_steps = self.decl_steps.saturating_add(1);
        let dt = self.delta_definition_forced(*t);
        let ds = self.delta_definition_forced(*s);
        match (dt, ds) {
            (None, None) => return Ok(Step::Unknown),
            (Some(dt), None) => self.unfold_against(t, dt, s)?,
            (None, Some(ds)) => self.unfold_against(s, ds, t)?,
            (Some(dt), Some(ds)) => match unfold_order(decl_hints(dt), decl_hints(ds)) {
                Unfold::Left => *t = self.unfold_cheap(*t, dt)?,
                Unfold::Right => *s = self.unfold_cheap(*s, ds)?,
                Unfold::Both => {
                    if dt.name == ds.name && self.same_head_args_equal(*t, *s, dt)? {
                        return Ok(Step::Equal);
                    }
                    *t = self.unfold_cheap(*t, dt)?;
                    *s = self.unfold_cheap(*s, ds)?;
                }
            },
        }
        Ok(match self.quick_is_def_eq(*t, *s)? {
            Some(true) => Step::Equal,
            Some(false) => Step::Diff,
            None => Step::Continue,
        })
    }

    /// The step where only `v` has a definition `d` at its head: the other
    /// side `other` is first reduced if it is a projection application
    /// (Lean's `try_unfold_proj_app`), else `v` unfolds.
    #[inline]
    fn unfold_against(&mut self, v: &mut V, d: &crate::env::Decl, other: &mut V) -> R<()> {
        match self.try_unfold_proj_app(*other)? {
            Some(o) => *other = o,
            None => *v = self.unfold_cheap(*v, d)?,
        }
        Ok(())
    }

    /// Whether two applications `t` and `s` of the one definition `d`, about
    /// to unfold both, are equal by their levels and arguments alone. A
    /// pair once found not to be (`EQ_FAIL`) is not compared again. Lean
    /// compares the arguments of regular definitions only; those of an
    /// abbreviation (an instance, a projection function) often agree as
    /// well, so they are compared too when `worth_probing_args` says so,
    /// within `ARGS_PROBE` steps.
    fn same_head_args_equal(&mut self, t: V, s: V, d: &crate::env::Decl) -> R<bool> {
        let (Val::Const(_, lt, tsp), Val::Const(_, ls, ssp)) = (self.a.get(t), self.a.get(s))
        else {
            return Ok(false);
        };
        if tsp == Sp::NIL || ssp == Sp::NIL || self.pf(t, s) & EQ_FAIL != 0 {
            return Ok(false);
        }
        if matches!(decl_hints(d), Hints::Regular(_)) {
            if self.is_def_eq_levels(lt, ls) && self.is_def_eq_args(t, s)? {
                return Ok(true);
            }
        } else {
            if !self.is_def_eq_levels(lt, ls) || !self.worth_probing_args(d, tsp, ssp) {
                return Ok(false);
            }
            if self.attempt(ARGS_PROBE, |nb| nb.is_def_eq_args(t, s))? == Some(true) {
                return Ok(true);
            }
        }
        self.pset(t, s, EQ_FAIL);
        Ok(false)
    }

    /// Whether `t` is the literal `0` or the constant `Nat.zero`.
    fn is_nat_zero(&self, t: V) -> bool {
        match self.a.get(t) {
            Val::Const(n, ls, Sp::NIL) => Some(n) == self.ext.nat_zero && ls == LevelList::EMPTY,
            Val::Nat(0, 0) => true,
            _ => false,
        }
    }

    /// The predecessor of `t` if `t` is a nonzero literal or `Nat.succ`
    /// applied to one argument.
    fn is_nat_succ(&mut self, t: V) -> Option<V> {
        match self.a.get(t) {
            Val::Nat(lo, hi) => {
                let v = (hi as u64) << 32 | lo as u64;
                (v != 0).then(|| self.nat_u64(v - 1))
            }
            Val::NatBig(b) => {
                let v = self.big(b) - 1u32;
                Some(self.nat(v))
            }
            Val::Const(n, ls, sp)
                if Some(n) == self.ext.nat_succ
                    && ls == LevelList::EMPTY
                    && self.a.sp_len(sp) == 1 =>
            {
                match self.a.sp_elim(sp, 0) {
                    Elim::Arg(a) => Some(a),
                    Elim::Proj(..) => None,
                }
            }
            _ => None,
        }
    }

    /// Lean's `is_def_eq_offset`: two zeros are equal, two successors are
    /// equal as their predecessors are; anything else is left to the caller.
    fn is_def_eq_offset(&mut self, t: V, s: V) -> R<Option<bool>> {
        if self.ext.nat.is_none() {
            return Ok(None);
        }
        if self.is_nat_zero(t) && self.is_nat_zero(s) {
            return Ok(Some(true));
        }
        if let Some(pt) = self.is_nat_succ(t)
            && let Some(ps) = self.is_nat_succ(s)
        {
            return Ok(Some(self.is_def_eq(pt, ps)?));
        }
        Ok(None)
    }

    /// Lean's `lazy_delta_reduction`: unfold definitions on either side,
    /// trying `Nat` offsets and literal arithmetic before each step, until
    /// a verdict or no definition is left at either head (`None`, with `t`
    /// and `s` the pair reached).
    fn lazy_delta_reduction(&mut self, t: &mut V, s: &mut V) -> R<Option<bool>> {
        loop {
            if let Some(r) = self.is_def_eq_offset(*t, *s)? {
                return Ok(Some(r));
            }
            if (!self.a.has_fvar(*t) && !self.a.has_fvar(*s)) || self.eager {
                if let Some(tv) = self.reduce_nat(*t)? {
                    return Ok(Some(self.is_def_eq(tv, *s)?));
                } else if let Some(sv) = self.reduce_nat(*s)? {
                    return Ok(Some(self.is_def_eq(*t, sv)?));
                }
            }
            match self.lazy_delta_reduction_step(t, s)? {
                Step::Continue => {}
                Step::Unknown => return Ok(None),
                Step::Equal => return Ok(Some(true)),
                Step::Diff => return Ok(Some(false)),
            }
        }
    }

    /// Lean's `lazy_delta_proj_reduction`: the structures `t` and `s` of two
    /// projections onto field `idx` of `sname` unfold step by step until a
    /// step finds them equal (`true`), or no definition is left or a step
    /// finds them different. Then the fields, if both project, else the
    /// structures reached are compared.
    fn lazy_delta_proj_reduction(
        &mut self,
        t: &mut V,
        s: &mut V,
        sname: crate::name::NameId,
        idx: u32,
    ) -> R<bool> {
        loop {
            match self.lazy_delta_reduction_step(t, s)? {
                Step::Continue => {}
                Step::Equal => return Ok(true),
                Step::Unknown | Step::Diff => {
                    if let Some(t_r) = self.reduce_proj_core(*t, sname, idx)?
                        && let Some(s_r) = self.reduce_proj_core(*s, sname, idx)?
                    {
                        return self.is_def_eq(t_r, s_r);
                    }
                    return self.is_def_eq(*t, *s);
                }
            }
        }
    }

    /// A string literal `t` against `String.ofList` applied: the literal
    /// as constructors, compared with `s`.
    fn try_string_lit_expansion_core(&mut self, t: V, s: V) -> R<Option<bool>> {
        let Some(x) = self.ext.string() else {
            return Ok(None);
        };
        let of_list = x.of_list;
        if let Val::Str(_) = self.a.get(t)
            && let Val::Const(n, ls, sp) = self.a.get(s)
            && n == of_list
            && ls == LevelList::EMPTY
            && self.a.sp_len(sp) == 1
            && !self.a.sp_has_proj(sp)
        {
            let c = self.string_lit_to_constructor(t)?;
            let c = self.whnf(c)?;
            return Ok(Some(self.is_def_eq(c, s)?));
        }
        Ok(None)
    }

    /// `try_string_lit_expansion_core` either way round.
    fn try_string_lit_expansion(&mut self, t: V, s: V) -> R<Option<bool>> {
        if let Some(r) = self.try_string_lit_expansion_core(t, s)? {
            return Ok(Some(r));
        }
        self.try_string_lit_expansion_core(s, t)
    }

    /// Lean's `is_def_eq_unit_like`: values of a structure that is not
    /// recursive and has a constructor without fields are equal when their
    /// types are.
    fn is_def_eq_unit_like(&mut self, t: V, s: V) -> R<bool> {
        let tt = self.infer_value(t)?;
        let t_type = self.whnf(tt)?;
        let Some((i, _, _)) = self.head_const(t_type) else {
            return Ok(false);
        };
        if !self.is_non_rec_structure(i) {
            return Ok(false);
        }
        let Some(c) = self.first_ctor(i) else {
            return Ok(false);
        };
        match self.get(c)?.kind {
            DeclKind::Constructor { num_fields: 0, .. } => {}
            _ => return Ok(false),
        }
        let ts = self.infer_value(s)?;
        self.is_def_eq(t_type, ts)
    }

    /// Whether `e` is the constant `Bool.true`.
    fn is_bool_true(&self, e: V) -> bool {
        matches!(self.a.get(e), Val::Const(n, ls, Sp::NIL) if Some(n) == self.ext.bool_true && ls == LevelList::EMPTY)
    }

    /// The spine and field of a neutral ending in a projection.
    fn proj_tail(&self, head: Val) -> Option<(Sp, u32, crate::name::NameId, u32)> {
        let sp = neutral_spine(head)?;
        if sp == Sp::NIL {
            return None;
        }
        let prefix_len = self.a.sp_len(sp) - 1;
        match self.a.sp_elim(sp, prefix_len) {
            Elim::Proj(s, i) => Some((sp, prefix_len, s, i)),
            _ => None,
        }
    }

    /// Compare values that have already been forced.
    fn is_def_eq_forced(&mut self, t: V, s: V, known: u8) -> R<bool> {
        let quick = self.quick_known(t, s, known)?;
        if let Some(r) = quick {
            return Ok(r);
        }
        if (!self.a.has_fvar(t) || self.eager) && self.is_bool_true(s) {
            let w = self.whnf(t)?;
            if self.is_bool_true(w) {
                return Ok(true);
            }
        }
        let tn = self.whnf_core(t, false, true)?;
        let sn = self.whnf_core(s, false, true)?;
        let changed = (tn, sn) != (t, s);
        if changed && let Some(r) = self.quick_is_def_eq(tn, sn)? {
            return Ok(r);
        }
        let equal = self.is_def_eq_after_whnf(tn, sn)?;
        if equal && changed {
            self.pset(tn, sn, EQ);
        }
        Ok(equal)
    }

    /// The rest of Lean's `is_def_eq_core`, past core reduction: proof
    /// irrelevance, lazy delta reduction, then same heads, projections,
    /// applications, η and the special cases.
    fn is_def_eq_after_whnf(&mut self, mut tn: V, mut sn: V) -> R<bool> {
        if let Some(r) = self.is_def_eq_proof_irrel(tn, sn)? {
            return Ok(r);
        }
        if let Some(r) = self.lazy_delta_reduction(&mut tn, &mut sn)? {
            return Ok(r);
        }
        let (th, sh) = (self.a.get(tn), self.a.get(sn));
        match (th, sh) {
            (Val::Const(a, la, Sp::NIL), Val::Const(b, lb, Sp::NIL))
                if a == b && self.is_def_eq_levels(la, lb) =>
            {
                return Ok(true);
            }
            (Val::FVar(a, Sp::NIL), Val::FVar(b, Sp::NIL)) if a == b => return Ok(true),
            _ => {}
        }
        if let Some((tsp, tlen, sa, ia)) = self.proj_tail(th)
            && let Some((ssp, slen, sb, ib)) = self.proj_tail(sh)
            && sa == sb
            && ia == ib
        {
            let tpre = self.a.sp_prefix(tsp, tlen);
            let mut tc = self.with_spine(th, tpre);
            let spre = self.a.sp_prefix(ssp, slen);
            let mut sc = self.with_spine(sh, spre);
            if self.lazy_delta_proj_reduction(&mut tc, &mut sc, sa, ia)? {
                return Ok(true);
            }
        }
        let tnn = self.whnf_core(tn, false, false)?;
        let snn = self.whnf_core(sn, false, false)?;
        if tnn != tn || snn != sn {
            return self.is_def_eq(tnn, snn);
        }
        if self.is_def_eq_app(tn, sn)? {
            return Ok(true);
        }
        if self.try_eta_expansion(tn, sn)? {
            return Ok(true);
        }
        if self.try_eta_struct(tn, sn)? {
            return Ok(true);
        }
        if let Some(r) = self.try_string_lit_expansion(tn, sn)? {
            return Ok(r);
        }
        self.is_def_eq_unit_like(tn, sn)
    }

    #[inline]
    pub fn is_def_eq(&mut self, t: V, s: V) -> R<bool> {
        if t == s {
            return Ok(true);
        }
        self.is_def_eq_memo(t, s)
    }

    /// `is_def_eq` of two different values.
    #[inline(never)]
    fn is_def_eq_memo(&mut self, t: V, s: V) -> R<bool> {
        let known = self.pf(t, s);
        if known & NEQ != 0 {
            return Ok(false);
        }
        if known & (EQ | SYN_OK) != 0 {
            return Ok(true);
        }
        // In a heavy declaration, also remember results by the terms the
        // values stand for: different values (a thunk and its value, say,
        // inside them) often stand for one term, and then compare alike.
        let named = if self.decl_steps > HEAVY_STEPS && self.a.len() > NAMES_AFTER {
            match (self.name(t), self.name(s)) {
                (Some(a), Some(b)) => {
                    if a == b {
                        return Ok(true);
                    }
                    let k = if a.0 <= b.0 { (a, b) } else { (b, a) };
                    if let Some(&r) = self.name_eq.get(&k) {
                        return Ok(r);
                    }
                    Some(k)
                }
                _ => None,
            }
        } else {
            None
        };
        let start = self.ticks;
        if self.stable_queries.is_some() && self.stable_eq_hit(t, s) {
            self.pset(t, s, EQ);
            return Ok(true);
        }
        let ft = self.force(t);
        let fs = self.force(s);
        let r = if ft == fs {
            true
        } else if (ft, fs) == (t, s) {
            self.is_def_eq_forced(ft, fs, known)?
        } else {
            // A forced pair can be reached through several different thunks.
            let bits = self.pf(ft, fs);
            if bits & (EQ | SYN_OK | NEQ) != 0 {
                bits & NEQ == 0
            } else {
                let equal = self.is_def_eq_forced(ft, fs, bits)?;
                if equal {
                    self.pset(ft, fs, EQ);
                }
                equal
            }
        };
        if let Some(k) = named {
            self.name_eq.insert(k, r);
        }
        if r && self.stable_queries.is_some() {
            self.record_stable_eq(t, s, start);
        }
        self.pset(t, s, if r { EQ } else { NEQ });
        Ok(r)
    }
}

/// Values in the arena past which heavy declarations also compare by
/// names (`is_def_eq_memo`): naming costs more than it saves until the
/// arena grows.
const NAMES_AFTER: usize = 1 << 20;

/// Lazy delta steps after which a declaration counts as heavy, and
/// definitional equality also goes by names (`is_def_eq`).
pub(super) const HEAVY_STEPS: u32 = 1 << 10;

/// Steps the arguments of two applications of an abbreviation may take
/// to be found equal before both sides unfold.
const ARGS_PROBE: u64 = 1024;

/// Definitions `elim_headed` follows from one to the next.
const ELIM_HOPS: u32 = 4;

/// Bound on the nodes one structural comparison may visit.
const SYN_BUDGET: u32 = 1 << 12;

/// Common binders and the extra binders on either side of a term comparison.
/// Every extra binder was entered by a mixed comparison within SYN_BUDGET.
#[derive(Clone, Copy)]
pub(super) struct SynDepth(u64);

impl SynDepth {
    const ZERO: Self = Self(0);
    const RIGHT_SHIFT: u32 = 48;

    fn left(k: u32) -> Self {
        debug_assert!(k <= SYN_BUDGET);
        Self(u64::from(k) << 32)
    }

    fn right(k: u32) -> Self {
        debug_assert!(k <= SYN_BUDGET);
        Self(u64::from(k) << Self::RIGHT_SHIFT)
    }

    fn common(self) -> u32 {
        self.0 as u32
    }

    fn aligned(self) -> bool {
        self.0 >> 32 == 0
    }

    fn left_total(self) -> u32 {
        self.common() + (self.0 >> 32) as u16 as u32
    }

    fn right_total(self) -> u32 {
        self.common() + (self.0 >> Self::RIGHT_SHIFT) as u32
    }

    /// The depths in one word of a memo key, if each is below 2^10:
    /// the common depth alone when no side has extra binders.
    fn memo_word(self) -> Option<u32> {
        let (d, l, r) = (
            self.common(),
            (self.0 >> 32) as u16 as u32,
            (self.0 >> Self::RIGHT_SHIFT) as u32,
        );
        (d < 1 << 10 && l < 1 << 10 && r < 1 << 10).then_some(d | l << 10 | r << 20)
    }

    fn under_binder(self) -> Self {
        Self(self.0 + 1)
    }
}

/// What `syn_eq_t` does once a pair of subterms is found equal (or not:
/// then only `Memo` is done, and the comparison fails).
#[derive(Clone, Copy)]
pub(super) enum SynK {
    /// Remember the result for the application pair (slot, left term,
    /// right term, common depth) in `syn_t`.
    Memo(u32, crate::expr::ExprId, crate::expr::ExprId, u32),
    /// Go on along the application heads `f_l` and `f_r`.
    Apps(crate::expr::ExprId, crate::expr::ExprId, SynDepth),
    /// Compare this pair next.
    Then(crate::expr::ExprId, crate::expr::ExprId, SynDepth),
}

/// The outcome of one step of `syn_eq_t`.
enum SynStep {
    Done(bool),
    Next(crate::expr::ExprId, crate::expr::ExprId, SynDepth),
}

impl Nbe<'_> {
    /// Whether `t` and `s` are the same term up to how they are represented
    /// (Lean's `eqv_manager` check): equal closures over equal environments,
    /// equal spines. Nothing is reduced. Sound, and much cheaper than a
    /// comparison by reduction when two routes built the same computation.
    /// For two different values, with what is `known` of them.
    fn syn_eq_known(&mut self, t: V, s: V, known: u8) -> bool {
        let mut budget = SYN_BUDGET - 1;
        let r = self.syn_eq_with(t, s, &mut budget, known);
        if !r && budget == 0 {
            // Out of budget too (a failure within it is remembered by
            // `syn_eq_v`): a heuristic, not tried again on this pair.
            self.pset(t, s, SYN_FAIL);
        }
        r
    }

    fn syn_eq_v(&mut self, t: V, s: V, budget: &mut u32) -> bool {
        if t == s {
            return true;
        }
        if *budget == 0 {
            return false;
        }
        *budget -= 1;
        let known = self.pf(t, s);
        self.syn_eq_with(t, s, budget, known)
    }

    /// `syn_eq_v` past its first step, with what is `known` of the pair.
    fn syn_eq_with(&mut self, t: V, s: V, budget: &mut u32, known: u8) -> bool {
        let start = *budget;
        if known & (EQ | SYN_OK) != 0 {
            return true;
        }
        if known & (NEQ | SYN_FAIL) != 0 {
            return false;
        }
        let r = match (self.a.get(t), self.a.get(s)) {
            (Val::Thunk(t_l, e_l, l_l), Val::Thunk(t_r, e_r, l_r))
            | (Val::Lam(t_l, e_l, l_l), Val::Lam(t_r, e_r, l_r))
            | (Val::Pi(t_l, e_l, l_l), Val::Pi(t_r, e_r, l_r))
            | (Val::PiInfer(t_l, e_l, l_l), Val::PiInfer(t_r, e_r, l_r)) => {
                self.syn_eq_t(t_l, e_l, l_l, t_r, e_r, l_r, SynDepth::ZERO, budget)
            }
            (Val::Thunk(..), _) | (_, Val::Thunk(..)) => {
                let (ft, fs) = (self.forced_or(t), self.forced_or(s));
                (ft != t || fs != s) && self.syn_eq_v(ft, fs, budget)
            }
            (Val::Const(n_l, l_l, sp1), Val::Const(n_r, l_r, sp2)) => {
                n_l == n_r
                    && (l_l == l_r || self.is_def_eq_levels(l_l, l_r))
                    && self.syn_eq_sp(sp1, sp2, budget)
            }
            (Val::FVar(k_l, sp1), Val::FVar(k_r, sp2)) => {
                k_l == k_r && self.syn_eq_sp(sp1, sp2, budget)
            }
            _ => false,
        };
        if r {
            self.pset(t, s, SYN_OK);
        } else if *budget > 0 && start - *budget >= SYN_MEMO_MIN {
            self.pset(t, s, SYN_FAIL);
        }
        r
    }

    fn forced_or(&self, v: V) -> V {
        let f = self.a.r(v).forced;
        if f != super::val::NONE { V(f) } else { v }
    }

    fn syn_eq_sp(&mut self, a: Sp, b: Sp, budget: &mut u32) -> bool {
        let n = self.a.sp_len(a);
        if n != self.a.sp_len(b) {
            return false;
        }
        if a == b {
            return true;
        }
        if !(self.a.sp_has_proj(a) || self.a.sp_has_proj(b)) {
            for i in (0..n).rev() {
                let x = self.a.sp_arg(a, i);
                let y = self.a.sp_arg(b, i);
                if !self.syn_eq_v(x, y, budget) {
                    return false;
                }
            }
            return true;
        }
        for i in (0..n).rev() {
            let ea = self.a.sp_elim(a, i);
            let eb = self.a.sp_elim(b, i);
            let ok = match (ea, eb) {
                (Elim::Arg(x), Elim::Arg(y)) => self.syn_eq_v(x, y, budget),
                (Elim::Proj(s_l, i_l), Elim::Proj(s_r, i_r)) => s_l == s_r && i_l == i_r,
                _ => false,
            };
            if !ok {
                return false;
            }
        }
        true
    }

    /// `t_l` in `e_l` (under `k_l` binders) against `t_r` in `e_r` (under `k_r`
    /// binders), the last `d` of which were entered in both together: a
    /// bound variable below `d` must be the same on both sides, one below
    /// `k_l` (or `k_r`) but not `d` has no counterpart, and one above is a
    /// value of the environment.
    ///
    /// The pairs of subterms are compared in a loop, in the order and with
    /// the charges of a recursive walk: what is left to do after a pair is
    /// kept on `syn_stack` (above where this call found it), and a pair's
    /// result is handed to the step that waits for it.
    #[allow(clippy::too_many_arguments)]
    fn syn_eq_t(
        &mut self,
        t_l: crate::expr::ExprId,
        e_l: super::val::Env,
        l_l: super::val::Ls,
        t_r: crate::expr::ExprId,
        e_r: super::val::Env,
        l_r: super::val::Ls,
        depth: SynDepth,
        budget: &mut u32,
    ) -> bool {
        let base = self.syn_stack.len();
        let (mut t_l, mut t_r, mut depth) = (t_l, t_r, depth);
        loop {
            let mut r = match self.syn_eq_t_step(t_l, e_l, l_l, t_r, e_r, l_r, depth, budget) {
                SynStep::Next(a, b, k) => {
                    (t_l, t_r, depth) = (a, b, k);
                    continue;
                }
                SynStep::Done(r) => r,
            };
            // Hand `r` down the steps waiting for it.
            loop {
                let n = self.syn_stack.len();
                if n == base {
                    return r;
                }
                let k = *super::val::at(&self.syn_stack, n - 1);
                match k {
                    SynK::Memo(i, m_l, m_r, d) => {
                        if r || *budget > 0 {
                            self.syn_t[i as usize] =
                                [m_l.0, e_l.0, l_l.0, m_r.0, e_r.0, l_r.0, d, r as u32];
                        }
                    }
                    SynK::Apps(f_l, f_r, k) if r => {
                        // Along paired application heads: the next
                        // arguments (the step kept in place), or the heads
                        // (the step done). Identical prefixes go through
                        // the term ID shortcut, which also checks the
                        // context they use.
                        if f_l != f_r
                            && *budget != 0
                            && let (ExprNode::App(g_l, b_l), ExprNode::App(g_r, b_r)) =
                                (self.st.node(f_l), self.st.node(f_r))
                        {
                            *budget -= 1;
                            self.syn_stack[n - 1] = SynK::Apps(g_l, g_r, k);
                            (t_l, t_r, depth) = (b_l, b_r, k);
                        } else {
                            self.syn_stack.truncate(n - 1);
                            (t_l, t_r, depth) = (f_l, f_r, k);
                        }
                        break;
                    }
                    SynK::Then(a, b, k) if r => {
                        self.syn_stack.truncate(n - 1);
                        (t_l, t_r, depth) = (a, b, k);
                        break;
                    }
                    SynK::Apps(..) | SynK::Then(..) => r = false,
                }
                self.syn_stack.truncate(n - 1);
            }
        }
    }

    /// One pair of `syn_eq_t`: its result, or the pair to compare next
    /// (with what then remains pushed on `syn_stack`).
    #[inline(always)]
    #[allow(clippy::too_many_arguments)]
    fn syn_eq_t_step(
        &mut self,
        t_l: crate::expr::ExprId,
        e_l: super::val::Env,
        l_l: super::val::Ls,
        t_r: crate::expr::ExprId,
        e_r: super::val::Env,
        l_r: super::val::Ls,
        depth: SynDepth,
        budget: &mut u32,
    ) -> SynStep {
        let d = depth.common();
        let aligned = depth.aligned();
        if t_l == t_r {
            let data = self.st.data(t_l);
            if l_l == l_r || !data.has_level_param() {
                let range = data.loose_bvar_range();
                // Only shared binders matter when the term is closed
                // over the rest of either context.
                if range <= d || (aligned && e_l == e_r) {
                    return SynStep::Done(true);
                }
                if aligned && range <= 63 && *budget > 0 {
                    let used = if range <= ExprData::USED_LOW {
                        ((1u64 << range) - 1) & !u64::from(data.unused_low())
                    } else {
                        self.used_bvars(t_l)
                    };
                    if used & super::MANY_BVARS == 0 {
                        *budget -= 1;
                        return SynStep::Done(self.syn_eq_env(e_l, e_r, used >> d, budget));
                    }
                }
            }
        }
        if *budget == 0 {
            return SynStep::Done(false);
        }
        let (n_l, n_r) = (self.st.node(t_l), self.st.node(t_r));
        // Terms are DAGs: remember what was compared at the same depths.
        if let ExprNode::App(f_l, a_l) = n_l
            && let ExprNode::App(f_r, a_r) = n_r
            && let Some(d) = depth.memo_word()
        {
            let key = [t_l.0, e_l.0, l_l.0, t_r.0, e_r.0, l_r.0, d];
            let h = crate::hash::hash2(
                (t_l.0 as u64) << 32 | t_r.0 as u64,
                (e_l.0 as u64) << 32
                    ^ (e_r.0 as u64)
                    ^ (l_l.0 as u64) << 48
                    ^ (l_r.0 as u64) << 16
                    ^ d as u64,
            );
            let i = (h >> 52) as usize & (super::SYN_T - 1);
            let s = self.syn_t[i];
            if s[..7] == key {
                return SynStep::Done(s[7] != 0);
            }
            *budget -= 1;
            self.syn_stack.push(SynK::Memo(i as u32, t_l, t_r, d));
            self.syn_stack.push(SynK::Apps(f_l, f_r, depth));
            return SynStep::Next(a_l, a_r, depth);
        }
        self.syn_eq_t_node(t_l, n_l, e_l, l_l, t_r, n_r, e_r, l_r, depth, budget)
    }

    /// For one term under the same binders and universe substitution, only
    /// the environment entries that it reads can distinguish the closures.
    fn syn_eq_env(&mut self, left: Env, right: Env, mut used: u64, budget: &mut u32) -> bool {
        while used != 0 {
            let i = used.trailing_zeros();
            used &= used - 1;
            let (Some(a), Some(b)) = (self.a.lookup(left, i), self.a.lookup(right, i)) else {
                return false;
            };
            if !self.syn_eq_v(a, b, budget) {
                return false;
            }
        }
        true
    }

    #[allow(clippy::too_many_arguments)]
    #[inline(always)]
    fn syn_eq_t_node(
        &mut self,
        t_l: crate::expr::ExprId,
        n_l: ExprNode,
        e_l: super::val::Env,
        l_l: super::val::Ls,
        t_r: crate::expr::ExprId,
        n_r: ExprNode,
        e_r: super::val::Env,
        l_r: super::val::Ls,
        depth: SynDepth,
        budget: &mut u32,
    ) -> SynStep {
        *budget -= 1;
        let d = depth.common();
        match (n_l, n_r) {
            (ExprNode::BVar(i), ExprNode::BVar(j)) => {
                if i < d || j < d {
                    return SynStep::Done(i == j);
                }
                let k_l = depth.left_total();
                if i < k_l || *budget == 0 {
                    return SynStep::Done(false);
                }
                let k_r = depth.right_total();
                let left = i - k_l;
                let right = j.wrapping_sub(k_r);
                // Each half holds an environment ID and a small offset. Zero
                // cannot be a cached pair, since both lookups must succeed.
                let key = if (left | right) <= u32::MAX / LIMIT {
                    let lhs = e_l.0 | (left * LIMIT);
                    let rhs = e_r.0 | (right * LIMIT);
                    (u64::from(lhs) << 32) | u64::from(rhs)
                } else {
                    0
                };
                let index = crate::hash::hash_front(key, 0) as usize & (super::SYN_BVARS - 1);
                let slot = &mut self.syn_bvars[index];
                if key != 0 && *slot == key {
                    *budget -= 1;
                    return SynStep::Done(true);
                }
                let Some(x) = self.a.lookup(e_l, left) else {
                    return SynStep::Done(false);
                };
                // Charge for the right variable as in the mixed comparison.
                *budget -= 1;
                if j < k_r {
                    return SynStep::Done(false);
                }
                let Some(y) = self.a.lookup(e_r, right) else {
                    return SynStep::Done(false);
                };
                if x == y {
                    if key != 0 {
                        *slot = key;
                    }
                    return SynStep::Done(true);
                }
                return SynStep::Done(self.syn_eq_v(x, y, budget));
            }
            (ExprNode::BVar(i), _) if i >= d => {
                let k_l = depth.left_total();
                if i < k_l {
                    return SynStep::Done(false);
                }
                return SynStep::Done(match self.a.lookup(e_l, i - k_l) {
                    Some(x) => self.syn_eq_vt_loaded(
                        x,
                        t_r,
                        n_r,
                        e_r,
                        l_r,
                        depth.right_total(),
                        budget,
                        false,
                    ),
                    None => false,
                });
            }
            (_, ExprNode::BVar(j)) if j >= d => {
                let k_r = depth.right_total();
                if j < k_r {
                    return SynStep::Done(false);
                }
                return SynStep::Done(match self.a.lookup(e_r, j - k_r) {
                    Some(y) => self.syn_eq_vt_loaded(
                        y,
                        t_l,
                        n_l,
                        e_l,
                        l_l,
                        depth.left_total(),
                        budget,
                        true,
                    ),
                    None => false,
                });
            }
            _ => {}
        }
        SynStep::Done(match (n_l, n_r) {
            (ExprNode::App(f_l, a_l), ExprNode::App(f_r, a_r)) => {
                self.syn_stack.push(SynK::Apps(f_l, f_r, depth));
                return SynStep::Next(a_l, a_r, depth);
            }
            (ExprNode::Lam(_, _, a_l, b_l), ExprNode::Lam(_, _, a_r, b_r))
            | (ExprNode::Pi(_, _, a_l, b_l), ExprNode::Pi(_, _, a_r, b_r)) => {
                self.syn_stack
                    .push(SynK::Then(b_l, b_r, depth.under_binder()));
                return SynStep::Next(a_l, a_r, depth);
            }
            (ExprNode::Let(h_l, b_l), ExprNode::Let(h_r, b_r)) => {
                let (x, y) = (self.st.let_binder(h_l), self.st.let_binder(h_r));
                self.syn_stack
                    .push(SynK::Then(b_l, b_r, depth.under_binder()));
                self.syn_stack.push(SynK::Then(x.value, y.value, depth));
                return SynStep::Next(x.ty, y.ty, depth);
            }
            (ExprNode::Proj(s_l, i_l, x_l), ExprNode::Proj(s_r, i_r, x_r)) => {
                if s_l == s_r && i_l == i_r {
                    return SynStep::Next(x_l, x_r, depth);
                }
                false
            }
            (ExprNode::Const(n_l, ls1), ExprNode::Const(n_r, ls2)) => {
                n_l == n_r && {
                    let a = self.inst_list(ls1, l_l);
                    let b = self.inst_list(ls2, l_r);
                    a == b || self.is_def_eq_levels(a, b)
                }
            }
            (ExprNode::Sort(a), ExprNode::Sort(b)) => {
                let (a, b) = (self.inst_level(a, l_l), self.inst_level(b, l_r));
                a == b || self.is_def_eq_level(a, b)
            }
            (ExprNode::NatSmall(a, b), ExprNode::NatSmall(c, d)) => (a, b) == (c, d),
            (ExprNode::NatBig(a), ExprNode::NatBig(b)) => self.st.big(a) == self.st.big(b),
            (ExprNode::Str(a), ExprNode::Str(b)) => a == b,
            _ => false,
        })
    }

    /// Whether the value `x` is, structurally, the term `t` in `e` under
    /// `l` (as `syn_eq`).
    pub(super) fn syn_eq_term(
        &mut self,
        x: V,
        t: crate::expr::ExprId,
        e: super::val::Env,
        l: super::val::Ls,
    ) -> bool {
        let mut budget = SYN_BUDGET;
        self.syn_eq_vt_loaded(x, t, self.st.node(t), e, l, 0, &mut budget, false)
    }

    /// The value `x` (outside every binder) against the term `t` in `e`
    /// under `k` binders: `t` may not use those binders.
    #[inline(always)]
    #[allow(clippy::too_many_arguments)]
    fn syn_eq_vt_loaded(
        &mut self,
        x: V,
        t: crate::expr::ExprId,
        node: ExprNode,
        e: super::val::Env,
        l: super::val::Ls,
        k: u32,
        budget: &mut u32,
        flip: bool,
    ) -> bool {
        if *budget == 0 {
            return false;
        }
        *budget -= 1;
        if let ExprNode::BVar(j) = node {
            if j < k {
                return false;
            }
            if j == k && e != Env::NIL {
                return self.syn_eq_v(x, self.a.env_head(e), budget);
            }
            return match self.a.lookup(e, j - k) {
                Some(y) => self.syn_eq_v(x, y, budget),
                None => false,
            };
        }
        if !matches!(
            node,
            ExprNode::App(..)
                | ExprNode::Proj(..)
                | ExprNode::Lam(..)
                | ExprNode::Pi(..)
                | ExprNode::Let(..)
        ) {
            return self.syn_eq_vt_node(x, t, node, e, l, k, budget, flip);
        }
        self.syn_eq_vt_memo(x, t, node, e, l, k, budget, flip)
    }

    #[allow(clippy::too_many_arguments)]
    fn syn_eq_vt_memo(
        &mut self,
        x: V,
        t: crate::expr::ExprId,
        node: ExprNode,
        e: super::val::Env,
        l: super::val::Ls,
        k: u32,
        budget: &mut u32,
        flip: bool,
    ) -> bool {
        // Term pairs have a binder depth bounded by SYN_BUDGET in word 6.
        // Reserve u32::MAX there for value–term pairs.
        let key = [x.0, t.0, e.0, l.0, k, u32::from(flip), u32::MAX];
        let h = crate::hash::hash2(
            u64::from(x.0) << 32 | u64::from(t.0),
            (u64::from(e.0) << 32 | u64::from(l.0)) ^ u64::from(k),
        );
        let i = (h >> 52) as usize & (super::SYN_T - 1);
        let entry = self.syn_t[i];
        if entry[..7] == key {
            return entry[7] != 0;
        }
        let before = *budget;
        let equal = self.syn_eq_vt_node(x, t, node, e, l, k, budget, flip);
        // An exhausted budget can make a negative result inconclusive.
        if equal || (before - *budget >= 2 && *budget > 0) {
            let mut entry = [0; 8];
            entry[..7].copy_from_slice(&key);
            entry[7] = u32::from(equal);
            self.syn_t[i] = entry;
        }
        equal
    }

    #[allow(clippy::too_many_arguments)]
    fn syn_eq_vt_node(
        &mut self,
        x: V,
        t: crate::expr::ExprId,
        node: ExprNode,
        e: super::val::Env,
        l: super::val::Ls,
        k: u32,
        budget: &mut u32,
        flip: bool,
    ) -> bool {
        let head = self.a.get(x);
        let head = if matches!(head, Val::Thunk(..)) {
            let forced = self.forced_or(x);
            if forced == x {
                head
            } else {
                self.a.get(forced)
            }
        } else {
            head
        };
        match head {
            Val::Thunk(t_l, e_l, l_l) | Val::Lam(t_l, e_l, l_l) | Val::Pi(t_l, e_l, l_l) => {
                if flip {
                    self.syn_eq_t(t, e, l, t_l, e_l, l_l, SynDepth::left(k), budget)
                } else {
                    self.syn_eq_t(t_l, e_l, l_l, t, e, l, SynDepth::right(k), budget)
                }
            }
            Val::Const(_, _, sp) | Val::FVar(_, sp) => {
                let mut node = node;
                let mut m = self.a.sp_len(sp);
                loop {
                    match node {
                        ExprNode::BVar(j) if j >= k => {
                            let Some(y) = self.a.lookup(e, j - k) else {
                                return false;
                            };
                            let pre = self.a.sp_prefix(sp, m);
                            let h = self.with_spine(head, pre);
                            return self.syn_eq_v(h, y, budget);
                        }
                        ExprNode::App(f, a) if m > 0 => {
                            let el = self.a.sp_elim(sp, m - 1);
                            let Elim::Arg(y) = el else {
                                return false;
                            };
                            if *budget == 0 {
                                return false;
                            }
                            let arg = self.st.node(a);
                            if !self.syn_eq_vt_loaded(y, a, arg, e, l, k, budget, flip) {
                                return false;
                            }
                            node = self.st.node(f);
                            m -= 1;
                        }
                        ExprNode::Proj(s_r, i_r, b) if m > 0 => {
                            if self.a.sp_elim(sp, m - 1) != Elim::Proj(s_r, i_r) {
                                return false;
                            }
                            node = self.st.node(b);
                            m -= 1;
                        }
                        n => {
                            if m > 0 {
                                return false;
                            }
                            return match (head, n) {
                                (Val::Const(m, ls, _), ExprNode::Const(m_r, ls2)) => {
                                    m == m_r && {
                                        let l2 = self.inst_list(ls2, l);
                                        l2 == ls || self.is_def_eq_levels(l2, ls)
                                    }
                                }
                                (Val::FVar(a, _), ExprNode::FVar(b)) => a == b,
                                _ => false,
                            };
                        }
                    }
                }
            }
            Val::Sort(a) => match node {
                ExprNode::Sort(b) => self.inst_level(b, l) == a,
                _ => false,
            },
            Val::Nat(lo, hi) => node == ExprNode::NatSmall(lo, hi),
            Val::Str(s) => node == ExprNode::Str(s),
            _ => false,
        }
    }
}
