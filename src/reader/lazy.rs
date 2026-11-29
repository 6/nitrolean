//! Theorem values left unbuilt when reading an export.
//!
//! An export lists every term once, children first, and numbers its
//! expressions densely from 0; a theorem's proof comes right before its
//! declaration line. With lazy proofs on, the reader keeps one record of
//! 8 bytes per expression id, in a table indexed by that id ([`Builder`]).
//! Leaves (`bvar`, `sort`, `const`, literals) are interned at once, and
//! their record holds their arena id. A compound record holds its
//! children's export ids (an application's in the record itself, others'
//! in a side table), so a line costs one push. At a declaration line, the
//! terms its eager fields need (types, definition values, recursor rules)
//! are interned from the table ("promoted"), and their records then hold
//! their arena ids too. What is left (a theorem's proof, mostly) stays in
//! the table and is never hash-consed. A theorem's value that is not in
//! the arena is a placeholder ([`crate::env::LAZY_BASE`]) built on demand
//! by [`crate::env::Env::value_into`].
//!
//! An export whose expression ids are not dense (or that has too many for
//! the table) cannot use it: the reader then interns every record it holds
//! and goes on without lazy proofs ([`Builder::into_eager`]).

use std::cell::RefCell;

// hashbrown's maps with its default hash, seeded the same on every run.
type HashMap<K, V> = hashbrown::HashMap<K, V, crate::hash::FixedFold>;

use super::{Fail, R};
use crate::env::{Env, LAZY_BASE, LazyValues, TermSink};
use crate::expr::{BinderInfo, ExprId, ExprNode, LetBinder};
use crate::idmap::IdMap;
use crate::level::{LevelId, LevelList};
use crate::name::NameId;
use crate::slab::{Bits, Words32, Words64, Zeroed};
use crate::strings::Overflow;
use crate::strings::StrId;
use std::sync::Arc;

// A record: `DONE` and an arena id in the low 32 bits, or a tag (3 bits
// at `TAG`) and its fields. An application's are its function's export id
// (at `ID_BITS`) and its argument's (at 0); a binder's, let's and
// projection's are a side table offset (low 32 bits) and their flags
// above it; an alias's (`mdata`) is the export id it stands for, which is
// not an alias itself.
const DONE: u64 = 1 << 63;
/// Set while [`Builder::promote`] has found a record needed and not yet
/// interned it.
const NEEDED: u64 = 1 << 62;
const TAG: u32 = 59;
const T_APP: u64 = 0;
const T_LAM: u64 = 1;
const T_PI: u64 = 2;
const T_LET: u64 = 3;
const T_PROJ: u64 = 4;
const T_ALIAS: u64 = 5;
/// A leaf (`bvar`, `sort`, `const` or literal) the reader has not interned
/// yet: its fields are in a side record and its flags (see [`Pend`]).
const T_LEAF: u64 = 7;
/// A stored application whose children do not fit [`ID_BITS`]: they are
/// its side record (see [`Stored`]).
const T_APPS: u64 = 6;
const ID_BITS: u32 = 29;
const ID_MASK: u64 = (1 << ID_BITS) - 1;
/// The most expression ids the table takes.
const MAX_IDS: u64 = 1 << ID_BITS;

/// A leaf of a record the reading thread leaves for the stage that adds
/// to the arena ([`T_LEAF`]): the record's flags (the kind, and whether
/// the term has level parameters) and its three side words.
pub(super) struct Pend {
    pub(super) flags: u64,
    pub(super) w: [u32; 3],
}

pub(super) const K_BVAR: u64 = 0;
pub(super) const K_SORT: u64 = 1;
pub(super) const K_CONST: u64 = 2;
pub(super) const K_NAT: u64 = 3;
pub(super) const K_STR: u64 = 4;
const LEAF_FLAGS: u64 = 0xf;
/// Flag bit of a leaf: its level has parameters.
pub(super) const LEAF_PARAM: u64 = 8;

#[inline(always)]
fn tag(r: u64) -> u64 {
    r >> TAG & 7
}

fn bi_bits(bi: BinderInfo) -> u64 {
    match bi {
        BinderInfo::Default => 0,
        BinderInfo::Implicit => 1,
        BinderInfo::StrictImplicit => 2,
        BinderInfo::InstImplicit => 3,
    }
}

fn bits_bi(b: u64) -> BinderInfo {
    match b & 3 {
        0 => BinderInfo::Default,
        1 => BinderInfo::Implicit,
        2 => BinderInfo::StrictImplicit,
        _ => BinderInfo::InstImplicit,
    }
}

/// A compound record, decoded: children as export ids.
#[derive(Clone, Copy)]
enum Node {
    App(u32, u32),
    Bind {
        pi: bool,
        bi: BinderInfo,
        name: NameId,
        ty: u32,
        body: u32,
    },
    Let {
        name: NameId,
        ty: u32,
        value: u32,
        body: u32,
        nondep: bool,
    },
    Proj(NameId, u32, u32),
}

impl Node {
    #[inline(always)]
    fn kids(&self) -> ([u32; 3], usize) {
        match *self {
            Node::App(f, a) => ([f, a, 0], 2),
            Node::Bind { ty, body, .. } => ([ty, body, 0], 2),
            Node::Let {
                ty, value, body, ..
            } => ([ty, value, body], 3),
            Node::Proj(_, _, e) => ([e, 0, 0], 1),
        }
    }
}

/// A table of side records.
pub(super) trait SideRead {
    fn at(&self, i: usize) -> u32;
}

impl SideRead for [u32] {
    #[inline(always)]
    fn at(&self, i: usize) -> u32 {
        self[i]
    }
}

impl SideRead for Words32 {
    #[inline(always)]
    fn at(&self, i: usize) -> u32 {
        self.get(i)
    }
}

/// Record `r` (compound, not done, not an alias), decoded.
#[inline(always)]
fn decode<S: SideRead + ?Sized>(side: &S, r: u64) -> Node {
    let t = tag(r);
    if t == T_APP {
        return Node::App((r >> ID_BITS & ID_MASK) as u32, (r & ID_MASK) as u32);
    }
    let o = r as u32 as usize;
    let flags = r >> 32;
    match t {
        T_LAM | T_PI => Node::Bind {
            pi: t == T_PI,
            bi: bits_bi(flags),
            name: NameId(side.at(o)),
            ty: side.at(o + 1),
            body: side.at(o + 2),
        },
        T_LET => Node::Let {
            name: NameId(side.at(o)),
            ty: side.at(o + 1),
            value: side.at(o + 2),
            body: side.at(o + 3),
            nondep: flags & 1 != 0,
        },
        _ => Node::Proj(NameId(side.at(o)), side.at(o + 1), side.at(o + 2)),
    }
}

/// A binder record's side record: name, type and body.
#[inline(always)]
fn binder_side<S: SideRead + ?Sized>(side: &S, r: u64) -> [u32; 3] {
    let o = r as u32 as usize;
    [side.at(o), side.at(o + 1), side.at(o + 2)]
}

/// Intern record `n` in `env`, its children's arena ids being `ids` (in
/// the order of [`Node::kids`]); its arena id.
#[inline]
fn add(env: &mut Env, append: bool, n: Node, ids: [u32; 3]) -> R<u32> {
    let e = |i: usize| ExprId(ids[i]);
    let node = match n {
        Node::App(..) => ExprNode::App(e(0), e(1)),
        Node::Bind { pi, bi, name, .. } => {
            if pi {
                ExprNode::Pi(bi, name, e(0), e(1))
            } else {
                ExprNode::Lam(bi, name, e(0), e(1))
            }
        }
        Node::Let { name, nondep, .. } => {
            let b = LetBinder {
                name,
                ty: e(0),
                value: e(1),
                nondep,
            };
            ExprNode::Let(env.exprs.intern_let(b)?, e(2))
        }
        Node::Proj(s, i, _) => ExprNode::Proj(s, i, e(0)),
    };
    add_node(env, append, node)
}

/// Add compound `node` to `env` (without hash-consing it if `append`);
/// its arena id.
#[inline(always)]
fn add_node(env: &mut Env, append: bool, node: ExprNode) -> R<u32> {
    // (Arena ids are below `slab::CAP`, so a done record's low half holds
    // one.)
    let id = if append {
        env.exprs.append_compound(node)?
    } else {
        env.exprs.intern(node, &env.levels)?.0
    };
    Ok(id.0)
}

/// The reader's side of lazy proofs: a record per expression id.
pub(super) struct Builder {
    /// The records and side records: pushed by the reading thread, and
    /// (with a back stage, see `reader::pipe`) read and marked done by the
    /// other, below the count it was told.
    recs: Arc<Words64>,
    side: Arc<Words32>,
    /// Records, and side words, in use.
    n: usize,
    sn: usize,
    /// The most records (ids) the tables take.
    cap: usize,
    /// With a back stage: the shared bits are set with atomic updates.
    shared_bits: bool,
    /// Leaves among the records below this are interned (see
    /// [`Builder::roll`]).
    rolled: usize,
    /// Records from here on came after the last declaration line.
    from: usize,
    /// Per lazy value, its root's export id, and the first record of its
    /// declaration's lines (or the root, if that is older).
    roots: Vec<u32>,
    starts: Vec<u32>,
    /// Lazy values whose root is a record of an earlier declaration.
    old_roots: Vec<u32>,
    stack: Vec<u32>,
    /// For [`Builder::exprs`] (see `run`).
    ids: super::run::Ids,
    /// Its batches of records and side records.
    batch: Vec<u64>,
    side_batch: Vec<u32>,
    /// Records of earlier declarations that records use and that are not
    /// interned (yet), as records are added: what
    /// [`Builder::promote_shared`] interns.
    cands: Vec<u32>,
    /// While runs are read ahead (see [`Builder::share_done`]): a bit per
    /// record marked done, set as they are.
    done: Option<std::sync::Arc<Bits>>,
    /// Where [`Builder::exprs`] puts records before they join `recs`.
    fresh: Vec<u64>,
    side_fresh: Vec<u32>,
}

/// If `c` (a child of a record from `from` on) is a record of an earlier
/// declaration, not interned: push it to `cands` (an alias too; what it
/// stands for is looked up when the candidates are promoted).
#[inline(always)]
fn note_old(recs: &Words64, from: usize, c: u64, cands: &mut Vec<u32>) {
    if (c as usize) < from {
        let r = recs.get(c as usize);
        // (A leaf is interned in its turn, whatever uses it.)
        if r & DONE == 0 && tag(r) != T_LEAF {
            cands.push(c as u32);
        }
    }
}

impl Builder {
    /// A builder for an export of about `size` bytes.
    pub(super) fn with_capacity(size: u64) -> Self {
        // A line is at least 32 bytes, and a side record (3 words) comes
        // with a line at most; the space is only reserved, so a smaller
        // file costs nothing. (Without a size: all there can be.) If the
        // tables do not fit, the reader goes on without lazy proofs.
        let (recs, side) = if size == 0 {
            (MAX_IDS as usize, u32::MAX as usize - 4)
        } else {
            let lines = (size / 24) as usize + 4096;
            (
                lines.min(MAX_IDS as usize),
                (3 * lines).min(u32::MAX as usize - 4),
            )
        };
        let recs = Words64::new(recs, 4096);
        let side = Words32::new(side, 4096);
        let cap = recs.cap().min(MAX_IDS as usize);
        Builder {
            recs: Arc::new(recs),
            side: Arc::new(side),
            n: 0,
            sn: 0,
            cap,
            shared_bits: false,
            rolled: 0,
            from: 0,
            roots: Vec::new(),
            starts: Vec::new(),
            old_roots: Vec::new(),
            stack: Vec::new(),
            ids: Default::default(),
            batch: Vec::new(),
            side_batch: Vec::new(),
            cands: Vec::new(),
            done: None,
            fresh: Vec::new(),
            side_fresh: Vec::new(),
        }
    }

    /// The first record of the current declaration, for [`note_old`].
    #[inline(always)]
    fn note_from(&self) -> usize {
        self.from
    }

    /// Keep a bit per record marked done (for about `n` records), for the
    /// threads that read runs ahead to look up (see [`Runs::take`]), until
    /// [`Builder::unshare_done`].
    pub(super) fn share_done(&mut self, n: usize) -> std::sync::Arc<Bits> {
        let bits = std::sync::Arc::new(Bits::new(n));
        for x in 0..self.n {
            if self.recs.get(x) & DONE != 0 {
                bits.set(x);
            }
        }
        self.done = Some(bits.clone());
        bits
    }

    pub(super) fn unshare_done(&mut self) {
        self.done = None;
    }

    /// Record `x` is now marked done.
    #[inline(always)]
    fn mark(&self, x: usize) {
        if let Some(d) = &self.done {
            if self.shared_bits {
                d.set_shared(x);
            } else {
                d.set(x);
            }
        }
    }

    /// Whether `id` is the next expression id.
    #[inline(always)]
    fn next(&self, id: u64) -> bool {
        id == self.n as u64 && id < self.cap as u64
    }

    /// Whether `id` is an expression id seen so far.
    #[inline(always)]
    pub(super) fn has(&self, id: u64) -> bool {
        id < self.n as u64
    }

    /// An application record; false (and nothing added) unless `id` is
    /// the next id and the children are earlier ones.
    #[inline(always)]
    pub(super) fn app(&mut self, id: u64, f: u64, a: u64) -> bool {
        if !self.next(id) || f >= id || a >= id {
            return false;
        }
        let from = self.note_from();
        note_old(&self.recs, from, f, &mut self.cands);
        note_old(&self.recs, from, a, &mut self.cands);
        self.push_rec(T_APP << TAG | f << ID_BITS | a);
        true
    }

    #[inline(always)]
    fn push_rec(&mut self, r: u64) {
        self.recs.set(self.n, r);
        self.n += 1;
    }

    /// The application and binder lines at the start of `s` (see `run`),
    /// the names below `names` mapping to themselves, and the constant
    /// lines among them that `leaf` takes (giving how many bytes each took
    /// and its arena id): how many bytes and lines it took.
    #[inline(never)]
    pub(super) fn exprs(&mut self, s: &[u8], names: u64, leaf: &mut LeafLine<'_>) -> (usize, u64) {
        let e = self.n as u64;
        // Room for as many lines as fit in `s`, at 32 bytes or more each.
        let lines = s.len() as u64 / 32;
        if e + lines >= self.cap as u64 || self.sn as u64 + 3 * lines + 4 >= self.side.cap() as u64
        {
            return (0, 0);
        }
        if self.batch.is_empty() {
            self.batch = vec![0; BATCH];
            self.side_batch = vec![0; 3 * BATCH];
        }
        let from = self.note_from();
        let mut out = Out::<false> {
            batch: (&mut self.batch[..]).try_into().expect("a batch"),
            side_batch: (&mut self.side_batch[..]).try_into().expect("a batch"),
            sn: 0,
            o: self.sn,
            recs: &mut self.fresh,
            side: &mut self.side_fresh,
            names: names.min(u32::MAX as u64),
            old: Some(&self.recs),
            old_from: from,
            cands: &mut self.cands,
            first: 0,
            done: None,
            leaf: Some(leaf),
        };
        let res = super::run::all_exprs(s, e, &mut self.ids, &mut out);
        self.recs.write(self.n, &self.fresh);
        self.n += self.fresh.len();
        self.fresh.clear();
        self.side.write(self.sn, &self.side_fresh);
        self.sn += self.side_fresh.len();
        self.side_fresh.clear();
        res
    }

    /// A builder for the back stage, over the same tables: it reads the
    /// records below the count it is given ([`Builder::set_len`]) and
    /// interns them; this one only adds records and leaves them.
    pub(super) fn back(&mut self) -> Builder {
        self.shared_bits = true;
        Builder {
            recs: self.recs.clone(),
            side: self.side.clone(),
            n: self.n,
            sn: self.sn,
            cap: self.cap,
            shared_bits: true,
            rolled: self.rolled,
            from: self.from,
            roots: Vec::new(),
            starts: Vec::new(),
            old_roots: Vec::new(),
            stack: Vec::new(),
            ids: Default::default(),
            batch: Vec::new(),
            side_batch: Vec::new(),
            cands: Vec::new(),
            done: self.done.clone(),
            fresh: Vec::new(),
            side_fresh: Vec::new(),
        }
    }

    /// Exchange what only the back stage uses with the other builder's
    /// (to give it up or take it back).
    pub(super) fn swap_back(&mut self, o: &mut Builder) {
        std::mem::swap(&mut self.roots, &mut o.roots);
        std::mem::swap(&mut self.starts, &mut o.starts);
        std::mem::swap(&mut self.old_roots, &mut o.old_roots);
        std::mem::swap(&mut self.stack, &mut o.stack);
        std::mem::swap(&mut self.rolled, &mut o.rolled);
    }

    /// For the back stage: the records below `n` are those to read, those
    /// from `from` on being the declaration's own.
    pub(super) fn set_range(&mut self, from: usize, n: usize) {
        self.from = from;
        self.n = n;
    }

    /// How many records there are, and where the current declaration's
    /// start.
    pub(super) fn range(&self) -> (usize, usize) {
        (self.from, self.n)
    }

    /// The next expression id.
    pub(super) fn next_id(&self) -> u64 {
        self.n as u64
    }

    /// Records that [`Runs::take`] read ahead, starting at the next
    /// expression id (`side` being their side records, which they point
    /// into from `side_from` on), if their names are among the first
    /// `names` and the tables have room: whether it added them. `cands`
    /// are their children that may be of earlier declarations, in order (see
    /// [`Runs::take`]): noted here as [`Builder::exprs`] would have.
    pub(super) fn append_run(
        &mut self,
        recs: &[u64],
        side: &[u32],
        side_from: usize,
        cands: &[u32],
        max_name: u64,
        names: &IdMap,
    ) -> bool {
        let e = self.n as u64;
        let fits = e + recs.len() as u64 <= self.cap as u64
            && self.sn + side.len() <= (u32::MAX as usize - 4).min(self.side.cap());
        let names_ok = recs.is_empty() || max_name < names.identity_len().unwrap_or(0);
        if !fits || !names_ok {
            return false;
        }
        // Side offsets move from the run's table to this one.
        // (The sum stays in the low 32 bits: see `fits`.)
        let shift = (self.sn as u64).wrapping_sub(side_from as u64);
        for (k, &r) in recs.iter().enumerate() {
            let t = tag(r);
            let r = if t == T_LAM || t == T_PI {
                r.wrapping_add(shift)
            } else {
                r
            };
            self.recs.set(self.n + k, r);
        }
        self.n += recs.len();
        self.side.write(self.sn, side);
        self.sn += side.len();
        // As `note_old`, but for the bits (rather than the records, which
        // are much larger): a record not marked there yet may be done by
        // now; `promote_shared` looks again.
        let from = self.note_from();
        let done = self.done.as_deref();
        for &c in cands {
            if (c as usize) < from && !done.is_some_and(|d| d.get(c as usize)) {
                self.cands.push(c);
            }
        }
        true
    }
}

/// Runs of application and binder lines read ahead of the builder (on
/// another thread), into tables of their own: see
/// [`Builder::append_run`].
#[derive(Default)]
pub(super) struct Runs {
    pub(super) recs: Vec<u64>,
    pub(super) side: Vec<u32>,
    /// The runs' children that may be of earlier declarations (see
    /// [`Out::first`]).
    pub(super) cands: Vec<u32>,
    batch: Vec<u64>,
    side_batch: Vec<u32>,
    ids: super::run::Ids,
}

impl Runs {
    /// The run at the start of `s`, its first id being `e`: how many bytes
    /// and lines it took, and the largest name id its binders use. Its
    /// children below `from` (at most `e`) go to `cands`, but those
    /// `done` says are done.
    pub(super) fn take(
        &mut self,
        s: &[u8],
        e: u64,
        from: u64,
        done: Option<&Bits>,
    ) -> (usize, u64, u64) {
        if e + s.len() as u64 / 32 >= MAX_IDS {
            return (0, 0, 0);
        }
        if self.batch.is_empty() {
            self.batch = vec![0; BATCH];
            self.side_batch = vec![0; 3 * BATCH];
        }
        let side_from = self.side.len();
        let mut out = Out::<true> {
            batch: (&mut self.batch[..]).try_into().expect("a batch"),
            side_batch: (&mut self.side_batch[..]).try_into().expect("a batch"),
            sn: 0,
            o: side_from,
            recs: &mut self.recs,
            side: &mut self.side,
            names: u32::MAX as u64,
            old: None,
            old_from: 0,
            cands: &mut self.cands,
            first: from.min(e),
            done,
            leaf: None,
        };
        let (n, m) = super::run::all_exprs(s, e, &mut self.ids, &mut out);
        // (Only binders, whose side records start with the name.)
        let max_name = self.side[side_from..].iter().step_by(3).max();
        (n, m, max_name.map_or(0, |&x| x as u64))
    }
}

impl Builder {
    /// [`note_old`] for the children of the record about to be added.
    #[inline(always)]
    fn note_kids(&mut self, kids: &[u64]) {
        let from = self.note_from();
        for &c in kids {
            note_old(&self.recs, from, c, &mut self.cands);
        }
    }

    /// Push a side record of `fields` with tag `t` and `flags`.
    #[inline(always)]
    fn with_side(&mut self, t: u64, flags: u64, fields: &[u32]) -> bool {
        let Ok(o) = u32::try_from(self.sn) else {
            return false;
        };
        if o > u32::MAX - 4 || self.sn + fields.len() > self.side.cap() {
            return false;
        }
        self.side.write(self.sn, fields);
        self.sn += fields.len();
        self.push_rec(t << TAG | flags << 32 | o as u64);
        true
    }

    /// A binder record; as [`Builder::app`].
    #[inline(always)]
    pub(super) fn binder(
        &mut self,
        id: u64,
        pi: bool,
        bi: BinderInfo,
        name: NameId,
        ty: u64,
        body: u64,
    ) -> bool {
        if !self.next(id) || ty >= id || body >= id {
            return false;
        }
        let t = if pi { T_PI } else { T_LAM };
        self.note_kids(&[ty, body]);
        self.with_side(t, bi_bits(bi), &[name.0, ty as u32, body as u32])
    }

    /// A let record; as [`Builder::app`].
    pub(super) fn let_in(
        &mut self,
        id: u64,
        name: NameId,
        [ty, value, body]: [u64; 3],
        nondep: bool,
    ) -> bool {
        if !self.next(id) || ty >= id || value >= id || body >= id {
            return false;
        }
        let f = [name.0, ty as u32, value as u32, body as u32];
        self.note_kids(&[ty, value, body]);
        self.with_side(T_LET, nondep as u64, &f)
    }

    /// A projection record; as [`Builder::app`].
    pub(super) fn proj(&mut self, id: u64, s: NameId, i: u32, e: u64) -> bool {
        if !self.next(id) || e >= id {
            return false;
        }
        self.note_kids(&[e]);
        self.with_side(T_PROJ, 0, &[s.0, i, e as u32])
    }

    /// A leaf, interned as `arena`; as [`Builder::app`].
    #[inline(always)]
    pub(super) fn leaf(&mut self, id: u64, arena: u32) -> bool {
        if !self.next(id) {
            return false;
        }
        self.mark(self.n);
        self.push_rec(DONE | arena as u64);
        true
    }

    /// A leaf not interned yet (see [`Pend`]); as [`Builder::app`].
    #[inline(always)]
    pub(super) fn leaf_pending(&mut self, id: u64, p: Pend) -> bool {
        if !self.next(id) {
            return false;
        }
        let Some(o) = self.pend_side(&p) else {
            return false;
        };
        self.mark(self.n);
        self.push_rec(T_LEAF << TAG | p.flags << 32 | o as u64);
        true
    }

    /// Put leaf `p`'s side record in the side table: its offset.
    #[inline(always)]
    fn pend_side(&mut self, p: &Pend) -> Option<u32> {
        let o = u32::try_from(self.sn).ok()?;
        if o > u32::MAX - 4 || self.sn + 3 > self.side.cap() {
            return None;
        }
        self.side.write(self.sn, &p.w);
        self.sn += 3;
        Some(o)
    }

    /// An `mdata` record, standing for `inner`; as [`Builder::app`].
    pub(super) fn alias(&mut self, id: u64, inner: u64) -> bool {
        if !self.next(id) || inner >= id {
            return false;
        }
        // (The back stage may be marking the record: not copied.)
        let r = self.recs.get(inner as usize) & !NEEDED;
        self.push_rec(if r & DONE != 0 || tag(r) == T_ALIAS {
            r
        } else {
            T_ALIAS << TAG | inner
        });
        true
    }

    /// `id`, or the id it stands for if it is an alias.
    #[inline(always)]
    fn real(&self, id: u32) -> u32 {
        let r = self.recs.get(id as usize);
        // (An alias is never marked done or needed.)
        if r >> TAG == T_ALIAS {
            (r & ID_MASK) as u32
        } else {
            id
        }
    }

    /// The arena id of expression `id`, if it is interned.
    #[inline(always)]
    fn known(&self, id: u32) -> Option<u32> {
        let r = self.recs.get(self.real(id) as usize);
        (r & DONE != 0).then_some(r as u32)
    }

    /// Intern expression `id` (and what it needs) in `env`.
    pub(super) fn promote(&mut self, env: &mut Env, append: bool, id: u64) -> R<ExprId> {
        let i = self.real(id as u32);
        if let Some(a) = self.known(i) {
            return Ok(ExprId(a));
        }
        if i as usize >= self.from {
            return self.promote_recent(env, append, i as usize);
        }
        self.promote_old(env, append, i)
    }

    /// [`Builder::promote`] for a record since the last declaration line.
    /// Records come children first, so this needs no stack: a pass down
    /// from `i` marks the recent records it needs (until none is left to
    /// find), and a pass up interns them. (What an alias it needs stands
    /// for is marked; the alias is unmarked as it is passed.)
    fn promote_recent(&mut self, env: &mut Env, append: bool, i: usize) -> R<ExprId> {
        let from = self.from;
        let recs = &*self.recs;
        recs.set(i, recs.get(i) | NEEDED);
        // Records marked and not yet passed.
        let mut left = 1usize;
        // Mark record `c` if it is recent and not yet marked or done:
        // how many it marked.
        let mark = |c: u32| -> usize {
            let c = c as usize;
            if c >= from {
                let r = recs.get(c);
                if r & (DONE | NEEDED) == 0 {
                    recs.set(c, r | NEEDED);
                    return 1;
                }
            }
            0
        };
        let mut j = i;
        loop {
            let r = recs.get(j);
            if r & NEEDED != 0 {
                left -= 1;
                match tag(r) {
                    T_APP => {
                        left += mark((r >> ID_BITS & ID_MASK) as u32);
                        left += mark((r & ID_MASK) as u32);
                    }
                    T_ALIAS => {
                        left += mark((r & ID_MASK) as u32);
                        // Not interned itself: the pass up skips it.
                        recs.set(j, r & !NEEDED);
                    }
                    T_LAM | T_PI => {
                        let [_, ty, body] = binder_side(&*self.side, r);
                        left += mark(ty);
                        left += mark(body);
                    }
                    T_LEAF => {}
                    _ => {
                        let (kids, k) = decode(&*self.side, r).kids();
                        for &c in &kids[..k] {
                            left += mark(c);
                        }
                    }
                }
                if left == 0 {
                    break;
                }
            }
            // A marked record is left, below `j`.
            j -= 1;
        }
        for x in j..=i {
            let r = self.recs.get(x);
            if r & NEEDED == 0 {
                continue;
            }
            let r = r & !NEEDED;
            let id = match tag(r) {
                T_APP => {
                    let f = self.arena_id(env, append, (r >> ID_BITS & ID_MASK) as u32)?;
                    let a = self.arena_id(env, append, (r & ID_MASK) as u32)?;
                    add_node(env, append, ExprNode::App(ExprId(f), ExprId(a)))?
                }
                t @ (T_LAM | T_PI) => {
                    let [name, ty, body] = binder_side(&*self.side, r);
                    let ty = ExprId(self.arena_id(env, append, ty)?);
                    let body = ExprId(self.arena_id(env, append, body)?);
                    let (bi, name) = (bits_bi(r >> 32), NameId(name));
                    add_node(
                        env,
                        append,
                        if t == T_PI {
                            ExprNode::Pi(bi, name, ty, body)
                        } else {
                            ExprNode::Lam(bi, name, ty, body)
                        },
                    )?
                }
                T_LEAF => self.intern_leaf(env, r)?,
                _ => {
                    let n = decode(&*self.side, r);
                    let (kids, k) = n.kids();
                    let mut ids = [0u32; 3];
                    for (&c, id) in kids[..k].iter().zip(&mut ids) {
                        *id = self.arena_id(env, append, c)?;
                    }
                    add(env, append, n, ids)?
                }
            };
            self.recs.set(x, DONE | id as u64);
            self.mark(x);
        }
        Ok(ExprId(self.recs.get(i) as u32))
    }

    /// The arena id of expression `c` (interned by now if it is recent,
    /// else interned here).
    #[inline(always)]
    fn arena_id(&mut self, env: &mut Env, append: bool, c: u32) -> R<u32> {
        let mut r = self.recs.get(c as usize);
        if r & DONE != 0 {
            return Ok(r as u32);
        }
        let mut c = c;
        if r >> TAG == T_ALIAS {
            c = (r & ID_MASK) as u32;
            r = self.recs.get(c as usize);
            if r & DONE != 0 {
                return Ok(r as u32);
            }
        }
        Ok(self.promote_old(env, append, c)?.0)
    }

    /// [`Builder::promote`] for any record, with a stack.
    fn promote_old(&mut self, env: &mut Env, append: bool, i: u32) -> R<ExprId> {
        let mut stack = std::mem::take(&mut self.stack);
        stack.clear();
        stack.push(i);
        let res: R<()> = (|| {
            while let Some(&top) = stack.last() {
                let r = self.recs.get(top as usize);
                if r & DONE != 0 {
                    stack.pop();
                    continue;
                }
                let t = tag(r);
                if t == T_LEAF {
                    let id = self.intern_leaf(env, r)?;
                    self.recs.set(top as usize, DONE | id as u64);
                    self.mark(top as usize);
                    stack.pop();
                    continue;
                }
                let (kids, k) = match t {
                    T_APP => (
                        [(r >> ID_BITS & ID_MASK) as u32, (r & ID_MASK) as u32, 0],
                        2,
                    ),
                    T_LAM | T_PI => {
                        let [_, ty, body] = binder_side(&*self.side, r);
                        ([ty, body, 0], 2)
                    }
                    _ => decode(&*self.side, r).kids(),
                };
                let mut ready = true;
                let mut ids = [0u32; 3];
                for (&c, id) in kids[..k].iter().zip(&mut ids) {
                    let (mut c, mut r) = (c, self.recs.get(c as usize));
                    // (An alias is never marked done.)
                    if r >> TAG == T_ALIAS {
                        c = (r & ID_MASK) as u32;
                        r = self.recs.get(c as usize);
                    }
                    if r & DONE != 0 {
                        *id = r as u32;
                    } else {
                        stack.push(c);
                        ready = false;
                    }
                }
                if !ready {
                    continue;
                }
                let e = |i: usize| ExprId(ids[i]);
                let id = match t {
                    T_APP => add_node(env, append, ExprNode::App(e(0), e(1)))?,
                    T_LAM | T_PI => {
                        let (bi, name) = (bits_bi(r >> 32), NameId(binder_side(&*self.side, r)[0]));
                        add_node(
                            env,
                            append,
                            if t == T_PI {
                                ExprNode::Pi(bi, name, e(0), e(1))
                            } else {
                                ExprNode::Lam(bi, name, e(0), e(1))
                            },
                        )?
                    }
                    _ => add(env, append, decode(&*self.side, r), ids)?,
                };
                self.recs.set(top as usize, DONE | id as u64);
                self.mark(top as usize);
                stack.pop();
            }
            Ok(())
        })();
        self.stack = stack;
        res?;
        Ok(ExprId(self.recs.get(i as usize) as u32))
    }

    /// Intern the leaf of record `r` (see [`Pend`]): its arena id.
    #[inline(always)]
    fn intern_leaf(&self, env: &mut Env, r: u64) -> R<u32> {
        let o = r as u32 as usize;
        let flags = r >> 32 & LEAF_FLAGS;
        let (w0, w1) = (self.side.get(o), self.side.get(o + 1));
        let node = match flags & 7 {
            K_BVAR => ExprNode::BVar(w0),
            K_SORT => ExprNode::Sort(LevelId(w0)),
            K_CONST => ExprNode::Const(NameId(w0), LevelList(w1)),
            K_NAT => ExprNode::NatSmall(w0, w1),
            _ => ExprNode::Str(StrId(w0)),
        };
        Ok(env.exprs.append_leaf(node, flags >> 3 & 1 != 0)?.0)
    }

    /// Intern the leaves among records `rolled..upto` (the reader leaves
    /// them for the stage that adds to the arena), in order.
    pub(super) fn roll(&mut self, env: &mut Env, upto: usize) -> R<()> {
        for x in self.rolled..upto {
            let r = self.recs.get(x);
            if r >> TAG == T_LEAF {
                let id = self.intern_leaf(env, r)?;
                self.recs.set(x, DONE | id as u64);
            }
        }
        self.rolled = self.rolled.max(upto);
        Ok(())
    }

    /// A theorem's value: its arena id if it is interned, else a lazy
    /// placeholder.
    pub(super) fn value(&mut self, id: u64) -> R<ExprId> {
        let i = self.real(id as u32);
        if let Some(a) = self.known(i) {
            return Ok(ExprId(a));
        }
        let k = self.roots.len() as u32;
        if k >= u32::MAX - LAZY_BASE {
            return Err(Fail::from(Overflow("too many theorems")));
        }
        self.roots.push(i);
        self.starts.push(i.min(self.from as u32));
        if (i as usize) < self.from {
            self.old_roots.push(i);
        }
        Ok(ExprId(LAZY_BASE + k))
    }

    /// At the end of a declaration.
    #[inline(always)]
    pub(super) fn decl_done(&mut self) {
        self.from = self.n;
    }

    /// Intern every record, and give each expression id's arena id (in
    /// order) and each lazy value's.
    pub(super) fn into_eager(self, env: &mut Env, append: bool) -> R<(Vec<u32>, Vec<u32>)> {
        // Children come first, so one pass in order does.
        for x in 0..self.n {
            let r = self.recs.get(x);
            if r & DONE != 0 {
                continue;
            }
            if tag(r) == T_ALIAS {
                self.recs.set(x, self.recs.get((r & ID_MASK) as usize));
                continue;
            }
            if tag(r) == T_LEAF {
                let id = self.intern_leaf(env, r)?;
                self.recs.set(x, DONE | id as u64);
                continue;
            }
            let n = decode(&*self.side, r);
            let (kids, k) = n.kids();
            let mut ids = [0u32; 3];
            for (&c, id) in kids[..k].iter().zip(&mut ids) {
                *id = self.recs.get(c as usize) as u32;
            }
            self.recs.set(x, DONE | add(env, append, n, ids)? as u64);
        }
        let ids: Vec<u32> = (0..self.n).map(|x| self.recs.get(x) as u32).collect();
        let roots = self.roots.iter().map(|&i| ids[i as usize]).collect();
        Ok((ids, roots))
    }

    /// Intern the records that a later declaration's records use (and
    /// the roots of values older than their declarations), so that each
    /// record left is used by its own declaration's value alone: built
    /// once here, not again for every value that uses it.
    fn promote_shared(&mut self, env: &mut Env, append: bool) -> R<()> {
        // Noted as the records were added, in order.
        for c in std::mem::take(&mut self.cands) {
            let c = self.real(c);
            if self.recs.get(c as usize) & DONE == 0 {
                self.promote_old(env, append, c)?;
            }
        }
        self.promote_old_roots(env, append)
    }

    fn promote_old_roots(&mut self, env: &mut Env, append: bool) -> R<()> {
        for i in std::mem::take(&mut self.old_roots) {
            if self.recs.get(i as usize) & DONE == 0 {
                self.promote_old(env, append, i)?;
            }
        }
        Ok(())
    }

    /// The source of the lazy values, once the read is done.
    pub(super) fn finish(mut self, env: &mut Env, append: bool) -> R<Option<Box<dyn LazyValues>>> {
        if self.roots.is_empty() {
            return Ok(None);
        }
        self.promote_shared(env, append)?;
        #[cfg(test)]
        let wide_test = tests::WIDE.get();
        #[cfg(not(test))]
        let wide_test = false;
        let wide = env.exprs.len() >= 1 << ID_BITS || wide_test;
        Ok(Some(Box::new(self.into_stored(wide))))
    }

    /// The records that values still need, renumbered in order (see
    /// [`Stored`]): what is interned (most records, by now) and the
    /// aliases go, and the children of what is left name an interned
    /// expression by its arena id. `wide` if an arena id may not fit an
    /// application record's field.
    ///
    /// Where each record went (a stored child reference: its arena id, or
    /// its new index) is kept in a table of its own, so that the pages of
    /// the records already passed go back to the system as the pass goes
    /// (the old and new tables would otherwise be held at once, at the
    /// peak of the read). One pass in order does it (children come first,
    /// so where they went is known), on this thread: a pass costs fewer
    /// instructions than counting, copying and putting the children right
    /// in ranges on several threads.
    fn into_stored(self, wide: bool) -> Stored {
        let Builder {
            mut recs,
            mut side,
            n,
            sn,
            mut roots,
            mut starts,
            ..
        } = self;
        // (The other stage, if any, is done with them.)
        let (Some(recs), Some(side)) = (Arc::get_mut(&mut recs), Arc::get_mut(&mut side)) else {
            panic!("the lazy tables are still shared");
        };
        let (recs, side) = (recs.slice_mut(n), side.slice_mut(sn));
        // Each start, for now: the first record kept from it on (its
        // value's root, at the latest).
        for (s, &r) in starts.iter_mut().zip(&roots) {
            while *s < r && !kept(recs[*s as usize]) {
                *s += 1;
            }
        }
        let (out, out_side, fwd) = if wide {
            into_stored_here::<true>(recs, side)
        } else {
            into_stored_here::<false>(recs, side)
        };
        for r in &mut roots {
            *r = fwd[*r as usize];
        }
        for s in &mut starts {
            *s = fwd[*s as usize] & !ARENA;
        }
        drop(fwd);
        roots.shrink_to_fit();
        starts.shrink_to_fit();
        Stored {
            recs: out,
            side: out_side,
            roots,
            starts,
        }
    }
}

/// [`Builder::into_stored`] (`WIDE` as there).
fn into_stored_here<const WIDE: bool>(
    recs: &mut [u64],
    side: &mut [u32],
) -> (Zeroed<u64>, Zeroed<u32>, Zeroed<u32>) {
    let n = recs.len();
    let mut fwd: Zeroed<u32> = Zeroed::new(n);
    let mut out = Zeroed::new(n);
    let mut out_side = Zeroed::new(side.len() + if WIDE { 2 * n } else { 0 });
    let mut part = SidePart {
        words: &mut out_side,
        used: 0,
        base: 0,
    };
    let (fw, o) = (&mut fwd[..], &mut out[..]);
    let mut k = 0usize;
    // Side records come in the order of their records: those below
    // `side_done` are passed.
    let (mut side_done, mut side_from) = (0, 0);
    for lo in (0..n).step_by(RELEASE) {
        let hi = (lo + RELEASE).min(n);
        for i in lo..hi {
            let r = recs[i];
            let e = if r & DONE != 0 {
                ARENA | r as u32
            } else if tag(r) == T_ALIAS {
                fw[(r & ID_MASK) as usize]
            } else {
                let t = tag(r);
                o[k] = if t == T_APP && !WIDE {
                    let f = fw[(r >> ID_BITS & ID_MASK) as usize];
                    stored_app(f, fw[(r & ID_MASK) as usize])
                } else {
                    if t != T_APP {
                        side_done = r as u32 as usize;
                    }
                    stored(side, 0, r, WIDE, &mut part, |c| fw[c as usize])
                };
                k += 1;
                k as u32 - 1
            };
            fw[i] = e;
        }
        crate::slab::release(&mut recs[lo.saturating_sub(RELEASE_MARGIN)..hi]);
        crate::slab::release(&mut side[side_from..side_done]);
        side_from = side_done.saturating_sub(2 * RELEASE_MARGIN);
    }
    let used = part.used;
    out.truncate(k);
    out_side.truncate(used);
    (out, out_side, fwd)
}

/// Whether record `r` stays in the stored table: compound, not interned.
#[inline(always)]
fn kept(r: u64) -> bool {
    r & DONE == 0 && tag(r) != T_ALIAS
}

/// Records that [`Builder::into_stored`] passes between giving pages
/// back, and how far back it gives them again (pages that straddle the
/// boundary of the last range: 64 KiB, the largest page size).
const RELEASE: usize = 1 << 18;
const RELEASE_MARGIN: usize = (64 << 10) / 8;

/// Where [`stored`] puts side records: their offset in the whole table.
trait SideOut {
    fn put(&mut self, words: &[u32]) -> u64;
}

impl SideOut for Vec<u32> {
    #[inline(always)]
    fn put(&mut self, words: &[u32]) -> u64 {
        let o = self.len() as u64;
        self.extend_from_slice(words);
        o
    }
}

/// A range's part of the side table, from offset `base` of the whole.
struct SidePart<'a> {
    words: &'a mut [u32],
    used: usize,
    base: u64,
}

impl SideOut for SidePart<'_> {
    #[inline(always)]
    fn put(&mut self, words: &[u32]) -> u64 {
        let o = self.base + self.used as u64;
        self.words[self.used..self.used + words.len()].copy_from_slice(words);
        self.used += words.len();
        o
    }
}

/// Record `r` (compound, not done) as a stored one, its side record (in
/// `side`, which starts at offset `side_base` of the whole) put in
/// `out_side`, its children's references given by `kid`.
#[inline(always)]
fn stored(
    side: &[u32],
    side_base: usize,
    r: u64,
    wide: bool,
    out_side: &mut impl SideOut,
    kid: impl Fn(u32) -> u32,
) -> u64 {
    let t = tag(r);
    if t == T_APP {
        let (f, a) = (
            kid((r >> ID_BITS & ID_MASK) as u32),
            kid((r & ID_MASK) as u32),
        );
        if wide {
            return T_APPS << TAG | out_side.put(&[f, a]);
        }
        return stored_app(f, a);
    }
    let from = r as u32 as usize - side_base;
    let o = match t {
        T_LET => {
            let f = &side[from..from + 4];
            out_side.put(&[f[0], kid(f[1]), kid(f[2]), kid(f[3])])
        }
        T_PROJ => {
            let f = &side[from..from + 3];
            out_side.put(&[f[0], f[1], kid(f[2])])
        }
        _ => {
            let f = &side[from..from + 3];
            out_side.put(&[f[0], kid(f[1]), kid(f[2])])
        }
    };
    r & !0xffff_ffff | o
}

/// A stored application of stored children `f` and `a` (fitting its
/// fields).
#[inline(always)]
fn stored_app(f: u32, a: u32) -> u64 {
    const _: () =
        assert!(APP_F_ARENA == (ARENA as u64) << 27 && APP_A_ARENA == (ARENA as u64) << 31);
    T_APP << TAG
        | ((f & ARENA) as u64) << 27
        | ((a & ARENA) as u64) << 31
        | ((f & !ARENA) as u64) << ID_BITS
        | (a & !ARENA) as u64
}

/// Node `n` in `sink`, its children being `ids` (in [`Node::kids`]'s
/// order); `owned` if no other value or interned term uses it (see
/// [`TermSink::expr_owned`]); `keep` if the sink keeps shared names
/// ([`TermSink::keeps_shared`]).
#[inline(always)]
fn make<S: TermSink + ?Sized>(
    sink: &mut S,
    n: Node,
    ids: [ExprId; 3],
    owned: bool,
    keep: bool,
) -> ExprId {
    let shared_name = |sink: &mut S, n| if keep { n } else { sink.shared_name(n) };
    let expr = |sink: &mut S, node| {
        if owned {
            sink.expr_owned(node)
        } else {
            sink.expr(node)
        }
    };
    match n {
        Node::App(..) => expr(sink, ExprNode::App(ids[0], ids[1])),
        Node::Bind { pi, bi, name, .. } => {
            let name = shared_name(sink, name);
            let (t, b) = (ids[0], ids[1]);
            let node = if pi {
                ExprNode::Pi(bi, name, t, b)
            } else {
                ExprNode::Lam(bi, name, t, b)
            };
            expr(sink, node)
        }
        Node::Let { name, nondep, .. } => {
            let name = shared_name(sink, name);
            let binder = LetBinder {
                name,
                ty: ids[0],
                value: ids[1],
                nondep,
            };
            sink.let_in(binder, ids[2])
        }
        Node::Proj(s, i, _) => {
            let s = shared_name(sink, s);
            expr(sink, ExprNode::Proj(s, i, ids[0]))
        }
    }
}

/// What [`Builder::exprs`] hands a constant line to: given its expected
/// id and the input from it, how many bytes it took and its arena id.
pub(super) type LeafLine<'a> = dyn FnMut(u64, &[u8]) -> Option<(usize, Leaf)> + 'a;

/// A constant line's term: interned (its arena id), or left for the stage
/// that adds to the arena.
pub(super) enum Leaf {
    Arena(u32),
    Pend(Pend),
}

/// Lines in a batch of [`Builder::exprs`].
const BATCH: usize = super::run::BATCH as usize;

/// Where [`Builder::exprs`] puts records: a batch at a time, to `recs`
/// and `side`.
struct Out<'a, const AHEAD: bool> {
    /// Records by id (modulo the batch's length).
    batch: &'a mut [u64; BATCH],
    side_batch: &'a mut [u32; 3 * BATCH],
    /// Side records in the batch.
    sn: usize,
    /// The side table's length with the batch.
    o: usize,
    recs: &'a mut Vec<u64>,
    side: &'a mut Vec<u32>,
    /// The names that map to themselves; binders with other names (in an
    /// export whose names are not so) take the slow way.
    names: u64,
    /// The records of earlier declarations (those below `old_from`), for
    /// [`note_old`].
    old: Option<&'a Words64>,
    old_from: usize,
    /// With `AHEAD` (a run read ahead, see [`Runs::take`]): every child
    /// below `first`, for [`Builder::append_run`] to note as [`note_old`]
    /// would have.
    cands: &'a mut Vec<u32>,
    /// With `AHEAD`: children below this are candidates (at most the run's
    /// first id, and at least where its declaration's expressions start).
    first: u64,
    /// With `AHEAD`: records known to be done, not candidates.
    done: Option<&'a Bits>,
    /// For constant lines (see [`Builder::exprs`]).
    leaf: Option<&'a mut LeafLine<'a>>,
}

impl<const AHEAD: bool> Out<'_, AHEAD> {
    /// A child `c` of a record: see [`note_old`], and `cands`.
    #[inline(always)]
    fn note(&mut self, c: u64) {
        if AHEAD {
            if c < self.first && !self.done.is_some_and(|d| d.get(c as usize)) {
                self.cands.push(c as u32);
            }
        } else {
            if let Some(old) = self.old {
                note_old(old, self.old_from, c, self.cands);
            }
        }
    }
}

impl<const AHEAD: bool> super::run::Records for Out<'_, AHEAD> {
    #[inline(always)]
    fn app(&mut self, id: u64, f: u64, a: u64) -> bool {
        if f >= id || a >= id {
            return false;
        }
        self.note(f);
        self.note(a);
        self.batch[id as usize % BATCH] = T_APP << TAG | f << ID_BITS | a;
        true
    }

    #[inline(always)]
    fn binder(&mut self, id: u64, pi: bool, bi: BinderInfo, name: u64, ty: u64, body: u64) -> bool {
        let o = self.o;
        if name >= self.names || ty >= id || body >= id || o > u32::MAX as usize - 4 {
            return false;
        }
        self.note(ty);
        self.note(body);
        let side = &mut self.side_batch.as_chunks_mut::<3>().0[self.sn % BATCH];
        *side = [name as u32, ty as u32, body as u32];
        self.sn += 1;
        self.o = o + 3;
        let t = if pi { T_PI } else { T_LAM };
        self.batch[id as usize % BATCH] = t << TAG | bi_bits(bi) << 32 | o as u64;
        true
    }

    #[inline(always)]
    fn leaf(&mut self, id: u64, s: &[u8]) -> Option<usize> {
        if self.o > u32::MAX as usize - 4 {
            return None;
        }
        let (n, e) = self.leaf.as_mut()?(id, s)?;
        match e {
            Leaf::Arena(e) => self.batch[id as usize % BATCH] = DONE | e as u64,
            Leaf::Pend(p) => {
                let o = self.o;
                self.side_batch.as_chunks_mut::<3>().0[self.sn % BATCH] = p.w;
                self.sn += 1;
                self.o = o + 3;
                self.batch[id as usize % BATCH] = T_LEAF << TAG | p.flags << 32 | o as u64;
            }
        }
        Some(n)
    }

    fn flush(&mut self, ids: std::ops::Range<u64>) {
        // At most a batch, from `ids.start` on (modulo its length).
        let (from, n) = (ids.start as usize % BATCH, (ids.end - ids.start) as usize);
        let first = n.min(BATCH - from);
        self.recs.extend_from_slice(&self.batch[from..from + first]);
        self.recs.extend_from_slice(&self.batch[..n - first]);
        self.side.extend_from_slice(&self.side_batch[..3 * self.sn]);
        self.sn = 0;
    }
}

/// In a stored record, a child that is an interned expression: its arena
/// id, with this bit (else it is a record's index).
const ARENA: u32 = 1 << 31;
/// In a stored application: its function, or its argument, is an arena id
/// (the bits `NEEDED` and the one below `TAG` are free once read).
const APP_F_ARENA: u64 = 1 << 58;
const APP_A_ARENA: u64 = NEEDED;

/// Stored record `r`, decoded: its children are records' indices or (with
/// [`ARENA`]) arena ids.
#[inline(always)]
fn decode_stored(side: &[u32], r: u64) -> Node {
    match tag(r) {
        T_APP => {
            const _: () =
                assert!(APP_F_ARENA == (ARENA as u64) << 27 && APP_A_ARENA == (ARENA as u64) << 31);
            Node::App(
                (r >> ID_BITS & ID_MASK) as u32 | (r >> 27) as u32 & ARENA,
                (r & ID_MASK) as u32 | (r >> 31) as u32 & ARENA,
            )
        }
        T_APPS => {
            let o = r as u32 as usize;
            Node::App(side[o], side[o + 1])
        }
        _ => decode(side, r),
    }
}

/// Theorem values of an export: the records they need, in the export's
/// order but numbered densely (no interned record, alias or record that
/// no value reaches), compound all; children as [`decode_stored`] says.
/// A root is a record's index, or an arena id (with [`ARENA`]); a start,
/// the index of the first record of its value's declaration.
struct Stored {
    recs: Zeroed<u64>,
    side: Zeroed<u32>,
    roots: Vec<u32>,
    starts: Vec<u32>,
}

/// Each thread's working space for [`Stored::decode`].
#[derive(Default)]
struct Scratch {
    /// Per record of the value's own range, from its start: the sink's
    /// id.
    own: Vec<u32>,
    /// Older records (from other declarations): the sink's ids, and the
    /// stack that builds them.
    memo: HashMap<u32, ExprId>,
    stack: Vec<u32>,
}

thread_local! {
    static SCRATCH: RefCell<Scratch> = RefCell::default();
}

impl LazyValues for Stored {
    fn decode(&self, _env: &Env, k: u32, sink: &mut dyn TermSink) -> Result<ExprId, String> {
        self.decode_in(k, sink)
    }

    fn decode_store(
        &self,
        _env: &Env,
        k: u32,
        sink: &mut crate::check::store::Store<'_>,
    ) -> Result<ExprId, String> {
        self.decode_in(k, sink)
    }

    fn count(&self) -> usize {
        self.roots.len()
    }

    fn heap_bytes(&self) -> usize {
        self.recs.len() * 8
            + self.side.len() * 4
            + (self.roots.capacity() + self.starts.capacity()) * 4
    }
}

impl Stored {
    /// Value `k`, built in `sink`.
    fn decode_in<S: TermSink + ?Sized>(&self, k: u32, sink: &mut S) -> Result<ExprId, String> {
        let (Some(&root), Some(&start)) = (self.roots.get(k as usize), self.starts.get(k as usize))
        else {
            return Err("internal: no such lazy value".into());
        };
        SCRATCH.with(|s| {
            let s = &mut *s.borrow_mut();
            s.memo.clear();
            s.stack.clear();
            self.build_own(root, start, sink, s)
        })
    }

    /// Value `root`, whose own records are those from `start` on: built
    /// in order (children first). Every one of them is part of the value:
    /// what else its declaration's lines held is interned or gone (see
    /// [`Builder::into_stored`]), and a declaration has one value. (Were
    /// one not, it would only be built for nothing.) Older records are
    /// built by [`Stored::build`].
    fn build_own<S: TermSink + ?Sized>(
        &self,
        root: u32,
        start: u32,
        sink: &mut S,
        s: &mut Scratch,
    ) -> Result<ExprId, String> {
        if root & ARENA != 0 {
            return Ok(sink.shared_expr(ExprId(root & !ARENA)));
        }
        let (recs, side) = (&self.recs, &self.side);
        let keep = sink.keeps_shared();
        s.own.clear();
        let kid = |c, sink: &mut S, s: &mut Scratch| self.own_kid(c, start, keep, sink, s);
        // Records of the value's own declaration are taken as used by it
        // alone (one that a later value uses too is built there again, by
        // `build`, hash-consed).
        for &r in &recs[start as usize..=root as usize] {
            let id = match decode_stored(side, r) {
                Node::App(f, a) => {
                    let (f, a) = (kid(f, sink, s)?, kid(a, sink, s)?);
                    sink.expr_owned(ExprNode::App(f, a))
                }
                n => {
                    let (kids, k) = n.kids();
                    let mut ids = [ExprId(0); 3];
                    for (&c, id) in kids[..k].iter().zip(&mut ids) {
                        *id = kid(c, sink, s)?;
                    }
                    make(sink, n, ids, true, keep)
                }
            };
            s.own.push(id.0);
        }
        Ok(ExprId(*s.own.last().expect("the root")))
    }

    /// The sink's id for child `c` of a record in [`Stored::build_own`]
    /// (its value's records being from `start` on).
    #[inline(always)]
    fn own_kid<S: TermSink + ?Sized>(
        &self,
        c: u32,
        start: u32,
        keep: bool,
        sink: &mut S,
        s: &mut Scratch,
    ) -> Result<ExprId, String> {
        if c & ARENA != 0 {
            let a = ExprId(c & !ARENA);
            Ok(if keep { a } else { sink.shared_expr(a) })
        } else if c >= start {
            Ok(ExprId(s.own[(c - start) as usize]))
        } else {
            self.build(c, sink, &mut s.memo, &mut s.stack)
        }
    }

    fn build<S: TermSink + ?Sized>(
        &self,
        root: u32,
        sink: &mut S,
        memo: &mut HashMap<u32, ExprId>,
        stack: &mut Vec<u32>,
    ) -> Result<ExprId, String> {
        let (recs, side) = (&self.recs, &self.side);
        // The sink's id for child `c`, if known.
        let done = |memo: &HashMap<u32, ExprId>, sink: &mut S, c: u32| {
            if c & ARENA != 0 {
                return Some(sink.shared_expr(ExprId(c & !ARENA)));
            }
            memo.get(&c).copied()
        };
        stack.push(root);
        while let Some(&top) = stack.last() {
            if done(memo, sink, top).is_some() {
                stack.pop();
                continue;
            }
            let n = decode_stored(side, recs[top as usize]);
            let (kids, k) = n.kids();
            let mut ready = true;
            for &c in &kids[..k] {
                if done(memo, sink, c).is_none() {
                    stack.push(c);
                    ready = false;
                }
            }
            if !ready {
                continue;
            }
            let mut ids = [ExprId(0); 3];
            for (&c, id) in kids[..k].iter().zip(&mut ids) {
                *id = done(memo, sink, c).expect("built");
            }
            let keep = sink.keeps_shared();
            let id = make(sink, n, ids, false, keep);
            memo.insert(top, id);
            stack.pop();
        }
        done(memo, sink, root).ok_or_else(|| "internal: unresolved value".into())
    }
}

#[cfg(test)]
mod tests {
    use crate::reader::{Options, read_file_with};

    thread_local! {
        /// Store applications as if arena ids did not fit their fields.
        pub(super) static WIDE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    }

    /// The kernel tests' exports and the prefix of `Init`'s (if `xz` can
    /// unpack it), read with lazy proofs (stored either way, on one
    /// thread or several), give the environment that reading them eagerly
    /// gives.
    #[test]
    fn lazy_values_match_eager() {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
        let mut paths: Vec<_> = std::fs::read_dir(root.join("tests/kernel/exports"))
            .expect("exports")
            .map(|e| e.expect("entry").path())
            .collect();
        let prefix =
            std::env::temp_dir().join(format!("init-prefix-{}.ndjson", std::process::id()));
        let unpacked = std::fs::File::create(&prefix).ok().is_some_and(|f| {
            std::process::Command::new("xz")
                .arg("-dc")
                .arg(root.join("bench/arena/pgo/init-prefix.ndjson.xz"))
                .stdout(f)
                .status()
                .is_ok_and(|s| s.success())
        });
        if unpacked {
            paths.push(prefix.clone());
        } else {
            eprintln!("xz cannot unpack the Init prefix: checking the small exports only");
        }
        let mut lazy_values = 0;
        for path in &paths {
            let Ok((eager, _)) = read_file_with(path, &Options::default()) else {
                continue;
            };
            for (wide, threads) in [(false, 1), (true, 1), (false, 4), (true, 4)] {
                WIDE.set(wide);
                let opts = Options {
                    lazy_proofs: true,
                    threads,
                };
                let (lazy, _) = read_file_with(path, &opts).expect("reads lazily too");
                WIDE.set(false);
                lazy_values += lazy.lazy_values();
                let d = crate::compare::compare(&eager, &lazy);
                assert!(
                    d.only_a.is_empty() && d.only_b.is_empty() && d.differ.is_empty(),
                    "{}, wide {wide}, {threads} threads: {:?}",
                    path.display(),
                    &d.differ[..d.differ.len().min(5)]
                );
            }
        }
        let _ = std::fs::remove_file(&prefix);
        assert!(lazy_values > 0, "some values are lazy");
    }

    /// With `NITROLEAN_EXPORT` set to an export file: reading it with lazy
    /// proofs gives the same environment as reading it eagerly (every
    /// lazily built value included).
    #[test]
    fn lazy_export_matches_eager() {
        let Some(path) = std::env::var_os("NITROLEAN_EXPORT") else {
            return;
        };
        let path = std::path::Path::new(&path);
        let (eager, _) = read_file_with(path, &Options::default()).expect("reads");
        let lazy_opts = Options {
            lazy_proofs: true,
            ..Options::default()
        };
        let (lazy, _) = read_file_with(path, &lazy_opts).expect("reads");
        assert!(lazy.lazy_values() > 0);
        let d = crate::compare::compare(&eager, &lazy);
        assert!(
            d.only_a.is_empty() && d.only_b.is_empty(),
            "same declarations"
        );
        assert!(
            d.differ.is_empty(),
            "differences: {:?}",
            &d.differ[..d.differ.len().min(5)]
        );
        assert_eq!(d.common, eager.decls.len());
    }
}
