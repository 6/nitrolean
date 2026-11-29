//! A second thread for the ordered apply of a file with lazy proofs.
//!
//! The thread that applies the lines in order (see `map_lines_par`) keeps
//! the names, the levels and the records of the lazy table, and leaves two
//! kinds of work to a back stage on a thread of its own, which lags behind:
//! - interning the leaves of the records (they are left as [`lazy`]'s
//!   pending leaves, with what the arena needs of them), and
//! - declaration lines: promoting the terms they use (see
//!   [`lazy::Builder::promote`]) and adding the declaration.
//!
//! An export lists children first, so a declaration line needs only
//! records that the front stage has written before it. The back stage owns
//! what that adds to: the expression arena and the declaration tables of
//! the environment (the [`Back`]'s `env` takes the place of those fields
//! of the state's), and marks records it interned in the lazy table. It
//! reads the table below the record count a line's message gives, and the
//! front stage never writes below it afterwards (it reads them, through
//! atomics). The back stage interns the leaves below that count, in order,
//! before it promotes, so the arena gets its nodes in the order that
//! applying every line on one thread gives.
//!
//! The front stage takes the back stage's state to apply the lines that
//! need it (an inductive record, a huge literal, ...): see
//! [`State::pipe_pause`]; it is given back at the next declaration line.
//!
//! An error of the back stage (a promotion or a declaration that fails)
//! is kept with its line; the front stage goes on, and the earlier line's
//! error is the one read reports.

use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::mpsc::{self, Receiver, Sender};

use super::lazy::Builder;
use super::{ErrorClass, Fail, R, State};
use crate::env::{Block, Decl, DeclKind, Env, NameList, RecRule};
use crate::expr::ExprId;
use crate::name::NameId;
use crate::strings::Overflow;

/// Declaration records in a message.
const BATCH: usize = 64;

/// What the front stage records of declaration records while the back
/// stage is working: the declarations as [`Decl`]s whose terms are
/// export ids (an `ExprId` holds the id, and a theorem's value is
/// resolved by [`lazy::Builder::value`]) and whose lists of names and
/// rules are ranges of `names` and `rules`. They are kept in the fields of
/// the front stage's environment that the back stage owns, and sent to it.
#[derive(Default)]
pub(super) struct Batch {
    decls: Vec<Decl>,
    blocks: Vec<Block>,
    names: Vec<NameId>,
    rules: Vec<RecRule>,
    marks: Vec<Mark>,
}

/// The end of a declaration record in a batch.
struct Mark {
    line: u64,
    /// The records before the record's expressions, and all there are.
    from: usize,
    p: usize,
    /// Its declarations are those up to this one.
    decls_end: u32,
}

enum Msg {
    Batch(Batch),
    /// Hand over the state (after interning the leaves below `p`), at
    /// line `line`.
    Sync {
        line: u64,
        p: usize,
    },
    /// Hand it over and stop.
    End {
        line: u64,
        p: usize,
    },
    Resume(Box<Back>),
}

pub(super) enum BErr {
    Fail(Fail),
    Dup(NameId),
}

/// What the back stage works on.
pub(super) struct Back {
    /// With the arena, declarations, blocks, name and rule lists and the
    /// name index of the environment (the front stage's has the batch's
    /// meanwhile).
    env: Env,
    b: Builder,
    err: Option<(u64, BErr)>,
}

pub(super) struct Pipe {
    tx: Sender<Msg>,
    rx: Receiver<Box<Back>>,
    /// The back stage's state while the front stage has it.
    parked: Option<Box<Back>>,
    failed: Arc<AtomicBool>,
    marks: Vec<Mark>,
}

/// Exchange the parts of the environment the back stage owns.
fn swap_env(a: &mut Env, b: &mut Env) {
    std::mem::swap(&mut a.exprs, &mut b.exprs);
    std::mem::swap(&mut a.decls, &mut b.decls);
    std::mem::swap(&mut a.blocks, &mut b.blocks);
    std::mem::swap(&mut a.name_pool, &mut b.name_pool);
    std::mem::swap(&mut a.rule_pool, &mut b.rule_pool);
    std::mem::swap(&mut a.by_name, &mut b.by_name);
}

fn names_of(env: &mut Env, names: &[NameId], l: NameList) -> Result<NameList, BErr> {
    let ns = &names[l.start as usize..(l.start + l.len) as usize];
    env.push_names(ns)
        .ok_or_else(|| BErr::Fail(Overflow("too many names in declaration lists").into()))
}

impl Back {
    /// Intern what a batch of declaration records refers to, and add its
    /// declarations, in order: its first error, with its line.
    fn batch(&mut self, bt: &Batch) -> Result<(), (u64, BErr)> {
        let mut first = 0usize;
        for (k, mk) in bt.marks.iter().enumerate() {
            let line = mk.line;
            self.b.set_range(mk.from, mk.p);
            let Back { env, b, .. } = self;
            b.roll(env, mk.p).map_err(|f| (line, BErr::Fail(f)))?;
            let start = self.env.decls.len() as u32;
            for d in &bt.decls[first..mk.decls_end as usize] {
                let d = self.resolve(d, bt).map_err(|e| (line, e))?;
                push_decl(&mut self.env, d).map_err(|e| (line, e))?;
            }
            first = mk.decls_end as usize;
            self.env.blocks.push(Block {
                start,
                kind: bt.blocks[k].kind,
            });
            self.b.decl_done();
        }
        Ok(())
    }

    /// `d`, its terms interned and its lists in the environment.
    fn resolve(&mut self, d: &Decl, bt: &Batch) -> Result<Decl, BErr> {
        let fail = BErr::Fail;
        let level_params = names_of(&mut self.env, &bt.names, d.level_params)?;
        let ty = self
            .b
            .promote(&mut self.env, true, d.ty.0 as u64)
            .map_err(fail)?;
        let term = |s: &mut Self, e: ExprId| -> Result<ExprId, BErr> {
            s.b.promote(&mut s.env, true, e.0 as u64).map_err(fail)
        };
        let kind = match d.kind {
            DeclKind::Axiom { .. } | DeclKind::Quot { .. } | DeclKind::Constructor { .. } => d.kind,
            DeclKind::Definition {
                value,
                hints,
                safety,
                all,
            } => DeclKind::Definition {
                value: term(self, value)?,
                hints,
                safety,
                all: names_of(&mut self.env, &bt.names, all)?,
            },
            DeclKind::Theorem { value, all } => DeclKind::Theorem {
                value: self.b.value(value.0 as u64).map_err(fail)?,
                all: names_of(&mut self.env, &bt.names, all)?,
            },
            DeclKind::Opaque {
                value,
                all,
                is_unsafe,
            } => DeclKind::Opaque {
                value: term(self, value)?,
                all: names_of(&mut self.env, &bt.names, all)?,
                is_unsafe,
            },
            DeclKind::Inductive {
                num_params,
                num_indices,
                all,
                ctors,
                num_nested,
                is_rec,
                is_reflexive,
                is_unsafe,
            } => DeclKind::Inductive {
                num_params,
                num_indices,
                all: names_of(&mut self.env, &bt.names, all)?,
                ctors: names_of(&mut self.env, &bt.names, ctors)?,
                num_nested,
                is_rec,
                is_reflexive,
                is_unsafe,
            },
            DeclKind::Recursor {
                all,
                num_params,
                num_indices,
                num_motives,
                num_minors,
                rules,
                k,
                is_unsafe,
            } => {
                let all = names_of(&mut self.env, &bt.names, all)?;
                let mut out = Vec::with_capacity(rules.len as usize);
                for r in &bt.rules[rules.start as usize..(rules.start + rules.len) as usize] {
                    out.push(RecRule {
                        ctor: r.ctor,
                        nfields: r.nfields,
                        rhs: term(self, r.rhs)?,
                    });
                }
                let rules = self
                    .env
                    .push_rules(&out)
                    .ok_or_else(|| BErr::Fail(Overflow("too many recursor rules").into()))?;
                DeclKind::Recursor {
                    all,
                    num_params,
                    num_indices,
                    num_motives,
                    num_minors,
                    rules,
                    k,
                    is_unsafe,
                }
            }
        };
        Ok(Decl {
            name: d.name,
            level_params,
            ty,
            kind,
        })
    }
}

fn push_decl(env: &mut Env, d: Decl) -> Result<(), BErr> {
    let idx = match u32::try_from(env.decls.len()) {
        Ok(i) if i < u32::MAX => i,
        _ => return Err(BErr::Fail(Overflow("too many declarations").into())),
    };
    if env.by_name.insert(d.name, idx).is_some() {
        return Err(BErr::Dup(d.name));
    }
    env.decls.push(d);
    Ok(())
}

fn back_main(
    rx: Receiver<Msg>,
    tx: Sender<Box<Back>>,
    mut back: Box<Back>,
    failed: Arc<AtomicBool>,
) {
    loop {
        let (line, p, end) = match rx.recv() {
            Ok(Msg::Batch(batch)) => {
                if back.err.is_none()
                    && let Err(e) = back.batch(&batch)
                {
                    back.err = Some(e);
                    failed.store(true, Ordering::Release);
                }
                continue;
            }
            Ok(Msg::Sync { line, p }) => (line, p, false),
            Ok(Msg::End { line, p }) => (line, p, true),
            Ok(Msg::Resume(_)) | Err(_) => return,
        };
        if back.err.is_none() {
            let Back { env, b, .. } = &mut *back;
            if let Err(f) = b.roll(env, p) {
                back.err = Some((line, BErr::Fail(f)));
                failed.store(true, Ordering::Release);
            }
        }
        if tx.send(back).is_err() || end {
            return;
        }
        match rx.recv() {
            Ok(Msg::Resume(b)) => back = b,
            _ => return,
        }
    }
}

impl State {
    /// Start the back stage on `sc` (with lazy proofs and without
    /// hash-consing).
    pub(super) fn pipe_start<'scope, 'env>(
        &mut self,
        sc: &'scope std::thread::Scope<'scope, 'env>,
    ) {
        if !self.append || self.pipe.is_some() {
            return;
        }
        let Some(lazy) = self.lazy.as_deref_mut() else {
            return;
        };
        let mut back = Box::new(Back {
            env: Env::default(),
            b: lazy.back(),
            err: None,
        });
        swap_env(&mut self.env, &mut back.env);
        let (tx, mrx) = mpsc::channel();
        let (rtx, rx) = mpsc::channel();
        let failed = Arc::new(AtomicBool::new(false));
        let f2 = failed.clone();
        sc.spawn(move || back_main(mrx, rtx, back, f2));
        self.pipe = Some(Pipe {
            tx,
            rx,
            parked: None,
            failed,
            marks: Vec::new(),
        });
        self.recording = true;
    }

    /// Whether the back stage has failed.
    #[inline(always)]
    pub(super) fn pipe_failed(&self) -> bool {
        self.pipe
            .as_ref()
            .is_some_and(|p| p.failed.load(Ordering::Acquire))
    }

    /// Send the batch (the declarations recorded in the environment).
    fn pipe_flush(&mut self) {
        let Some(p) = self.pipe.as_mut() else { return };
        if !self.recording || p.marks.is_empty() {
            return;
        }
        let bt = Batch {
            decls: std::mem::take(&mut self.env.decls),
            blocks: std::mem::take(&mut self.env.blocks),
            names: std::mem::take(&mut self.env.name_pool),
            rules: std::mem::take(&mut self.env.rule_pool),
            marks: std::mem::take(&mut p.marks),
        };
        let _ = p.tx.send(Msg::Batch(bt));
    }

    /// The end of a declaration record.
    #[inline(always)]
    pub(super) fn decl_done(&mut self) {
        let Some(lazy) = self.lazy.as_deref_mut() else {
            return;
        };
        if self.recording
            && let Some(p) = self.pipe.as_mut()
        {
            let (from, n) = lazy.range();
            p.marks.push(Mark {
                line: self.line,
                from,
                p: n,
                decls_end: self.env.decls.len() as u32,
            });
            lazy.decl_done();
            if p.marks.len() >= BATCH {
                self.pipe_flush();
            }
        } else {
            lazy.decl_done();
        }
    }

    /// Give the back stage its state again (if the front stage has it).
    pub(super) fn pipe_resume(&mut self) {
        let Some(p) = self.pipe.as_mut() else { return };
        if let Some(mut back) = p.parked.take() {
            let lazy = self.lazy.as_deref_mut().expect("lazy proofs");
            lazy.swap_back(&mut back.b);
            swap_env(&mut self.env, &mut back.env);
            let _ = p.tx.send(Msg::Resume(back));
            self.recording = true;
        }
    }

    /// The placeholder for an error of the back stage, which is reported
    /// by [`State::pipe_finish`] (its line comes before this one).
    pub(super) fn back_failed() -> Fail {
        Fail {
            class: ErrorClass::Malformed,
            msg: "internal error: the back stage failed".into(),
        }
    }

    /// Take the back stage's state, after it has done what it was sent:
    /// the environment and the lazy table are whole until
    /// [`State::pipe_resume`]. An error of the back stage is not reported
    /// here, but by [`State::pipe_finish`].
    pub(super) fn pipe_pause(&mut self) -> R<()> {
        if self.pipe.as_ref().is_none_or(|p| p.parked.is_some()) {
            return Ok(());
        }
        self.pipe_flush();
        let n = self.lazy.as_deref().expect("lazy proofs").range().1;
        let line = self.line;
        let p = self.pipe.as_mut().expect("pipe");
        let _ = p.tx.send(Msg::Sync { line, p: n });
        let mut back = p.rx.recv().expect("the back stage stopped");
        let failed = back.err.is_some();
        let lazy = self.lazy.as_deref_mut().expect("lazy proofs");
        lazy.swap_back(&mut back.b);
        swap_env(&mut self.env, &mut back.env);
        self.pipe.as_mut().expect("pipe").parked = Some(back);
        self.recording = false;
        if failed {
            return Err(Self::back_failed());
        }
        Ok(())
    }

    /// Stop the back stage, taking its state: the first error it met, with
    /// its line, if any.
    pub(super) fn pipe_finish(&mut self) -> Option<(u64, Fail)> {
        if let Some(e) = self.piped_err.take() {
            self.pipe = None;
            self.recording = false;
            return Some(e);
        }
        self.pipe.as_ref()?;
        let mut back = if self.pipe.as_ref().is_some_and(|p| p.parked.is_some()) {
            // Leaves may have come since the pause.
            let lazy = self.lazy.as_deref_mut().expect("lazy proofs");
            let n = lazy.range().1;
            let rolled = lazy.roll(&mut self.env, n);
            let mut p = self.pipe.take().expect("pipe");
            let mut back = p.parked.take().expect("parked");
            if let Err(f) = rolled
                && back.err.is_none()
            {
                back.err = Some((self.line, BErr::Fail(f)));
            }
            back
        } else {
            // (What was recorded after the last record's end is dropped.)
            self.pipe_flush();
            let n = self.lazy.as_deref().expect("lazy proofs").range().1;
            let line = self.line;
            let p = self.pipe.take().expect("pipe");
            let _ = p.tx.send(Msg::End { line, p: n });
            let mut back = p.rx.recv().expect("the back stage stopped");
            let lazy = self.lazy.as_deref_mut().expect("lazy proofs");
            lazy.swap_back(&mut back.b);
            swap_env(&mut self.env, &mut back.env);
            back
        };
        self.recording = false;
        let err = back.err.take();
        drop(back);
        err.map(|(line, e)| {
            let f = match e {
                BErr::Fail(f) => f,
                BErr::Dup(n) => Fail {
                    class: ErrorClass::Rejected,
                    msg: format!("constant {} is declared twice", self.env.names.display(n)),
                },
            };
            (line, f)
        })
    }
}
