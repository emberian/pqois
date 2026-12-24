//! The genesis signature, and the reading of programs as its terms and back.
//!
//! `artifacts/genesis.ndjson` is what `lean/Pqois.lean` states, in Lean's export format. Both kernels
//! check it on loading and its root must be the pinned one, so the statements built here mean what that
//! file says they mean.

use crate::export::{Binder, Constant, Export, Expr, ExprId, GateError, NameId};
use crate::kernels::{self, KernelError};
use crate::program::{Implementation, MAX_PROGRAM, MAX_TAPE, Op, Size, Stm, Store, Tape, Tm};
use crate::word::Word;
use pqois_witness::{Hash, keccak256};
use std::collections::HashMap;
use std::sync::OnceLock;

const GENESIS: &str = include_str!("../artifacts/genesis.ndjson");

/// Root of the genesis signature.
pub const GENESIS_ROOT: Hash = [
    0x89, 0xf8, 0xba, 0x32, 0x0d, 0xe8, 0x1a, 0x8a, 0x75, 0xee, 0x9b, 0x1c, 0xc8, 0x4d, 0xc0, 0x50,
    0x6a, 0x5a, 0xa8, 0xec, 0x57, 0x1a, 0x54, 0x98, 0x5d, 0x22, 0x23, 0xfa, 0xfb, 0x06, 0x5f, 0x25,
];

/// What a port is.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PortKind {
    /// A conserved balance.
    Asset,
    /// A key that changes only in a step it signed.
    Action,
    /// An action whose signature every step needs in which an asset leaves.
    Guard,
}

/// How everything leaves.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ExitRule {
    /// The holder of every key takes it.
    Keyed,
    /// Anyone sends it home.
    Free,
}

/// The checked signature.
pub struct Genesis {
    export: Export,
    root: Hash,
    names: HashMap<&'static str, NameId>,
}

/// A term is not a program: not built of constructors and numerals alone, or not the one term of the
/// program it reads as.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NotCode;

const NAMES: &[&str] = &[
    "Pq.Tape.vk", "Pq.Tape.pre", "Pq.Tape.post", "Pq.Tape.inn", "Pq.Tape.out", "Pq.Tape.ctx", "Pq.Tape.auth",
    "Pq.Tape.chal", "Pq.Size.word", "Pq.Size.full", "Pq.Op.add", "Pq.Op.sub", "Pq.Op.mul", "Pq.Op.and", "Pq.Op.or",
    "Pq.Op.xor", "Pq.Op.shl", "Pq.Op.shr", "Pq.Op.lt", "Pq.Op.eq", "Pq.Tm", "Pq.Tm.lit", "Pq.Tm.reg", "Pq.Tm.rd",
    "Pq.Tm.msg", "Pq.Tm.hash", "Pq.Tm.ext", "Pq.Tm.op", "Pq.Stm.skip", "Pq.Stm.set", "Pq.Stm.check", "Pq.Stm.seq",
    "Pq.Stm.cond", "Pq.Stm.loop", "Pq.Kind", "Pq.Kind.asset", "Pq.Kind.action", "Pq.Kind.guard", "Pq.Exit.keyed",
    "Pq.Exit.free", "Pq.Spec.mk", "Pq.Store.opened", "Pq.Store.committed", "Pq.Impl.mk", "Pq.Member", "Pq.Member.mk",
    "Pq.Oracle", "Pq.Oracle.mk", "Pq.W", "Pq.Admits", "Pq.Migrates", "Pq.Carries", "Pq.carry", "Nat", "List.nil",
    "List.cons", "Bool", "Bool.true", "Eq.refl", "False",
];

const TAPES: [(Tape, &str); 8] = [
    (Tape::Vk, "Pq.Tape.vk"),
    (Tape::Pre, "Pq.Tape.pre"),
    (Tape::Post, "Pq.Tape.post"),
    (Tape::In, "Pq.Tape.inn"),
    (Tape::Out, "Pq.Tape.out"),
    (Tape::Ctx, "Pq.Tape.ctx"),
    (Tape::Auth, "Pq.Tape.auth"),
    (Tape::Chal, "Pq.Tape.chal"),
];
const SIZES: [(Size, &str); 2] = [(Size::Word, "Pq.Size.word"), (Size::Full, "Pq.Size.full")];
const OPS: [(Op, &str); 10] = [
    (Op::Add, "Pq.Op.add"),
    (Op::Sub, "Pq.Op.sub"),
    (Op::Mul, "Pq.Op.mul"),
    (Op::And, "Pq.Op.and"),
    (Op::Or, "Pq.Op.or"),
    (Op::Xor, "Pq.Op.xor"),
    (Op::Shl, "Pq.Op.shl"),
    (Op::Shr, "Pq.Op.shr"),
    (Op::Lt, "Pq.Op.lt"),
    (Op::Eq, "Pq.Op.eq"),
];
const STORES: [(Store, &str); 2] = [(Store::Opened, "Pq.Store.opened"), (Store::Committed, "Pq.Store.committed")];

fn named<T: PartialEq>(table: &[(T, &'static str)], x: &T) -> &'static str {
    table.iter().find(|(y, _)| y == x).map_or("", |(_, n)| n)
}

impl Genesis {
    /// Read a signature and have the kernels check it.
    pub fn read(text: &str) -> Result<Self, KernelError> {
        let export = Export::genesis(text)?;
        kernels::check(export.text())?;
        let mut names = HashMap::new();
        for n in NAMES {
            names.insert(*n, export.find(n).ok_or_else(|| GateError::Missing((*n).into()))?);
        }
        let root = keccak256(&[b"pqois/v1/kernel/genesis", text.as_bytes()]);
        let g = Self { export, root, names };
        if g.oracle_is_words() { Ok(g) } else { Err(GateError::Missing("a word function".into()).into()) }
    }

    /// The signature shipped with this crate.
    pub fn get() -> &'static Self {
        static LOADED: OnceLock<Genesis> = OnceLock::new();
        LOADED.get_or_init(|| {
            let g = Self::read(GENESIS).unwrap_or_else(|e| panic!("the shipped signature checks: {e:?}"));
            assert!(g.root == GENESIS_ROOT, "the shipped signature is not the pinned one: its root is {:02x?}", g.root);
            g
        })
    }

    pub fn root(&self) -> Hash {
        self.root
    }

    /// Whether what the statements are quantified over is functions `W → … → W` and nothing else. Such a
    /// thing exists, and is no assumption in disguise.
    fn oracle_is_words(&self) -> bool {
        let x = &self.export;
        let is = |e: ExprId, n: &str| matches!(x.node(e), Expr::Const(c, us) if *c == self.names[n] && us.is_empty());
        let Some(Constant::Constructor(mut at)) = x.constant(self.names["Pq.Oracle.mk"]).cloned() else { return false };
        while let Expr::Pi(_, field, rest, _) = *x.node(at) {
            let mut f = field;
            while let Expr::Pi(_, a, b, _) = *x.node(f) {
                if !is(a, "Pq.W") {
                    return false;
                }
                f = b;
            }
            if f == field || !is(f, "Pq.W") {
                return false;
            }
            at = rest;
        }
        is(at, "Pq.Oracle")
    }

    /// A file that continues the signature.
    pub fn file(&'static self) -> Result<File, GateError> {
        File::new(self)
    }

    /// The first constant of the expression that the signature does not declare.
    pub(crate) fn foreign(&self, x: &Export, e: ExprId) -> Option<String> {
        let (mut todo, mut seen) = (vec![e], std::collections::HashSet::new());
        while let Some(e) = todo.pop() {
            if seen.insert(e) {
                if let Expr::Const(n, _) | Expr::Proj(n, ..) = x.node(e)
                    && self.export.constant(*n).is_none()
                {
                    return Some(x.dotted(*n).into());
                }
                todo.extend(x.node(e).children());
            }
        }
        None
    }
}

/// An export file that starts with the signature: a certificate's declarations are added to it, then the
/// goal, which is written here from the cell's identity and the code the node will run.
pub struct File {
    genesis: &'static Genesis,
    pub(crate) x: Export,
    one: u32,
}

/// Terms that a well-formed table of the signature's names always gives.
const WRITTEN: &str = "every entry the term mentions is in the file";

impl File {
    fn new(genesis: &'static Genesis) -> Result<Self, GateError> {
        let mut x = genesis.export.clone();
        let one = x.level_one().ok_or(GateError::TooLarge)?;
        Ok(Self { genesis, x, one })
    }

    /// The file itself, to add to.
    pub fn export_mut(&mut self) -> &mut Export {
        &mut self.x
    }

    fn put(&mut self, e: Expr) -> ExprId {
        self.x.expr(e).expect(WRITTEN)
    }
    fn c(&mut self, name: &'static str) -> ExprId {
        let n = self.genesis.names[name];
        self.put(Expr::Const(n, vec![]))
    }
    pub(crate) fn on(&mut self, name: &'static str, args: &[ExprId]) -> ExprId {
        let f = self.c(name);
        self.apps(f, args)
    }
    pub(crate) fn apps(&mut self, f: ExprId, args: &[ExprId]) -> ExprId {
        args.iter().fold(f, |f, a| self.put(Expr::App(f, *a)))
    }

    // ----- data to terms -----

    fn nat(&mut self, n: Word) -> ExprId {
        self.put(Expr::Nat(n.to_decimal()))
    }
    fn small(&mut self, n: u32) -> ExprId {
        self.nat(Word::from(u64::from(n)))
    }

    /// A list at a type in `Type`.
    pub(crate) fn list(&mut self, ty: &'static str, items: &[ExprId]) -> ExprId {
        let ty = self.c(ty);
        let (nil, cons) = (self.genesis.names["List.nil"], self.genesis.names["List.cons"]);
        let (nil, cons) = (self.put(Expr::Const(nil, vec![0])), self.put(Expr::Const(cons, vec![0])));
        let nil = self.apps(nil, &[ty]);
        items.iter().rev().fold(nil, |rest, item| self.apps(cons, &[ty, *item, rest]))
    }

    pub fn term(&mut self, t: &Tm) -> ExprId {
        let mut two = |n, a: &Tm, b: &Tm| {
            let ab = [self.term(a), self.term(b)];
            self.on(n, &ab)
        };
        match t {
            Tm::Msg(a, b) => two("Pq.Tm.msg", a, b),
            Tm::Hash(a, b) => two("Pq.Tm.hash", a, b),
            Tm::Lit(w) => {
                let n = self.nat(*w);
                self.on("Pq.Tm.lit", &[n])
            }
            Tm::Reg(r) => {
                let r = self.small(*r);
                self.on("Pq.Tm.reg", &[r])
            }
            Tm::Read(tape, i) => {
                let args = [self.c(named(&TAPES, tape)), self.term(i)];
                self.on("Pq.Tm.rd", &args)
            }
            Tm::External(k, a, b) => {
                let args = [self.small(*k), self.term(a), self.term(b)];
                self.on("Pq.Tm.ext", &args)
            }
            Tm::Op(o, z, a, b) => {
                let args = [self.c(named(&OPS, o)), self.c(named(&SIZES, z)), self.term(a), self.term(b)];
                self.on("Pq.Tm.op", &args)
            }
        }
    }

    /// A list of terms, as a view or a change of representation.
    pub fn terms(&mut self, ts: &[Tm]) -> ExprId {
        let items: Vec<ExprId> = ts.iter().map(|t| self.term(t)).collect();
        self.list("Pq.Tm", &items)
    }

    pub fn statement(&mut self, s: &Stm) -> ExprId {
        match s {
            Stm::Skip => self.c("Pq.Stm.skip"),
            Stm::Set(r, t) => {
                let args = [self.small(*r), self.term(t)];
                self.on("Pq.Stm.set", &args)
            }
            Stm::Check(t) => {
                let t = self.term(t);
                self.on("Pq.Stm.check", &[t])
            }
            Stm::Seq(a, b) => {
                let args = [self.statement(a), self.statement(b)];
                self.on("Pq.Stm.seq", &args)
            }
            Stm::Cond(c, a, b) => {
                let args = [self.term(c), self.statement(a), self.statement(b)];
                self.on("Pq.Stm.cond", &args)
            }
            Stm::Loop(n, r, b) => {
                let args = [self.small(*n), self.small(*r), self.statement(b)];
                self.on("Pq.Stm.loop", &args)
            }
        }
    }

    /// The one term of an implementation.
    pub fn implementation(&mut self, i: &Implementation) -> ExprId {
        let vk: Vec<ExprId> = i.vk.iter().map(|w| self.nat(*w)).collect();
        let args = [
            self.list("Nat", &vk),
            self.c(named(&STORES, &i.store)),
            self.small(i.width),
            self.small(i.rounds),
            self.nat(i.bound),
            self.statement(&i.check),
            self.terms(&i.view),
            self.term(&i.invariant),
        ];
        self.on("Pq.Impl.mk", &args)
    }

    fn ports(&mut self, ports: &[PortKind]) -> ExprId {
        let items: Vec<ExprId> = ports
            .iter()
            .map(|k| {
                self.c(match k {
                    PortKind::Asset => "Pq.Kind.asset",
                    PortKind::Action => "Pq.Kind.action",
                    PortKind::Guard => "Pq.Kind.guard",
                })
            })
            .collect();
        self.list("Pq.Kind", &items)
    }

    fn spec(&mut self, ports: &[PortKind], exit: ExitRule) -> ExprId {
        let exit = match exit {
            ExitRule::Keyed => "Pq.Exit.keyed",
            ExitRule::Free => "Pq.Exit.free",
        };
        let args = [self.ports(ports), self.c(exit)];
        self.on("Pq.Spec.mk", &args)
    }

    // ----- statements -----

    /// `∀ O, T₁ O → … → claim O args`, where the `T`s are what the certificate assumes.
    fn for_every_oracle(&mut self, trust: &[NameId], claim: &'static str, args: &[ExprId]) -> ExprId {
        let oracle = self.put(Expr::Var(trust.len() as u16));
        let mut goal = self.on(claim, &[&[oracle][..], args].concat());
        for (i, t) in trust.iter().enumerate().rev() {
            let (t, o) = (self.put(Expr::Const(*t, vec![])), self.put(Expr::Var(i as u16)));
            let hypothesis = self.apps(t, &[o]);
            goal = self.put(Expr::Pi(0, hypothesis, goal, Binder::Default));
        }
        let oracle = self.c("Pq.Oracle");
        self.put(Expr::Pi(0, oracle, goal, Binder::Default))
    }

    pub fn admits(&mut self, ports: &[PortKind], exit: ExitRule, code: &Implementation, trust: &[NameId]) -> ExprId {
        let args = [self.spec(ports, exit), self.implementation(code)];
        self.for_every_oracle(trust, "Pq.Admits", &args)
    }

    pub fn migrates(&mut self, old: &Implementation, new: &Implementation, map: &[Tm], trust: &[NameId]) -> ExprId {
        let args = [self.implementation(old), self.implementation(new), self.terms(map)];
        self.for_every_oracle(trust, "Pq.Migrates", &args)
    }

    /// `(∀ O, Admits O spec code) → False`.
    pub fn refutes(&mut self, ports: &[PortKind], exit: ExitRule, code: &Implementation) -> ExprId {
        let args = [self.admits(ports, exit, code, &[]), self.c("False")];
        self.put(Expr::Pi(0, args[0], args[1], Binder::Default))
    }

    /// The transport statement for a group of cells, each with the port at which it holds the asset, and
    /// its proof from the theorem `carry`. The proof checks only if each of these is an asset port.
    pub fn transport(&mut self, group: &[(&[PortKind], &[Tm], u32)]) -> (ExprId, ExprId) {
        let members: Vec<ExprId> = group
            .iter()
            .map(|(ports, view, port)| {
                let args = [self.ports(ports), self.terms(view), self.small(*port)];
                self.on("Pq.Member.mk", &args)
            })
            .collect();
        let g = self.list("Pq.Member", &members);
        let refl = self.genesis.names["Eq.refl"];
        let refl = self.put(Expr::Const(refl, vec![self.one]));
        let args = [self.c("Bool"), self.c("Bool.true")];
        let all = self.apps(refl, &args);
        (self.on("Pq.Carries", &[g]), self.on("Pq.carry", &[g, all]))
    }

    /// Write the goal with its proof, and have both kernels check the whole file.
    pub fn conclude(mut self, goal: ExprId, proof: ExprId) -> Result<(), KernelError> {
        self.x.conclude(goal, proof).ok_or_else(|| GateError::Redeclared("0".into()))?;
        kernels::check(self.x.text())
    }

    // ----- terms to data -----

    /// The program a term is. It must be the one term of the program it reads as, so nothing in it can be
    /// unfolded or computed, what it says is what it shows, and a program has one digest.
    pub fn extract(&mut self, code: ExprId) -> Result<Implementation, NotCode> {
        let i = Reader::new(self).implementation(code).ok_or(NotCode)?;
        if self.implementation(&i) == code { Ok(i) } else { Err(NotCode) }
    }

    /// The change of representation a term is.
    pub fn extract_map(&mut self, map: ExprId) -> Result<Vec<Tm>, NotCode> {
        let m = Reader::new(self).terms(map).ok_or(NotCode)?;
        if self.terms(&m) == map { Ok(m) } else { Err(NotCode) }
    }
}

/// Reads programs off terms, up to a size that counts shared parts each time they occur.
struct Reader<'a> {
    x: &'a Export,
    room: u64,
}

impl<'a> Reader<'a> {
    fn new(f: &'a File) -> Self {
        Self { x: &f.x, room: 2 * MAX_PROGRAM + 2 * MAX_TAPE as u64 }
    }

    /// The constant a term applies, and its arguments.
    fn open(&mut self, mut e: ExprId) -> Option<(&'a str, Vec<ExprId>)> {
        self.room = self.room.checked_sub(1)?;
        let mut args = Vec::new();
        while let Expr::App(f, a) = *self.x.node(e) {
            args.push(a);
            e = f;
        }
        args.reverse();
        let Expr::Const(n, _) = self.x.node(e) else { return None };
        Some((self.x.dotted(*n), args))
    }

    fn one_of<T: Copy>(&mut self, table: &[(T, &'static str)], e: ExprId) -> Option<T> {
        let (n, args) = self.open(e)?;
        table.iter().find(|(_, m)| args.is_empty() && *m == n).map(|(x, _)| *x)
    }
    fn nat(&self, e: ExprId) -> Option<Word> {
        let Expr::Nat(n) = self.x.node(e) else { return None };
        Word::from_decimal(n)
    }
    fn small(&self, e: ExprId) -> Option<u32> {
        self.nat(e)?.as_u64()?.try_into().ok()
    }

    fn list<T>(&mut self, mut e: ExprId, item: impl Fn(&mut Self, ExprId) -> Option<T>) -> Option<Vec<T>> {
        let mut out = Vec::new();
        loop {
            let (n, args) = self.open(e)?;
            match (n, args.as_slice()) {
                ("List.nil", [_]) => return Some(out),
                ("List.cons", [_, a, rest]) => {
                    out.push(item(self, *a)?);
                    e = *rest;
                }
                _ => return None,
            }
        }
    }

    fn terms(&mut self, e: ExprId) -> Option<Vec<Tm>> {
        self.list(e, Self::term)
    }

    fn term(&mut self, e: ExprId) -> Option<Tm> {
        let (n, args) = self.open(e)?;
        Some(match (n, args.as_slice()) {
            ("Pq.Tm.lit", [n]) => Tm::Lit(self.nat(*n)?),
            ("Pq.Tm.reg", [r]) => Tm::Reg(self.small(*r)?),
            ("Pq.Tm.rd", [t, i]) => Tm::Read(self.one_of(&TAPES, *t)?, self.term(*i)?.into()),
            ("Pq.Tm.msg", [a, b]) => Tm::Msg(self.term(*a)?.into(), self.term(*b)?.into()),
            ("Pq.Tm.hash", [a, b]) => Tm::Hash(self.term(*a)?.into(), self.term(*b)?.into()),
            ("Pq.Tm.ext", [k, a, b]) => Tm::External(self.small(*k)?, self.term(*a)?.into(), self.term(*b)?.into()),
            ("Pq.Tm.op", [o, z, a, b]) => {
                let (o, z) = (self.one_of(&OPS, *o)?, self.one_of(&SIZES, *z)?);
                Tm::Op(o, z, self.term(*a)?.into(), self.term(*b)?.into())
            }
            _ => return None,
        })
    }

    fn statement(&mut self, e: ExprId) -> Option<Stm> {
        let (n, args) = self.open(e)?;
        Some(match (n, args.as_slice()) {
            ("Pq.Stm.skip", []) => Stm::Skip,
            ("Pq.Stm.set", [r, t]) => Stm::Set(self.small(*r)?, self.term(*t)?),
            ("Pq.Stm.check", [t]) => Stm::Check(self.term(*t)?),
            ("Pq.Stm.seq", [a, b]) => Stm::Seq(self.statement(*a)?.into(), self.statement(*b)?.into()),
            ("Pq.Stm.cond", [c, a, b]) => {
                Stm::Cond(self.term(*c)?, self.statement(*a)?.into(), self.statement(*b)?.into())
            }
            ("Pq.Stm.loop", [n, r, b]) => Stm::Loop(self.small(*n)?, self.small(*r)?, self.statement(*b)?.into()),
            _ => return None,
        })
    }

    fn implementation(&mut self, e: ExprId) -> Option<Implementation> {
        let (n, args) = self.open(e)?;
        let ("Pq.Impl.mk", [vk, store, width, rounds, bound, check, view, invariant]) = (n, args.as_slice()) else {
            return None;
        };
        Some(Implementation {
            vk: self.list(*vk, |r, e| r.nat(e))?,
            store: self.one_of(&STORES, *store)?,
            width: self.small(*width)?,
            rounds: self.small(*rounds)?,
            bound: self.nat(*bound)?,
            check: self.statement(*check)?,
            view: self.terms(*view)?,
            invariant: self.term(*invariant)?,
        })
    }
}
