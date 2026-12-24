//! The crate's interpreter against the theory's: the kernel evaluates the same programs.

mod common;
mod whole;

use common::w;
use pqois_kernel::export::{Constant, Expr, ExprId};
use pqois_kernel::kernels::KernelError;
use pqois_kernel::program::{Checker, Crossing, Op, Oracle, Size, Stm, Tape, Tapes, Tm, Unanswered, run};
use pqois_kernel::signature::{SIGNATURE_WORDS, key_of};
use pqois_kernel::theory::{File, Genesis};
use pqois_kernel::word::Word;

const VECTORS: &str = include_str!("../artifacts/vectors.ndjson");

/// `toy` of `lean/Pqois/Vectors.lean`.
struct Toy;
impl Oracle for Toy {
    fn hash(&self, a: Word, b: Word) -> Word {
        a.mul(w(3)).add(b.mul(w(5))).add(a.xor(b.shr(w(7)))).add(w(1))
    }
    fn external(&self, k: u32, a: Word, b: Word) -> Result<Word, Unanswered> {
        Ok(w(u128::from(k)).add(a.mul(w(7))).add(b))
    }
}

struct Random(u64);
impl Random {
    fn below(&mut self, n: u64) -> u64 {
        self.0 = self.0.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
        (self.0 >> 33) % n
    }
    /// Words of every size, and at the edges.
    fn word(&mut self) -> Word {
        match self.below(6) {
            0 => w(u128::from(self.below(4))),
            1 => w(u128::from(self.below(300))),
            2 => Word::power(self.below(256) as u32).sub(w(u128::from(self.below(2)))),
            3 => Word::ZERO.sub(w(u128::from(1 + self.below(3)))),
            4 => Word::from(u64::MAX - self.below(3)),
            _ => (0..8).fold(Word::ZERO, |a, _| a.shl(w(32)).add(w(u128::from(self.below(1 << 31))))),
        }
    }
    fn words(&mut self, n: u64) -> Vec<Word> {
        (0..n).map(|_| self.word()).collect()
    }
    fn term(&mut self, depth: u32) -> Tm {
        let tapes = [Tape::Vk, Tape::Pre, Tape::Post, Tape::In, Tape::Out, Tape::Ctx, Tape::Auth, Tape::Chal];
        let ops = [Op::Add, Op::Sub, Op::Mul, Op::And, Op::Or, Op::Xor, Op::Shl, Op::Shr, Op::Lt, Op::Eq];
        let index = |r: &mut Self| Box::new(Tm::Lit(w(u128::from(r.below(4)))));
        match if depth == 0 { self.below(4) } else { 2 + self.below(12) } {
            0 => Tm::Lit(self.word()),
            1 | 2 => Tm::Reg(self.below(4) as u32),
            3 => Tm::Read(tapes[self.below(8) as usize], index(self)),
            4 => Tm::Msg(index(self), self.term(depth - 1).into()),
            5 => Tm::Read(tapes[self.below(8) as usize], self.term(depth - 1).into()),
            6 => Tm::Hash(self.term(depth - 1).into(), self.term(depth - 1).into()),
            7 => Tm::External(self.below(5) as u32, self.term(depth - 1).into(), self.term(depth - 1).into()),
            _ => {
                let size = if self.below(2) == 0 { Size::Word } else { Size::Full };
                let op = ops[self.below(10) as usize];
                Tm::Op(op, size, self.term(depth - 1).into(), self.term(depth - 1).into())
            }
        }
    }
    fn statement(&mut self, depth: u32) -> Stm {
        match if depth == 0 { self.below(3) } else { self.below(9) } {
            0 | 1 => Stm::Set(self.below(4) as u32, self.term(2)),
            2 => Stm::Check(Tm::Op(Op::Or, Size::Full, self.term(1).into(), Tm::Lit(w(u128::from(self.below(8).min(1)))).into())),
            3 => Stm::Skip,
            4 | 5 => Stm::Cond(self.term(1), self.statement(depth - 1).into(), self.statement(depth - 1).into()),
            6 => Stm::Loop(self.below(5) as u32, self.below(4) as u32, self.statement(depth - 1).into()),
            _ => Stm::Seq(self.statement(depth - 1).into(), self.statement(depth - 1).into()),
        }
    }
}

/// Terms of the tests' own.
struct Bench {
    file: File,
}

impl Bench {
    fn new() -> Self {
        let mut file = Genesis::get().file().unwrap();
        file.export_mut().extend(VECTORS).unwrap();
        Self { file }
    }
    fn constant(&mut self, name: &str) -> ExprId {
        let x = self.file.export_mut();
        let n = x.find(name).unwrap();
        assert!(x.constant(n).is_some());
        x.expr(Expr::Const(n, vec![])).unwrap()
    }
    fn apply(&mut self, name: &str, args: &[ExprId]) -> ExprId {
        let f = self.constant(name);
        args.iter().fold(f, |f, a| self.file.export_mut().expr(Expr::App(f, *a)).unwrap())
    }
    fn word(&mut self, x: Word) -> ExprId {
        let n = self.file.export_mut().expr(Expr::Nat(x.to_decimal())).unwrap();
        self.apply("Pq.w", &[n])
    }
    /// A list at type `ty`, as `Pqois.lean` writes the type.
    fn list(&mut self, ty: ExprId, items: &[ExprId]) -> ExprId {
        let x = self.file.export_mut();
        let (nil, cons) = (x.find("List.nil").unwrap(), x.find("List.cons").unwrap());
        let nil = x.expr(Expr::Const(nil, vec![0])).unwrap();
        let cons = x.expr(Expr::Const(cons, vec![0])).unwrap();
        let app = |x: &mut pqois_kernel::export::Export, f, a| x.expr(Expr::App(f, a)).unwrap();
        let mut at = app(x, nil, ty);
        for i in items.iter().rev() {
            let c = app(x, cons, ty);
            let c = app(x, c, *i);
            at = app(x, c, at);
        }
        at
    }
    fn words(&mut self, xs: &[Word]) -> ExprId {
        let items: Vec<ExprId> = xs.iter().map(|x| self.word(*x)).collect();
        let ty = self.constant("Pq.W");
        self.list(ty, &items)
    }
    fn word_lists(&mut self, xs: &[Vec<Word>]) -> ExprId {
        let items: Vec<ExprId> = xs.iter().map(|x| self.words(x)).collect();
        let w = self.constant("Pq.W");
        let x = self.file.export_mut();
        let list = x.find("List").unwrap();
        let list = x.expr(Expr::Const(list, vec![0])).unwrap();
        let ty = x.expr(Expr::App(list, w)).unwrap();
        self.list(ty, &items)
    }
    /// Whether the kernel finds that `term` evaluates to `value`.
    fn evaluates(mut self, term: ExprId, value: Word) -> bool {
        let (goal, proof) = self.equation(term, value);
        let x = self.file.export_mut();
        x.conclude(goal, proof).unwrap();
        assert!(matches!(x.constant(x.find("0").unwrap()), Some(Constant::Theorem(..))));
        let says = Genesis::get().base().extend(x.text());
        assert!(matches!(says, Ok(_) | Err(KernelError::Refused(_))), "{says:?}");
        assert_eq!(whole::verdicts(x.text()), [says.is_ok(); 2], "the kernels do not agree");
        says.is_ok()
    }

    /// `term = value`, and a proof if they are the same by computation.
    fn equation(&mut self, term: ExprId, value: Word) -> (ExprId, ExprId) {
        let value = self.word(value);
        let ty = self.constant("Pq.W");
        let x = self.file.export_mut();
        let one = x.level_one().unwrap();
        let (eq, refl) = (x.find("Eq").unwrap(), x.find("Eq.refl").unwrap());
        let mut on = |f, args: &[ExprId]| {
            let f = x.expr(Expr::Const(f, vec![one])).unwrap();
            args.iter().fold(f, |f, a| x.expr(Expr::App(f, *a)).unwrap())
        };
        (on(eq, &[ty, term, value]), on(refl, &[ty, value]))
    }
}

#[test]
fn the_interpreter_is_the_theory() {
    let rejected = Word::ZERO.sub(Word::ONE);
    let mut r = Random(0x9E37_79B9);
    let (mut rejections, mut tried) = (0, 0);
    // Runs of many programs in one file each, so that the library is checked a few times and not hundreds.
    for round in 0..6 {
        let mut b = Bench::new();
        let mut sum = (b.word(Word::ZERO), Word::ZERO);
        for _ in 0..40 {
            let program = r.statement(4);
            let banks: Vec<Vec<Word>> = (0..8).map(|_| r.words(3)).collect();
            let messages: Vec<Vec<Word>> = (0..3).map(|_| r.words(3)).collect();
            let tapes = Tapes {
                vk: &banks[0],
                pre: &banks[1],
                post: &banks[2],
                inn: &banks[3],
                out: &banks[4],
                ctx: &banks[5],
                auth: &banks[6],
                challenges: &banks[7],
                messages: &messages,
            };
            let register = r.below(4) as u32;
            let mine = run(&program, tapes, &Toy).unwrap().map_or(rejected, |regs| regs[register as usize]);
            rejections += u32::from(mine == rejected);
            tried += 1;
            let args = [b.word_lists(&banks), b.word_lists(&messages), b.file.statement(&program), {
                b.file.export_mut().expr(Expr::Nat(register.to_string())).unwrap()
            }];
            let theirs = b.apply("Pq.outcome", &args);
            // A digest of all outcomes: `acc ← toy.hash acc outcome`.
            let toy = b.constant("Pq.toy");
            sum = (b.apply("Pq.Oracle.hash", &[toy, sum.0, theirs]), Toy.hash(sum.1, mine));
        }
        let (term, value) = sum;
        let wrong = round == 0;
        assert_eq!(b.evaluates(term, if wrong { value.add(Word::ONE) } else { value }), !wrong);
    }
    assert!(rejections > 5 && rejections < tried / 2, "{rejections} of {tried}");
}

/// `2^(2^60) = 0` is refuted by computing it. The kernel has a largest number.
#[test]
fn a_number_too_long_to_write_is_not_computed() {
    let mut b = Bench::new();
    let [one, long, zero] = ["1", "1152921504606846976", "0"]
        .map(|n| b.file.export_mut().expr(Expr::Nat(n.into())).unwrap());
    let shifted = b.apply("Nat.shiftLeft", &[one, long]);
    let compared = b.apply("Nat.beq", &[shifted, zero]);
    let (bool, no) = (b.constant("Bool"), b.constant("Bool.false"));
    let x = b.file.export_mut();
    let level = x.level_one().unwrap();
    let mut on = |f: &str, args: &[ExprId]| {
        let f = x.find(f).unwrap();
        let f = x.expr(Expr::Const(f, vec![level])).unwrap();
        args.iter().fold(f, |f, a| x.expr(Expr::App(f, *a)).unwrap())
    };
    let (goal, proof) = (on("Eq", &[bool, compared, no]), on("Eq.refl", &[bool, no]));
    let r = b.file.conclude(goal, proof);
    assert!(matches!(r, Err(KernelError::Refused(_))), "{r:?}");
}

/// Certificates that are small and take as long as one likes. There is no clock: they are refused, by a count
/// that is the same each time.
#[test]
fn a_proof_that_would_not_end_is_refused() {
    let run = |program: &Stm| {
        let mut b = Bench::new();
        let args = [b.word_lists(&[]), b.word_lists(&[]), b.file.statement(program), {
            b.file.export_mut().expr(Expr::Nat("1".into())).unwrap()
        }];
        let theirs = b.apply("Pq.outcome", &args);
        let (goal, proof) = b.equation(theirs, Word::ONE);
        b.file.conclude(goal, proof)
    };
    let hash = Stm::Set(1, Tm::Hash(Tm::Reg(1).into(), Tm::Reg(0).into()));
    // A run of `2^24` hashes, each a little deeper within a loop of 64.
    let long = (0..4).fold(hash, |s, i| Stm::Loop(64, 2 + i, s.into()));
    assert_eq!(run(&long), Err(KernelError::Exhausted));
    // A loop is as deep as it is long: this one is out of frames before it is out of steps.
    assert_eq!(run(&Stm::Loop(1 << 24, 0, Stm::Skip.into())), Err(KernelError::Exhausted));
    // What does end takes as many steps each time.
    let short = |n| run(&Stm::Seq(Stm::Loop(n, 0, Stm::Skip.into()).into(), Stm::Set(1, Tm::Lit(w(1))).into())).unwrap();
    assert_eq!(short(40), short(40));
    assert!(short(80).steps > short(40).steps && short(80).frames > short(40).frames);
}

/// A checker that hashes everything a crossing puts before it and compares the result.
#[test]
fn a_checker_reads_what_the_theory_says() {
    let mut r = Random(4242);
    let [cell, seq, pre, post] = [(); 4].map(|()| r.word());
    let (x, messages) = (Crossing { cell, seq, pre, post }, vec![r.words(2)]);
    let ctx = [cell, seq, pre, post, x.digest(&Toy)];
    let mut vk = r.words(2);
    let lit = |i: u64| Box::new(Tm::Lit(Word::from(i)));
    // One word past the end of each, too.
    let mut reads = Vec::new();
    let tapes: [(Tape, &[Word]); 8] = [
        (Tape::Vk, &vk),
        (Tape::Pre, &[pre]),
        (Tape::Post, &[post]),
        (Tape::In, &[]),
        (Tape::Out, &[]),
        (Tape::Ctx, &ctx),
        (Tape::Auth, &[]),
        (Tape::Chal, &[]),
    ];
    for (tape, words) in tapes {
        let here = words.iter().copied().chain([Word::ZERO]).enumerate();
        reads.extend(here.map(|(i, w)| (Tm::Read(tape, lit(i as u64)), w)));
    }
    reads.extend((0..2).map(|i| (Tm::Msg(lit(0), lit(i)), messages[0][i as usize])));
    let (all, sum) = reads.into_iter().fold((Tm::Lit(Word::ZERO), Word::ZERO), |(t, a), (read, w)| {
        (Tm::Hash(t.into(), read.into()), Toy.hash(a, w))
    });
    for right in [true, false] {
        if !right {
            vk[1] = vk[1].xor(Word::ONE);
        }
        let check = Stm::Check(Tm::Op(Op::Eq, Size::Full, all.clone().into(), Tm::Lit(sum).into()));
        let v = Checker { vk: vk.clone(), rounds: 0, bound: Word::ZERO, check };
        assert_eq!(v.accepts(&[0; 32], &x, &messages, &Toy), Ok(right));
        for says in [right, !right] {
            let mut b = Bench::new();
            let crossing = [cell, seq, pre, post].map(|x| b.word(x));
            let args = [b.file.checker(&v), b.apply("Pq.Crossing.mk", &crossing), b.word_lists(&messages)];
            let theirs = b.apply("Pq.crossingSays", &args);
            assert_eq!(b.evaluates(theirs, Word::from(u64::from(says))), says == right);
        }
    }
}

#[test]
fn keys_are_opened_as_the_theory_says() {
    let mut r = Random(77);
    for right in [true, false] {
        let mut b = Bench::new();
        let (seq, digest, signature) = (w(0xDEAD_BEEF), r.word().xor(Word::power(255)), r.words(SIGNATURE_WORDS as u64));
        let key = key_of(&Toy, seq, digest, &signature);
        let args = [b.constant("Pq.toy"), b.word(seq), b.word(digest), b.words(&signature), {
            b.file.export_mut().expr(Expr::Nat("0".into())).unwrap()
        }];
        let theirs = b.apply("Pq.keyOf", &args);
        assert_eq!(b.evaluates(theirs, if right { key } else { key.xor(Word::ONE) }), right);
    }
}
