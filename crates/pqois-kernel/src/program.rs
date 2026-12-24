//! Verifier programs, and the interpreter that runs exactly what a certificate is about.
//!
//! A verifier is `V^H : (vk, statement, proof) → Bool`: rounds of messages and challenges, then a program
//! over 256-bit registers with bounded loops, which reads tapes. The hash and the external verifiers are
//! an [`Oracle`], over which every certificate is quantified. A node runs programs under one of them,
//! [`Keccak`]: the hash, and whatever verifiers it has installed.

use crate::word::Word;
use pqois_witness::{Hash, keccak256};
use std::collections::BTreeMap;

/// Registers of the machine.
pub const REGISTERS: u32 = 64;
/// Rounds of an interactive verifier.
pub const MAX_ROUNDS: u32 = 64;
/// Words of a tape: a key, a state, a message. The theory's exits promise no longer message.
pub const MAX_TAPE: usize = 65_536;
/// Ports of a cell.
pub const MAX_PORTS: usize = 64;
/// Nodes of a program, its key aside.
pub const MAX_PROGRAM: u64 = 65_536;
/// Terms a run may evaluate, by a count that follows from the program alone.
pub const MAX_STEPS: u64 = 1 << 22;
/// What a hash and an external verifier count for.
const HASH_STEPS: u64 = 4;
const EXTERNAL_STEPS: u64 = 1 << 16;
/// Words that a [`Translator`] may write.
pub const MAX_TRANSLATED: u64 = 4_096;
/// Bits of a challenge, all of them drawn from the hash.
pub const CHALLENGE_BITS: u32 = 256;
/// Bits of round-by-round soundness an implementation must have.
pub const SOUNDNESS_BITS: u32 = 128;

/// What a program reads. `Ctx` holds the cell, its sequence number, the digest of the bundle, the roots
/// before and after, and the digest of the step. `Auth` holds signatures, `Chal` challenges, oldest first.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Tape {
    Vk,
    Pre,
    Post,
    In,
    Out,
    Ctx,
    Auth,
    Chal,
}

/// Arithmetic modulo `2^64`, or modulo `2^256`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Size {
    Word,
    Full,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Op {
    Add,
    Sub,
    Mul,
    And,
    Or,
    Xor,
    Shl,
    Shr,
    Lt,
    Eq,
}

/// A word a program computes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Tm {
    Lit(Word),
    Reg(u32),
    /// A word of a tape, zero past its end.
    Read(Tape, Box<Tm>),
    /// Word `.1` of the message of round `.0`.
    Msg(Box<Tm>, Box<Tm>),
    Hash(Box<Tm>, Box<Tm>),
    /// External verifier `.0` on a statement and a proof.
    External(u32, Box<Tm>, Box<Tm>),
    Op(Op, Size, Box<Tm>, Box<Tm>),
}

/// What a program does.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Stm {
    Skip,
    Set(u32, Tm),
    /// Reject when the word is zero.
    Check(Tm),
    Seq(Box<Stm>, Box<Stm>),
    /// The first when the word is not zero, else the second.
    Cond(Tm, Box<Stm>, Box<Stm>),
    /// Run the body with register `.1` at `0, …, .0 - 1`.
    Loop(u32, u32, Box<Stm>),
}

/// How a step shows a state.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Store {
    /// Its words.
    Opened,
    /// A commitment to them.
    Committed,
}

/// What runs a cell in one generation: a verifier with its key, how it shows its state, how the state's
/// words read as port balances and keys, and the invariant it keeps.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Implementation {
    pub vk: Vec<Word>,
    pub store: Store,
    /// Words of a state.
    pub width: u32,
    pub rounds: u32,
    /// Most bad challenges of a round.
    pub bound: Word,
    pub check: Stm,
    /// One term for each port, over the state.
    pub view: Vec<Tm>,
    /// Not zero on the states the implementation keeps.
    pub invariant: Tm,
}

/// The theory's `Translator`: writes the messages for one implementation from an accepted transcript for
/// another. Message `j` has `sizes[j]` words, and its word `i` is register 0 after `word` ran with `j` and `i`
/// in registers 0 and 1.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Translator {
    pub sizes: Vec<u32>,
    pub word: Stm,
}

/// The theory's `Rewrite`: how the states of one implementation become another's and back, and how the
/// messages do.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rewrite {
    pub map: Vec<Tm>,
    pub back: Vec<Tm>,
    pub wit: Translator,
    pub wit_back: Translator,
}

/// The theory's `Checker`: a verifier for the claim that one committed root stands for another.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Checker {
    pub vk: Vec<Word>,
    pub rounds: u32,
    pub bound: Word,
    pub check: Stm,
}

/// The theory's `Crossing`: the root `post` is to stand for the root `pre`, before a step of a cell.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Crossing {
    pub cell: Word,
    pub seq: Word,
    pub pre: Word,
    pub post: Word,
}

/// What running an implementation takes of a node and of a holder, as a function of its program.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Load {
    /// Most terms that a run of the verifier evaluates.
    pub steps: u64,
    /// Nodes of the verifier, and words of its key.
    pub code: u64,
    /// Terms evaluated to read a state and its invariant.
    pub reading: u64,
    pub width: u32,
    pub rounds: u32,
}

impl Load {
    /// Whether this is no more than `old` in anything, and in steps less by `percent` of a hundred.
    pub fn undercuts(&self, old: &Self, percent: u8) -> bool {
        let hundred = |n: u64, of: u64| u128::from(n) * u128::from(of);
        self.steps < old.steps
            && hundred(self.steps, 100) <= hundred(old.steps, 100 - u64::from(percent.min(100)))
            && self.code <= old.code
            && self.reading <= old.reading
            && self.width <= old.width
            && self.rounds <= old.rounds
    }
}

// ----- oracles -----

/// An oracle could not answer, which decides nothing about the step.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Unanswered;

/// The theory's `Oracle`.
pub trait Oracle {
    fn hash(&self, a: Word, b: Word) -> Word;
    fn external(&self, number: u32, statement: Word, proof: Word) -> Result<Word, Unanswered>;
}

/// An external proof system a node can run.
pub trait ExternalVerifier {
    /// `None` when this node lacks what it needs to answer.
    fn verify(&self, statement: &Word, proof: &Word) -> Option<bool>;
}

/// The oracle a node runs programs under: Keccak, and the external verifiers it has, by number.
#[derive(Default)]
pub struct Keccak<'a>(BTreeMap<u32, &'a dyn ExternalVerifier>);

impl<'a> Keccak<'a> {
    /// Without external verifiers.
    pub fn alone() -> Self {
        Self::default()
    }
    pub fn with(mut self, number: u32, v: &'a dyn ExternalVerifier) -> Self {
        self.0.insert(number, v);
        self
    }
}

impl Oracle for Keccak<'_> {
    fn hash(&self, a: Word, b: Word) -> Word {
        hash_words(a, b)
    }
    fn external(&self, number: u32, statement: Word, proof: Word) -> Result<Word, Unanswered> {
        let yes = self.0.get(&number).and_then(|v| v.verify(&statement, &proof)).ok_or(Unanswered)?;
        Ok(Word::from(u64::from(yes)))
    }
}

pub fn hash_words(a: Word, b: Word) -> Word {
    Word::from_le_bytes(&keccak256(&[b"pqois/v1/kernel/hash", &a.to_le_bytes(), &b.to_le_bytes()]))
}

/// The theory's `absorb`: the hash of a list under a first word.
pub fn absorb(o: &dyn Oracle, r: Word, list: &[Word]) -> Word {
    list.iter().fold(o.hash(r, Word::from(list.len() as u64)), |a, b| o.hash(a, *b))
}

// ----- the machine -----

/// The tapes of a run.
#[derive(Clone, Copy, Debug, Default)]
pub struct Tapes<'a> {
    pub vk: &'a [Word],
    pub pre: &'a [Word],
    pub post: &'a [Word],
    pub inn: &'a [Word],
    pub out: &'a [Word],
    pub ctx: &'a [Word],
    pub auth: &'a [Word],
    pub challenges: &'a [Word],
    /// Oldest first.
    pub messages: &'a [Vec<Word>],
}

struct Machine<'a> {
    tapes: Tapes<'a>,
    oracle: &'a dyn Oracle,
    registers: [Word; REGISTERS as usize],
}

/// Why a run stopped short.
enum Stop {
    Rejected,
    Unanswered,
}

impl From<Unanswered> for Stop {
    fn from(_: Unanswered) -> Self {
        Self::Unanswered
    }
}

fn at(tape: &[Word], i: Word) -> Word {
    i.as_u64().and_then(|i| tape.get(usize::try_from(i).ok()?)).copied().unwrap_or_default()
}

impl Op {
    /// The theory's `Op.on`.
    pub fn on(self, size: Size, a: Word, b: Word) -> Word {
        let (a, b) = match size {
            Size::Word => (Word::from(a.low()), Word::from(b.low())),
            Size::Full => (a, b),
        };
        let flag = |p: bool| Word::from(u64::from(p));
        let r = match self {
            Self::Add => a.add(b),
            Self::Sub => a.sub(b),
            Self::Mul => a.mul(b),
            Self::And => a.and(b),
            Self::Or => a.or(b),
            Self::Xor => a.xor(b),
            Self::Shl => a.shl(b),
            Self::Shr => a.shr(b),
            Self::Lt => flag(a < b),
            Self::Eq => flag(a == b),
        };
        match size {
            Size::Word => Word::from(r.low()),
            Size::Full => r,
        }
    }
}

impl Machine<'_> {
    fn value(&self, t: &Tm) -> Result<Word, Unanswered> {
        Ok(match t {
            Tm::Lit(w) => *w,
            Tm::Reg(r) => self.registers.get(*r as usize).copied().unwrap_or_default(),
            Tm::Read(tape, i) => {
                let tape = match tape {
                    Tape::Vk => self.tapes.vk,
                    Tape::Pre => self.tapes.pre,
                    Tape::Post => self.tapes.post,
                    Tape::In => self.tapes.inn,
                    Tape::Out => self.tapes.out,
                    Tape::Ctx => self.tapes.ctx,
                    Tape::Auth => self.tapes.auth,
                    Tape::Chal => self.tapes.challenges,
                };
                at(tape, self.value(i)?)
            }
            Tm::Msg(j, i) => {
                let (j, i) = (self.value(j)?, self.value(i)?);
                let message = j.as_u64().and_then(|j| self.tapes.messages.get(usize::try_from(j).ok()?));
                message.map_or(Word::ZERO, |m| at(m, i))
            }
            Tm::Hash(a, b) => self.oracle.hash(self.value(a)?, self.value(b)?),
            Tm::External(k, a, b) => self.oracle.external(*k, self.value(a)?, self.value(b)?)?,
            Tm::Op(o, z, a, b) => o.on(*z, self.value(a)?, self.value(b)?),
        })
    }

    fn put(&mut self, r: u32, w: Word) {
        if let Some(at) = self.registers.get_mut(r as usize) {
            *at = w;
        }
    }

    fn run(&mut self, s: &Stm) -> Result<(), Stop> {
        match s {
            Stm::Skip => {}
            Stm::Set(r, t) => {
                let w = self.value(t)?;
                self.put(*r, w);
            }
            Stm::Check(t) => {
                if self.value(t)?.is_zero() {
                    return Err(Stop::Rejected);
                }
            }
            Stm::Seq(a, b) => {
                self.run(a)?;
                self.run(b)?;
            }
            Stm::Cond(c, a, b) => {
                let taken = if self.value(c)?.is_zero() { b } else { a };
                self.run(taken)?;
            }
            Stm::Loop(n, r, body) => {
                for i in 0..*n {
                    self.put(*r, Word::from(u64::from(i)));
                    self.run(body)?;
                }
            }
        }
        Ok(())
    }
}

type Registers = [Word; REGISTERS as usize];

/// Run a program from registers at zero: the registers it ends with, or `None` when it rejects.
pub fn run(program: &Stm, tapes: Tapes, oracle: &dyn Oracle) -> Result<Option<Registers>, Unanswered> {
    run_from([Word::ZERO; REGISTERS as usize], program, tapes, oracle)
}

fn run_from(
    registers: Registers,
    program: &Stm,
    tapes: Tapes,
    oracle: &dyn Oracle,
) -> Result<Option<Registers>, Unanswered> {
    let mut m = Machine { tapes, oracle, registers };
    match m.run(program) {
        Ok(()) => Ok(Some(m.registers)),
        Err(Stop::Rejected) => Ok(None),
        Err(Stop::Unanswered) => Err(Unanswered),
    }
}

/// The value of a term from registers at zero.
pub fn evaluate(term: &Tm, tapes: Tapes, oracle: &dyn Oracle) -> Result<Word, Unanswered> {
    Machine { tapes, oracle, registers: [Word::ZERO; REGISTERS as usize] }.value(term)
}

/// What terms over a state read off it.
pub fn read_state(terms: &[Tm], state: &[Word]) -> Vec<Word> {
    let tapes = Tapes { pre: state, ..Tapes::default() };
    terms.iter().map(|t| evaluate(t, tapes, &Keccak::alone()).unwrap_or_default()).collect()
}

/// Whether an invariant holds of a state.
pub fn state_satisfies(invariant: &Tm, state: &[Word]) -> bool {
    !read_state(std::slice::from_ref(invariant), state)[0].is_zero()
}

// ----- what the chain runs -----

/// Why a program is not one the chain runs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProgramError {
    /// Too many nodes, or a tape longer than a step carries.
    TooLarge,
    /// A run could take more than [`MAX_STEPS`].
    TooLong,
    /// The view does not have one term for each port.
    ViewLength,
    /// A register the machine lacks, or a term over a state that reads something else.
    OutOfScope,
    /// The bad challenges of a round are more than `2^(256 - 128)`.
    WeakRound,
}

/// What a walk over a program finds.
struct Survey {
    nodes: u64,
    registers: bool,
    externals: bool,
}

impl Survey {
    fn new() -> Self {
        Self { nodes: 0, registers: true, externals: false }
    }

    fn register(&mut self, r: u32) {
        self.registers &= r < REGISTERS;
    }

    /// Most terms evaluated by one evaluation of the term.
    fn term(&mut self, t: &Tm) -> u64 {
        self.nodes += 1;
        match t {
            Tm::Lit(_) => 1,
            Tm::Reg(r) => {
                self.register(*r);
                1
            }
            Tm::Read(_, i) => 1 + self.term(i),
            Tm::Msg(a, b) | Tm::Op(_, _, a, b) => 1 + self.term(a) + self.term(b),
            Tm::Hash(a, b) => HASH_STEPS + self.term(a) + self.term(b),
            Tm::External(_, a, b) => {
                self.externals = true;
                EXTERNAL_STEPS + self.term(a) + self.term(b)
            }
        }
    }

    fn statement(&mut self, s: &Stm) -> u64 {
        self.nodes += 1;
        let steps = match s {
            Stm::Skip => 0,
            Stm::Set(r, t) => {
                self.register(*r);
                self.term(t)
            }
            Stm::Check(t) => self.term(t),
            Stm::Seq(a, b) => self.statement(a).saturating_add(self.statement(b)),
            Stm::Cond(c, a, b) => {
                let c = self.term(c);
                c.saturating_add(self.statement(a).max(self.statement(b)))
            }
            Stm::Loop(n, r, body) => {
                self.register(*r);
                self.statement(body).saturating_mul(u64::from(*n))
            }
        };
        steps.saturating_add(1)
    }
}

impl Tm {
    /// Whether the term reads a state and nothing else. Such a term reads the tape `Pre`.
    pub(crate) fn over_state(&self) -> bool {
        match self {
            Self::Lit(_) => true,
            Self::Read(t, i) => *t == Tape::Pre && i.over_state(),
            Self::Hash(a, b) | Self::Op(_, _, a, b) => a.over_state() && b.over_state(),
            Self::Reg(_) | Self::Msg(..) | Self::External(..) => false,
        }
    }
}

/// Whether terms over a state are few and small enough to run.
pub(crate) fn validate_terms(terms: &[Tm]) -> Result<(), ProgramError> {
    let mut s = Survey::new();
    let steps = terms.iter().fold(0u64, |n, t| n.saturating_add(s.term(t)));
    if terms.len() > MAX_TAPE || s.nodes > MAX_PROGRAM {
        Err(ProgramError::TooLarge)
    } else if steps > MAX_STEPS {
        Err(ProgramError::TooLong)
    } else if !terms.iter().all(Tm::over_state) {
        Err(ProgramError::OutOfScope)
    } else {
        Ok(())
    }
}

impl Translator {
    /// Whether anyone can run it: it is small and short, asks no external verifier, and has a message for
    /// each of `rounds` rounds and a last one.
    fn validate(&self, rounds: u32) -> Result<(), ProgramError> {
        let mut s = Survey::new();
        let steps = s.statement(&self.word);
        let words: u64 = self.sizes.iter().map(|n| u64::from(*n)).sum();
        if self.sizes.len() != rounds as usize + 1 || !s.registers || s.externals {
            Err(ProgramError::OutOfScope)
        } else if s.nodes > MAX_PROGRAM || words > MAX_TRANSLATED {
            Err(ProgramError::TooLarge)
        } else if steps.saturating_mul(words) > MAX_STEPS {
            Err(ProgramError::TooLong)
        } else {
            Ok(())
        }
    }

    /// The messages for `new` on the step with this statement. `accepted` has the tapes, the messages and the
    /// challenges of the step that is like it, under the implementation the transcript is for.
    pub fn write(
        &self,
        new: &Implementation,
        statement: &Hash,
        accepted: Tapes,
        oracle: &dyn Oracle,
    ) -> Result<Vec<Vec<Word>>, Unanswered> {
        let read = [accepted.messages, &[accepted.challenges.to_vec()]].concat();
        let mut messages = Vec::new();
        for (j, size) in self.sizes.iter().enumerate() {
            let challenges = new.challenges(statement, &messages);
            let tapes = Tapes { challenges: &challenges, messages: &read, ..accepted };
            let word = |i: u32| {
                let mut start = [Word::ZERO; REGISTERS as usize];
                (start[0], start[1]) = (Word::from(j as u64), Word::from(u64::from(i)));
                Ok(run_from(start, &self.word, tapes, oracle)?.map_or(Word::ZERO, |r| r[0]))
            };
            messages.push((0..*size).map(word).collect::<Result<_, _>>()?);
        }
        Ok(messages)
    }
}

impl Rewrite {
    /// Whether a node can apply it and a holder run it, from `old` to `new`.
    pub fn validate(&self, old: &Implementation, new: &Implementation) -> Result<(), ProgramError> {
        validate_terms(&self.map)?;
        validate_terms(&self.back)?;
        if self.map.len() != new.width as usize || self.back.len() != old.width as usize {
            return Err(ProgramError::OutOfScope);
        }
        self.wit.validate(new.rounds)?;
        self.wit_back.validate(old.rounds)
    }
}

/// A program with its key and its rounds: what verifies a step, or a [`Crossing`].
struct Verifier<'a> {
    vk: &'a [Word],
    rounds: u32,
    bound: Word,
    check: &'a Stm,
}

impl Verifier<'_> {
    fn validate(&self) -> Result<(), ProgramError> {
        let mut s = Survey::new();
        let steps = s.statement(self.check);
        if s.nodes > MAX_PROGRAM || self.vk.len() > MAX_TAPE {
            return Err(ProgramError::TooLarge);
        }
        if steps > MAX_STEPS {
            return Err(ProgramError::TooLong);
        }
        if !s.registers || self.rounds > MAX_ROUNDS {
            return Err(ProgramError::OutOfScope);
        }
        // `bound / 2^256 <= 2^-128`, that is `bound <= 2^128`.
        if self.rounds > 0 && self.bound > Word::power(CHALLENGE_BITS - SOUNDNESS_BITS) {
            return Err(ProgramError::WeakRound);
        }
        Ok(())
    }

    fn challenges(&self, statement: &Hash, messages: &[Vec<Word>]) -> Vec<Word> {
        let mut at = keccak256(&[b"pqois/v1/kernel/transcript", statement]);
        messages
            .iter()
            .take(self.rounds as usize)
            .map(|m| {
                at = keccak256(&[b"pqois/v1/kernel/round", &at, &digest_words(b"message", m)]);
                Word::from_le_bytes(&keccak256(&[b"pqois/v1/kernel/challenge", &at]))
            })
            .collect()
    }

    fn hears(&self, messages: &[Vec<Word>]) -> bool {
        messages.len() == self.rounds as usize + 1 && messages.iter().all(|m| m.len() <= MAX_TAPE)
    }

    fn accepts(&self, statement: &Hash, tapes: Tapes, oracle: &dyn Oracle) -> Result<bool, Unanswered> {
        if !self.hears(tapes.messages) {
            return Ok(false);
        }
        let challenges = self.challenges(statement, tapes.messages);
        Ok(run(self.check, Tapes { vk: self.vk, challenges: &challenges, ..tapes }, oracle)?.is_some())
    }
}

impl Crossing {
    /// The theory's `Crossing.digest`, last of what a checker reads of a crossing.
    pub fn digest(&self, oracle: &dyn Oracle) -> Word {
        absorb(oracle, Word::ZERO, &[self.cell, self.seq, self.pre, self.post])
    }
}

impl Checker {
    fn verifier(&self) -> Verifier<'_> {
        Verifier { vk: &self.vk, rounds: self.rounds, bound: self.bound, check: &self.check }
    }

    /// Whether the chain runs it. The bounds are those of an implementation's verifier.
    pub fn validate(&self) -> Result<(), ProgramError> {
        self.verifier().validate()
    }

    /// Whether these are as many messages as it has rounds and one, none too long.
    pub fn hears(&self, messages: &[Vec<Word>]) -> bool {
        self.verifier().hears(messages)
    }

    /// Run it on a crossing. Challenges are drawn from `statement`, which binds the crossing.
    pub fn accepts(
        &self,
        statement: &Hash,
        x: &Crossing,
        messages: &[Vec<Word>],
        oracle: &dyn Oracle,
    ) -> Result<bool, Unanswered> {
        let ctx = [x.cell, x.seq, x.pre, x.post, x.digest(oracle)];
        let tapes = Tapes { pre: &[x.pre], post: &[x.post], ctx: &ctx, messages, ..Tapes::default() };
        self.verifier().accepts(statement, tapes, oracle)
    }
}

impl Implementation {
    fn verifier(&self) -> Verifier<'_> {
        Verifier { vk: &self.vk, rounds: self.rounds, bound: self.bound, check: &self.check }
    }

    /// Whether these are as many messages as its verifier has rounds and one, none too long.
    pub fn hears(&self, messages: &[Vec<Word>]) -> bool {
        self.verifier().hears(messages)
    }

    pub fn load(&self) -> Load {
        let (mut check, mut read) = (Survey::new(), Survey::new());
        let steps = check.statement(&self.check);
        let reading = self.view.iter().chain([&self.invariant]).fold(0u64, |n, t| n.saturating_add(read.term(t)));
        let code = check.nodes + self.vk.len() as u64;
        Load { steps, code, reading, width: self.width, rounds: self.rounds }
    }

    /// Whether the verifier asks an external one, which a node may lack.
    pub fn asks_externals(&self) -> bool {
        let mut s = Survey::new();
        s.statement(&self.check);
        s.externals
    }

    /// Words a step shows of a state.
    pub fn shown(&self) -> usize {
        match self.store {
            Store::Opened => self.width as usize,
            Store::Committed => 1,
        }
    }

    /// Whether the programs are ones the chain runs. It is a function of the program, so every node says
    /// the same.
    pub fn validate(&self, ports: usize) -> Result<(), ProgramError> {
        if self.width as usize > MAX_TAPE {
            return Err(ProgramError::TooLarge);
        }
        if self.view.len() != ports {
            return Err(ProgramError::ViewLength);
        }
        self.verifier().validate()?;
        validate_terms(&self.view)?;
        validate_terms(std::slice::from_ref(&self.invariant))
    }

    /// The challenges the hash gives for messages under a statement: each binds the statement and every
    /// message up to its round.
    pub fn challenges(&self, statement: &Hash, messages: &[Vec<Word>]) -> Vec<Word> {
        self.verifier().challenges(statement, messages)
    }

    /// Run the verifier on a step: `tapes` without the key and the challenges, a message for each round
    /// and the last one. `statement` is everything public of the step.
    pub fn accepts(&self, statement: &Hash, tapes: Tapes, oracle: &dyn Oracle) -> Result<bool, Unanswered> {
        self.verifier().accepts(statement, tapes, oracle)
    }
}

/// Digest of a list of words.
pub fn digest_words(domain: &[u8], words: &[Word]) -> Hash {
    let bytes: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
    keccak256(&[
        b"pqois/v1/kernel/words",
        &(domain.len() as u32).to_le_bytes(),
        domain,
        &(words.len() as u32).to_le_bytes(),
        &bytes,
    ])
}
