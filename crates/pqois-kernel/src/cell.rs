//! A cell: an identity that never changes, and what runs it for now.

use crate::certificate::{Admission, Admitted, CertificateError, Migration, Optimization, Passage, Settlement};
use crate::kernels::KernelError;
use crate::program::{Crossing, Keccak, Oracle, Store, Tm, absorb, digest_words, read_state};
use crate::signature::{SIGNATURE_WORDS, key_of};
use crate::theory::{ExitRule, PortKind};
use crate::word::Word;
use pqois_witness::authority::ThresholdRule;
use pqois_witness::commit::ConsensusState;
use pqois_witness::puncture::CutVerifyKey;
use pqois_witness::{CellId, Hash, WitnessError, keccak256};
use std::collections::BTreeSet;

/// A port: its kind, and the symbol it goes by in every cell. Two asset ports hold the same thing
/// exactly when their symbols are the same.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Port {
    pub kind: PortKind,
    pub symbol: Hash,
}

/// How everything leaves the cell, and, for a cell anyone may empty, where to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FireExit {
    pub rule: ExitRule,
    pub home: Option<CellId>,
}

/// A witness authority as a cell names it: a checkpoint and the rule its certificates are counted by.
/// Receipts walk any later hand-overs from here.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Authority {
    pub checkpoint: ConsensusState,
    pub rule: ThresholdRule,
}

impl Authority {
    pub fn digest(&self) -> Hash {
        let rule = match self.rule {
            ThresholdRule::Quorum => [0u8; 9],
            ThresholdRule::Supermajority { num, den } => {
                let mut b = [1u8; 9];
                b[1..5].copy_from_slice(&num.to_le_bytes());
                b[5..].copy_from_slice(&den.to_le_bytes());
                b
            }
        };
        keccak256(&[
            b"pqois/v1/kernel/authority",
            &self.checkpoint.instance_id(),
            &self.checkpoint.epoch.to_le_bytes(),
            &self.checkpoint.roster.digest(),
            &self.checkpoint.boundary_digest.hash(),
            &rule,
        ])
    }
}

/// **What a cell is.** The floor and the exit are statements over the genesis signature. No verifier,
/// key, state format or proof system appears here.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Identity {
    /// The signature its statements are read over.
    pub genesis_env_root: Hash,
    /// Its symbolic ports. Their kinds fix its floor.
    pub ports: Vec<Port>,
    pub fire_exit: FireExit,
    /// Labels of the assumptions beyond the signature it lets stand under what it holds: its own
    /// implementations' and those of the cells it takes value from.
    pub trust_basis: BTreeSet<Hash>,
    /// Who seals its steps.
    pub authority: Authority,
    /// Digests of the authorities it accepts as arbiters of a step with cells sealed elsewhere.
    pub arbiters: BTreeSet<Hash>,
    /// Who may ask for a change of implementation, and signs its part of a cross-authority step.
    pub owner: CutVerifyKey,
    /// Whether anyone may replace what runs the cell by something cheaper, and how much cheaper it has to be.
    pub offers: Option<Offers>,
    pub nonce: Hash,
}

/// What a cell asks of an [`Offer`]. Each takes at least this share off the verifier's steps, so nobody can hold
/// the cell up with a long row of offers that save a step apiece.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Offers {
    /// Steps that an offer saves of a hundred, from 1 to 99.
    pub least_gain: u8,
}

impl Identity {
    pub fn cell_id(&self) -> CellId {
        let mut b = Vec::new();
        b.extend_from_slice(&self.genesis_env_root);
        b.extend_from_slice(&(self.ports.len() as u32).to_le_bytes());
        for p in &self.ports {
            b.push(p.kind as u8);
            b.extend_from_slice(&p.symbol);
        }
        b.push(self.fire_exit.rule as u8);
        b.push(u8::from(self.fire_exit.home.is_some()));
        b.extend_from_slice(&self.fire_exit.home.unwrap_or_default());
        for set in [&self.trust_basis, &self.arbiters] {
            b.extend_from_slice(&(set.len() as u32).to_le_bytes());
            set.iter().for_each(|h| b.extend_from_slice(h));
        }
        b.extend_from_slice(&self.authority.digest());
        b.extend_from_slice(self.owner.as_bytes());
        b.push(self.offers.map_or(0, |o| o.least_gain));
        b.extend_from_slice(&self.nonce);
        keccak256(&[b"pqois/v1/kernel/cell", &b])
    }

    pub fn kinds(&self) -> Vec<PortKind> {
        self.ports.iter().map(|p| p.kind).collect()
    }
}

/// The symbol of an asset all of which `owner` issues, under `nonce`, in the cell that first holds it.
pub fn asset_symbol(owner: &CutVerifyKey, nonce: &Hash) -> Hash {
    keccak256(&[b"pqois/v1/kernel/asset", owner.as_bytes(), nonce])
}

/// The digests of what runs a cell in one generation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ImplementationDigests {
    pub verifier_code_digest: Hash,
    pub vk_data_digest: Hash,
    pub state_root: Hash,
    pub interpretation_digest: Hash,
}

/// The root of a state under a blinding word: the theory's `absorb`. The root of an open state is the one
/// under the word zero. Under a secret word it hides the state.
pub fn state_root(blinding: Word, state: &[Word]) -> Word {
    absorb(&Keccak::alone(), blinding, state)
}

/// The words of a state and the word they are committed under.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Opening {
    pub blinding: Word,
    pub words: Vec<Word>,
}

/// What the ledger has of a cell's state.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum State {
    /// Its words.
    Open(Vec<Word>),
    /// A root, and what the cell holds at each asset port by the flows, which are public: whatever a
    /// verifier accepts, no more leaves than came in. Beside them the offers that were taken and that the state
    /// has not crossed to.
    Committed { root: Word, held: Vec<Word>, pending: Option<Box<Pending>> },
}

/// Offers taken for a committed state that they would rewrite. Nobody who made one can open the state, so the cell
/// goes on under what runs it, with the words it has. A step that brings a [`Settling`] takes the state over all
/// the maps at once and starts under `next`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pending {
    /// What the last offer brought.
    pub next: Admitted,
    /// The offers' maps, the oldest first. The first is of the states of what runs the cell, and what the last
    /// makes is a state of `next`.
    pub maps: Vec<Vec<Tm>>,
}

impl State {
    /// What a step shows of it.
    pub fn shown(&self) -> Vec<Word> {
        match self {
            Self::Open(words) => words.clone(),
            Self::Committed { root, .. } => vec![*root],
        }
    }
    pub fn root(&self) -> Word {
        match self {
            Self::Open(words) => state_root(Word::ZERO, words),
            Self::Committed { root, .. } => *root,
        }
    }
}

/// A cell of the ledger.
#[derive(Clone, Debug)]
pub struct SymbolicCell {
    pub(crate) identity: Identity,
    pub(crate) running: Admitted,
    pub(crate) generation: u64,
    pub(crate) state: State,
    pub(crate) seq: u64,
    pub(crate) spent: BTreeSet<Hash>,
}

impl SymbolicCell {
    pub fn identity(&self) -> &Identity {
        &self.identity
    }
    pub fn running(&self) -> &Admitted {
        &self.running
    }
    pub fn generation(&self) -> u64 {
        self.generation
    }
    pub fn state(&self) -> &State {
        &self.state
    }
    /// Sequence number of its next step.
    pub fn seq(&self) -> u64 {
        self.seq
    }
    /// Every assumption the cell's history rests on. It never shrinks: a later implementation that
    /// assumes less does not mend a state an earlier one may have let through.
    pub fn spent(&self) -> &BTreeSet<Hash> {
        &self.spent
    }
    /// The offers that were taken and that the state has not crossed to.
    pub fn pending(&self) -> Option<&Pending> {
        match &self.state {
            State::Committed { pending, .. } => pending.as_deref(),
            State::Open(_) => None,
        }
    }
    /// What the state reads as at each port, a balance or a key, if the state is open.
    pub fn reading(&self) -> Option<Vec<Word>> {
        match &self.state {
            State::Open(words) => Some(read_state(&self.running.program().view, words)),
            State::Committed { .. } => None,
        }
    }
    /// What the cell holds at each asset port, and zero at the others.
    pub fn held(&self) -> Vec<Word> {
        match &self.state {
            State::Open(words) => balances(self.running.ports(), read_state(&self.running.program().view, words)),
            State::Committed { held, .. } => held.clone(),
        }
    }
    pub fn digests(&self) -> ImplementationDigests {
        ImplementationDigests {
            verifier_code_digest: self.running.verifier_code_digest(),
            vk_data_digest: self.running.vk_data_digest(),
            state_root: self.state.root().to_le_bytes(),
            interpretation_digest: self.running.interpretation_digest(),
        }
    }
}

/// A reading with zero at the ports that hold no asset.
pub(crate) fn balances(ports: &[PortKind], reading: Vec<Word>) -> Vec<Word> {
    let kept = |(k, w): (&PortKind, Word)| if *k == PortKind::Asset { w } else { Word::ZERO };
    ports.iter().zip(reading).map(kept).collect()
}

/// A proposed step of one cell, as its writer states it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Turn {
    pub cell: CellId,
    pub seq: u64,
    pub generation: u64,
    /// The root it starts from: the cell's, or the one that the cell's crosses to.
    pub pre_root: Word,
    /// How the state crosses to what is pending before the step. Without it the step is one of what runs the cell,
    /// and what is pending stays so.
    pub settling: Option<Settling>,
    /// What the step shows of the state after: its words, or its root alone.
    pub post: Vec<Word>,
    /// What comes in and goes out, by port. Zero at a port that is no asset.
    pub inn: Vec<Word>,
    pub out: Vec<Word>,
    /// A signature for each port with a key, in order. Zeros where none is needed.
    pub auth: Vec<Word>,
    /// The prover's messages.
    pub proof: Vec<Vec<Word>>,
}

/// That a step's root is what the pending maps make of the state under the cell's.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Settling {
    /// A checker for exactly the pending maps. It may assume only what the cell's history rests on already:
    /// nobody is asked here.
    pub settlement: Settlement,
    /// The messages for the checker.
    pub proof: Vec<Vec<Word>>,
}

/// The statement that challenges for a checker are drawn from.
pub(crate) fn crossing_statement(x: &Crossing, certificate: &Hash) -> Hash {
    keccak256(&[
        b"pqois/v1/kernel/crossing",
        &[x.cell, x.seq, x.pre, x.post].map(|w| w.to_le_bytes()).concat(),
        certificate,
    ])
}

/// The digest of a prover's messages.
fn digest_messages(messages: &[Vec<Word>]) -> Hash {
    let mut all = (messages.len() as u32).to_le_bytes().to_vec();
    messages.iter().for_each(|m| all.extend_from_slice(&digest_words(b"message", m)));
    keccak256(&[b"pqois/v1/kernel/messages", &all])
}

/// The digest of what a bundle's steps do, before anyone signed or proved anything. Every signature in
/// the bundle binds it, so nobody's step can be taken out and put beside another's.
pub fn bundle_digest(turns: &[Turn]) -> Word {
    let all: Vec<u8> = turns.iter().flat_map(Turn::claim).collect();
    Word::from_le_bytes(&keccak256(&[b"pqois/v1/kernel/bundle", &all]))
}

impl Turn {
    /// What the step does: everything but its signatures and its proofs.
    fn claim(&self) -> Hash {
        keccak256(&[
            b"pqois/v1/kernel/claim",
            &self.cell,
            &self.seq.to_le_bytes(),
            &self.generation.to_le_bytes(),
            &self.pre_root.to_le_bytes(),
            &self.settling.as_ref().map_or([0; 32], |s| s.settlement.digest()),
            &digest_words(b"post", &self.post),
            &digest_words(b"in", &self.inn),
            &digest_words(b"out", &self.out),
        ])
    }

    /// The theory's `ctx`: the cell, its number, the bundle, the roots, and last the theory's `digest` of
    /// the step, which signatures sign.
    pub fn context(&self, store: Store, bundle: Word) -> [Word; 6] {
        let post = match store {
            Store::Opened => state_root(Word::ZERO, &self.post),
            Store::Committed => self.post.first().copied().unwrap_or_default(),
        };
        let head = [Word::from_le_bytes(&self.cell), Word::from(self.seq), bundle, self.pre_root, post];
        let digest = absorb(&Keccak::alone(), Word::ZERO, &[&head[..], &self.inn, &self.out].concat());
        [head[0], head[1], head[2], head[3], head[4], digest]
    }

    /// What the proof is about. Challenges are drawn from it.
    pub fn statement(&self, bundle: Word) -> Hash {
        let auth = digest_words(b"auth", &self.auth);
        keccak256(&[b"pqois/v1/kernel/step", &self.claim(), &bundle.to_le_bytes(), &auth])
    }

    /// Everything the writer said.
    pub fn digest(&self, bundle: Word) -> Hash {
        let settling = self.settling.as_ref().map_or([0; 32], |s| digest_messages(&s.proof));
        keccak256(&[b"pqois/v1/kernel/turn", &self.statement(bundle), &digest_messages(&self.proof), &settling])
    }
}

/// Signatures that a step of a cell with these ports has room for.
pub fn signature_slots(ports: &[PortKind]) -> usize {
    ports.iter().filter(|k| **k != PortKind::Asset).count()
}

/// The floor of the theory, evaluated on one step between open states: the first port it fails at.
/// `context` is the step's.
pub fn broken_port(ports: &[PortKind], turn: &Turn, context: &[Word; 6], before: &[Word], after: &[Word]) -> Option<usize> {
    let none_out = ports.iter().zip(&turn.out).all(|(k, o)| *k != PortKind::Asset || o.is_zero());
    (0..ports.len()).find(|&i| {
        let quiet = after[i] == before[i];
        let signed = || {
            let slot = signature_slots(&ports[..i]) * SIGNATURE_WORDS;
            let signature = turn.auth.get(slot..slot + SIGNATURE_WORDS).unwrap_or_default();
            key_of(&Keccak::alone() as &dyn Oracle, context[1], context[5], signature) == before[i]
        };
        !match ports[i] {
            PortKind::Asset => before[i].overflowing_add(turn.inn[i]) == after[i].overflowing_add(turn.out[i]),
            PortKind::Action => quiet || signed(),
            PortKind::Guard => (none_out && quiet) || signed(),
        }
    })
}

pub const UPGRADE_CONTEXT: &[u8] = b"pqois/v1/kernel/upgrade";

/// How the state goes over to a new implementation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Change {
    /// The ledger applies a map, for all to see.
    Mapped {
        migration: Migration,
        /// The state before, when it is committed and the change rewrites it.
        opening: Option<Opening>,
        /// The word to commit the state after under, when it is to be committed. It is public here, and hides
        /// nothing before the cell's next step.
        blinding: Word,
    },
    /// From a commitment to another, by whoever can open the first. The ledger sees two roots and a proof. What
    /// the proof lets out about the states is a matter of the proof system behind the checker.
    Proved {
        passage: Passage,
        /// The root after.
        root: Word,
        /// The messages for the checker.
        proof: Vec<Vec<Word>>,
    },
}

impl Change {
    fn digest(&self) -> Hash {
        match self {
            Self::Mapped { migration, opening, blinding } => {
                let opening = opening.as_ref().map_or([0; 32], |o| {
                    keccak256(&[b"pqois/v1/kernel/opening", &o.blinding.to_le_bytes(), &digest_words(b"state", &o.words)])
                });
                keccak256(&[b"pqois/v1/kernel/mapped", &migration.digest(), &opening, &blinding.to_le_bytes()])
            }
            Self::Proved { passage, root, proof } => {
                keccak256(&[b"pqois/v1/kernel/proved", &passage.digest(), &root.to_le_bytes(), &digest_messages(proof)])
            }
        }
    }
}

/// A proposed change of implementation and representation. It starts from what runs the cell, and drops the offers
/// that are pending.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Upgrade {
    pub cell: CellId,
    pub seq: u64,
    pub generation: u64,
    pub admission: Admission,
    pub change: Change,
    /// The assumptions this step adds to what the cell's history rests on: its Löb cost. Exactly
    /// those, neither fewer nor more.
    pub labels: BTreeSet<Hash>,
    /// The owner's signature on [`Upgrade::digest`]: that the change is asked for. Whether it is
    /// allowed is the certificates' matter.
    pub signature: Vec<u8>,
}

impl Upgrade {
    pub fn digest(&self) -> Hash {
        let labels: Vec<u8> = self.labels.iter().flatten().copied().collect();
        keccak256(&[
            UPGRADE_CONTEXT,
            &self.cell,
            &self.seq.to_le_bytes(),
            &self.generation.to_le_bytes(),
            &self.admission.digest(),
            &self.change.digest(),
            &labels,
        ])
    }

    /// What the authority seals at the cell's next sequence number.
    pub fn sealed_digest(&self) -> Hash {
        keccak256(&[b"pqois/v1/kernel/sealed-upgrade", &self.digest(), &self.signature])
    }
}

/// A cheaper implementation for a cell that takes them ([`Identity::offers`]). **Nobody signs it**, so it has to
/// prove what a signature would answer for: that states and transcripts go over and back by programs that
/// everyone can read. Where the state is committed and the offer rewrites it, the offer is [`Pending`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Offer {
    pub cell: CellId,
    pub seq: u64,
    pub generation: u64,
    pub admission: Admission,
    pub optimization: Optimization,
}

impl Offer {
    /// What the authority seals at the cell's next sequence number.
    pub fn sealed_digest(&self) -> Hash {
        keccak256(&[
            b"pqois/v1/kernel/sealed-offer",
            &self.cell,
            &self.seq.to_le_bytes(),
            &self.generation.to_le_bytes(),
            &self.admission.digest(),
            &self.optimization.digest(),
        ])
    }
}

/// Why the ledger refuses.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// The cell's statements are over another signature than this kernel's.
    ForeignSignature,
    /// Ports, exit and home do not fit together.
    BadIdentity,
    CellExists,
    UnknownCell(CellId),
    Certificate(CertificateError),
    /// A state of the wrong width or without the invariant.
    BadState,
    /// A committed state that the change rewrites and does not open, or opens to another root.
    NotOpened,
    /// An asset held at genesis that this cell does not issue, or that is issued already.
    Unissued(Hash),
    /// An assumption the cell does not permit.
    TrustNotPermitted { cell: CellId, label: Hash },
    /// An assumption the step adds and does not say so.
    Unlabelled(Hash),
    /// A label for an assumption the step does not add.
    LabelNotNeeded(Hash),
    /// The owner did not ask for this, and the cell takes no offers.
    NotAsked,
    /// An offer that saves less than the cell asks for, or costs more in something.
    NotCheaper,
    /// An offer of a verifier that asks an external one, which a node may lack.
    AsksExternals,
    /// The step is not the cell's next one.
    WrongSequence(CellId),
    /// The step starts from another generation or state than the cell is in.
    StaleState(CellId),
    BadShape(CellId),
    /// The step settles what is pending, and nothing is.
    NothingPending(CellId),
    /// The checker does not accept that the one root stands for the other.
    NotCrossed(CellId),
    /// No cell, or one cell twice.
    BadBundle,
    /// The cell's verifier says no.
    Rejected(CellId),
    /// An external verifier this node lacks, or that lacks evidence. Decides nothing about the step.
    EvidenceMissing(CellId),
    /// The verifier says yes and the floor does not hold: one of the labelled assumptions is false.
    FloorBroken { cell: CellId, port: usize, resting_on: BTreeSet<Hash> },
    /// One symbol is an asset in one cell and an action in another.
    PortMismatch(Hash),
    /// More or less of an asset goes in than out.
    Unbalanced(Hash),
    /// A cell that anyone may empty, emptied elsewhere than home.
    NotHome(CellId),
    /// The kernel does not accept the transport proof.
    Transport(KernelError),
    /// The cells are sealed by different authorities, which one receipt cannot speak for.
    SeparateAuthorities,
    /// The atomic-commit descriptor is not about these steps, or names other authorities.
    DescriptorMismatch,
    /// An arbiter the cell does not accept.
    ArbiterNotAccepted(CellId),
    Witness(WitnessError),
    /// The step is not refused, so its sequence number is not void.
    NotVoid,
}

impl From<WitnessError> for Refusal {
    fn from(e: WitnessError) -> Self {
        Self::Witness(e)
    }
}
impl From<CertificateError> for Refusal {
    fn from(e: CertificateError) -> Self {
        Self::Certificate(e)
    }
}

impl Refusal {
    /// Whether every node that sees the sealed step refuses it, now and later. What depends on a
    /// receipt, on another cell catching up, or on evidence a node may still get, is not final.
    pub fn is_final(&self) -> bool {
        match self {
            Self::Certificate(_)
            | Self::BadState
            | Self::NotOpened
            | Self::TrustNotPermitted { .. }
            | Self::Unlabelled(_)
            | Self::LabelNotNeeded(_)
            | Self::NotAsked
            | Self::NotCheaper
            | Self::AsksExternals
            | Self::StaleState(_)
            | Self::BadShape(_)
            | Self::NothingPending(_)
            | Self::NotCrossed(_)
            | Self::Rejected(_)
            | Self::FloorBroken { .. }
            | Self::PortMismatch(_)
            | Self::Unbalanced(_)
            | Self::NotHome(_)
            | Self::Transport(_) => true,
            Self::ForeignSignature
            | Self::BadIdentity
            | Self::CellExists
            | Self::UnknownCell(_)
            | Self::Unissued(_)
            | Self::WrongSequence(_)
            | Self::BadBundle
            | Self::EvidenceMissing(_)
            | Self::SeparateAuthorities
            | Self::DescriptorMismatch
            | Self::ArbiterNotAccepted(_)
            | Self::Witness(_)
            | Self::NotVoid => false,
        }
    }
}

