//! Holders, provers and witness authorities for the tests.
#![allow(dead_code)]

use fips204::ml_dsa_65;
use fips204::traits::{KeyGen, Signer};
use pqois_kernel::cell::{
    Authority, Change, FireExit, Identity, Opening, Port, State, SymbolicCell, Turn, UPGRADE_CONTEXT, Upgrade, asset_symbol,
    bundle_digest, state_root,
};
use pqois_kernel::certificate::{Admission, Migration, library};
use pqois_kernel::ledger::{Issue, Ledger};
use pqois_kernel::program::Keccak;
use pqois_kernel::signature::{SIGNATURE_WORDS, SigningKey};
use pqois_kernel::theory::{ExitRule, GENESIS_ROOT, PortKind};
use pqois_kernel::word::Word;
use pqois_witness::authority::{ChainDigest, FinalityCert, Roster, SealAggregator, SealTag, ThresholdRule, WitnessSeat};
use pqois_witness::commit::{
    BlockLengthTree, ConsensusState, KeyTriedDict, SelfContainedReceipt, StatementReceipt,
};
use pqois_witness::puncture::{
    CutVerifyKey, EpochVoteLayout, EpochVoter, MemDurableStore, RecordName, StoreSink, VoteKind, VotePosition,
    Winternitz, derive_cut_verify_key,
};
use pqois_witness::{CellId, Hash, InstanceId};
use std::collections::{BTreeMap, BTreeSet};
use zeroize::Zeroizing;

pub fn w(n: u128) -> Word {
    Word::from(n)
}
pub fn ws(ns: &[u128]) -> Vec<Word> {
    ns.iter().map(|&n| w(n)).collect()
}

/// The number a small word is.
pub fn n(x: Word) -> u128 {
    x.to_le_bytes()[..16].iter().rev().fold(0, |a, &b| (a << 8) | u128::from(b))
}

pub fn admission(name: &str) -> Admission {
    library::admissions().remove(name).unwrap()
}
pub fn migration(name: &str) -> Migration {
    library::migrations().remove(name).unwrap()
}

pub const WALLET: [PortKind; 4] = [PortKind::Asset, PortKind::Asset, PortKind::Asset, PortKind::Guard];
pub const HALL: [PortKind; 4] = [PortKind::Asset, PortKind::Asset, PortKind::Asset, PortKind::Action];

// ----- authorities -----

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Slot(u32);
impl RecordName for Slot {
    fn record_name(&self) -> String {
        format!("seat-{}", self.0)
    }
    fn parse_name(name: &str) -> Option<Self> {
        name.strip_prefix("seat-")?.parse().ok().map(Slot)
    }
}

/// Four seats, three of which sign.
pub struct Witnesses {
    pub instance: InstanceId,
    pub seats: Vec<WitnessSeat>,
    pub roster: Roster,
    store: MemDurableStore<Slot>,
    vote_height: u32,
}

impl Witnesses {
    pub fn new(tag: u8, heights: u32) -> Self {
        let layout = EpochVoteLayout {
            instance_id: [tag; 32],
            epoch: 1,
            first_height: 1,
            num_heights: heights,
            views_per_height: 1,
            w: Winternitz::W32,
        };
        let mut store = MemDurableStore::<Slot>::new();
        let voters: Vec<EpochVoter> = (0..4u32)
            .map(|m| {
                let seed = |k: u8| Zeroizing::new([tag.wrapping_mul(8).wrapping_add(m as u8 * 2 + k); 32]);
                EpochVoter::initialize(m, layout, seed(0), seed(1), &mut StoreSink::new(&mut store, Slot(m))).unwrap()
            })
            .collect();
        let roster = Roster::new(voters.iter().map(|v| v.record().clone()).collect(), 4, 3, 1, 0).unwrap();
        let seats = voters
            .into_iter()
            .map(|v| {
                WitnessSeat::new(
                    v,
                    roster.clone(),
                    ChainDigest::genesis(),
                    BlockLengthTree::empty(),
                    KeyTriedDict::empty(),
                    Zeroizing::new([tag ^ 0x5A; 32]),
                    vec![SealTag { cell: [0; 32], seq: 0 }],
                )
                .unwrap()
            })
            .collect();
        Self { instance: [tag; 32], seats, roster, store, vote_height: 1 }
    }

    pub fn authority(&self) -> Authority {
        Authority {
            checkpoint: ConsensusState::new(self.roster.clone(), ChainDigest::genesis()).unwrap(),
            rule: ThresholdRule::Quorum,
        }
    }

    /// Seal digests in one block, through the seats' own `Seal`.
    pub fn seal(&mut self, digests: &[(CellId, u64, Hash)]) -> SelfContainedReceipt {
        let admissions: Vec<_> = digests.iter().map(|&(cell, seq, d)| (SealTag { cell, seq }, d)).collect();
        let mut agg = SealAggregator::new(self.roster.clone());
        let mut cert = None;
        for m in 0..3 {
            let mut sink = StoreSink::new(&mut self.store, Slot(m as u32));
            let (payload, vote) = self.seats[m].seal_admit(&admissions, &mut sink).unwrap();
            if let Some(c) = agg.ingest(payload, vote, self.roster.q).unwrap().unwrap() {
                cert = Some(c);
            }
        }
        self.vote_height += 1;
        receipt(cert.unwrap(), &self.seats[0].blocks, self.seats[0].blocks.len() - 1)
    }

    /// Certify a chain that extends the seats', as the commit engines produce it.
    pub fn certify(&mut self, blocks: &BlockLengthTree, dict: &KeyTriedDict) -> SelfContainedReceipt {
        let payload = pqois_witness::authority::FinalityPayload {
            instance_id: self.instance,
            epoch: 1,
            vote_height: self.vote_height,
            prev_boundary: ChainDigest::genesis(),
            chain_digest: ChainDigest::of(blocks, dict, None),
        };
        let at = VotePosition { height: self.vote_height, view: 0, kind: VoteKind::Ratify };
        let votes = (0..3)
            .map(|m| {
                let mut sink = StoreSink::new(&mut self.store, Slot(m as u32));
                self.seats[m].voter.vote(at, Some(&payload.signing_digest()), &mut sink).unwrap()
            })
            .collect();
        self.vote_height += 1;
        receipt(FinalityCert { payload, votes }, blocks, blocks.len() - 1)
    }
}

fn receipt(cert: FinalityCert, blocks: &BlockLengthTree, height: u64) -> SelfContainedReceipt {
    SelfContainedReceipt {
        handovers: vec![],
        receipt: StatementReceipt::ByLatestCert {
            cert,
            block: blocks.get(height).unwrap().clone(),
            block_proof: blocks.prove(height).unwrap(),
        },
    }
}

// ----- holders -----

/// An owner, and the key of its cell's port. The tests ask it for signatures no holder would give, so it
/// does not remember what it signed.
pub struct Holder {
    pub seed: [u8; 32],
}

impl Holder {
    pub fn new(tag: u8) -> Self {
        Self { seed: [tag; 32] }
    }
    /// A key for the first eight sequence numbers.
    fn signing_key(&self) -> SigningKey {
        SigningKey::new(&Keccak::alone(), Zeroizing::new(self.seed), 0, 3).unwrap()
    }
    pub fn key(&self) -> Word {
        self.signing_key().key()
    }
    pub fn vk(&self) -> CutVerifyKey {
        derive_cut_verify_key(&self.seed)
    }
    pub fn sign(&self, context: &[u8], digest: &Hash) -> Vec<u8> {
        let (_, sk) = ml_dsa_65::KG::keygen_from_seed(&self.seed);
        sk.try_sign_with_seed(&[0; 32], digest, context).unwrap().to_vec()
    }
    /// Sign step `i` of the bundle, as it stands.
    pub fn sign_turn(&self, l: &Ledger, turns: &mut [Turn], i: usize) {
        let store = l.cell(&turns[i].cell).unwrap().running().program().store;
        let context = turns[i].context(store, bundle_digest(turns));
        turns[i].auth = self.signing_key().sign(&Keccak::alone(), turns[i].seq, context[5]).unwrap();
    }
    pub fn upgrade(&self, cell: &SymbolicCell, to: &str, map: &str, labels: BTreeSet<Hash>) -> Upgrade {
        let mut u = Upgrade {
            cell: cell.identity().cell_id(),
            seq: cell.seq(),
            generation: cell.generation(),
            admission: admission(to),
            change: Change::Mapped { migration: migration(map), opening: None, blinding: Word::ZERO },
            labels,
            signature: vec![],
        };
        self.ask(&mut u);
        u
    }
    pub fn ask(&self, u: &mut Upgrade) {
        u.signature = self.sign(UPGRADE_CONTEXT, &u.digest());
    }
}

/// What an upgrade by a map shows of the state before, and the word it commits the state after under.
pub fn mapped(u: &mut Upgrade) -> (&mut Option<Opening>, &mut Word) {
    match &mut u.change {
        Change::Mapped { opening, blinding, .. } => (opening, blinding),
        Change::Proved { .. } => panic!("nobody maps this"),
    }
}

/// The label of the one assumption that a shipped implementation makes.
pub fn label(name: &str) -> Hash {
    let admitted = admission(name).check(&WALLET, ExitRule::Keyed).unwrap();
    *admitted.trust().first().unwrap()
}

/// Assets of the tests: money and two goods, issued by one mint.
pub fn assets(mint: &Holder) -> [Hash; 3] {
    [0u8, 1, 2].map(|i| asset_symbol(&mint.vk(), &[i; 32]))
}

pub fn wallet(h: &Holder, assets: [Hash; 3], authority: Authority, trust: &[Hash]) -> Identity {
    let mut ports: Vec<Port> = assets.iter().map(|&symbol| Port { kind: PortKind::Asset, symbol }).collect();
    ports.push(Port { kind: PortKind::Guard, symbol: [h.seed[0]; 32] });
    Identity {
        genesis_env_root: GENESIS_ROOT,
        ports,
        fire_exit: FireExit { rule: ExitRule::Keyed, home: None },
        trust_basis: trust.iter().copied().collect(),
        authority,
        arbiters: BTreeSet::new(),
        owner: h.vk(),
        offers: None,
        nonce: [0; 32],
    }
}

pub fn hall(h: &Holder, assets: [Hash; 3], authority: Authority, home: CellId) -> Identity {
    let mut id = wallet(h, assets, authority, &[]);
    id.ports[3].kind = PortKind::Action;
    id.fire_exit = FireExit { rule: ExitRule::Free, home: Some(home) };
    id
}

pub fn open_state(words: Vec<Word>) -> Opening {
    Opening { blinding: Word::ZERO, words }
}

pub fn open_mint(l: &mut Ledger, mint: &Holder, id: Identity, held: [u128; 3]) -> CellId {
    let mut state = ws(&held);
    state.push(mint.key());
    let issues = [0, 1, 2].map(|i| Issue { port: i, nonce: [i as u8; 32] });
    l.open(id, &admission("clear"), open_state(state), &issues).unwrap()
}

// ----- provers -----

/// The words of a library state: four, or six with the money in two places and their total.
fn write_state(width: usize, held: [u128; 3], key: Word) -> Vec<Word> {
    let [money, a, b] = held;
    let mut state = match width {
        4 => ws(&[money, a, b]),
        6 => ws(&[money / 3, money - money / 3, money, a, b]),
        _ => unreachable!("a library state"),
    };
    state.push(key);
    state
}

pub fn after(held: &[Word], inn: [u128; 3], out: [u128; 3]) -> [u128; 3] {
    // A step may be wrong on purpose, so it wraps.
    [0, 1, 2].map(|i| (n(held[i]) + inn[i]).wrapping_sub(out[i]))
}

pub fn turn(cell: &SymbolicCell, post: Vec<Word>, inn: [u128; 3], out: [u128; 3], last: Vec<Word>) -> Turn {
    let flows = |f: [u128; 3]| [ws(&f), vec![Word::ZERO]].concat();
    let mut proof = vec![vec![]; cell.running().program().rounds as usize];
    proof.push(last);
    Turn {
        cell: cell.identity().cell_id(),
        seq: cell.seq(),
        generation: cell.generation(),
        pre_root: cell.state().root(),
        settling: None,
        post,
        inn: flows(inn),
        out: flows(out),
        auth: vec![Word::ZERO; SIGNATURE_WORDS],
        proof,
    }
}

/// The step of a library cell with an open state, unsigned, under the key it has. `last` is the prover's
/// last message.
pub fn step(cell: &SymbolicCell, inn: [u128; 3], out: [u128; 3], last: Vec<Word>) -> Turn {
    let reading = cell.reading().unwrap();
    let post = write_state(cell.running().program().width as usize, after(&reading, inn, out), reading[3]);
    turn(cell, post, inn, out, last)
}

/// The step of a cell with a committed state, shown in the prover's message, and the state after.
pub fn sealed_step(
    cell: &SymbolicCell,
    now: &Opening,
    inn: [u128; 3],
    out: [u128; 3],
    blinding: Word,
) -> (Turn, Opening) {
    let next = Opening { blinding, words: write_state(4, after(&now.words, inn, out), now.words[3]) };
    let mut message = vec![Word::ZERO];
    for o in [now, &next] {
        message.push(o.blinding);
        message.extend(&o.words);
    }
    (turn(cell, vec![state_root(next.blinding, &next.words)], inn, out, message), next)
}

pub fn words_of(cell: &SymbolicCell) -> &[Word] {
    match cell.state() {
        State::Open(words) => words,
        State::Committed { .. } => panic!("the state is committed"),
    }
}

/// Descriptor signatures by the cells' owners.
pub fn sign_descriptor(d: &mut pqois_witness::commit::Descriptor, owners: &[&Holder]) -> Hash {
    let tx = d.tx_id();
    d.owner_signatures = owners.iter().map(|h| h.sign(pqois_witness::commit::OWNER_DESCRIPTOR_CTX, &tx)).collect();
    tx
}

pub type Receipts = BTreeMap<InstanceId, SelfContainedReceipt>;
