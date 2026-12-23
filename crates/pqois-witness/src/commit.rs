//! Key-addressed authenticated bit-path tries (`KeyTriedDict` / `BlockLengthTree` from
//! `Dictionaries.thy`), sequential multi-epoch handover verification `(V1)`–`(V2)`,
//! arbiter-chain & interior `(m, l, s)` atomic commit, and **Rule W** convicted-arbiter wildcards.

use crate::audit::{ArbiterConviction, verify_arbiter_conviction};
use crate::authority::{
    ChainDigest, FinalityCert, NextRosterSpec, Roster, ThresholdRule,
};
use crate::puncture::CutVerifyKey;
use crate::{CellId, Hash, InstanceId, WitnessError, keccak256};
use std::collections::{BTreeMap, BTreeSet};

// ---------------------------------------------------------------------------
// Key-Addressed Authenticated Bit-Path Trie (`KeyTriedDict`, `Dictionaries.thy`)
// ---------------------------------------------------------------------------

pub const TRIE_BITS: usize = 256;

fn dict_leaf_hash(val: Option<&[u8]>) -> Hash {
    match val {
        None => keccak256(&[b"pqois/v1/key-trie/empty-leaf"]),
        Some(bytes) => keccak256(&[
            b"pqois/v1/key-trie/value-leaf",
            &(bytes.len() as u64).to_le_bytes(),
            bytes,
        ]),
    }
}

fn dict_node_hash(left: &Hash, right: &Hash) -> Hash {
    keccak256(&[b"pqois/v1/key-trie/node", left, right])
}

fn key_bit(key: &Hash, depth: usize) -> bool {
    ((key[depth / 8] >> (7 - (depth % 8))) & 1) == 1
}

/// Precompute empty subtree hashes `empty[d]` for `d in 0..=TRIE_BITS`, where
/// `empty[TRIE_BITS] = dict_leaf_hash(None)` and `empty[d] = node(empty[d+1], empty[d+1])`.
fn default_empty_hashes() -> [Hash; TRIE_BITS + 1] {
    let mut out = [[0u8; 32]; TRIE_BITS + 1];
    out[TRIE_BITS] = dict_leaf_hash(None);
    for d in (0..TRIE_BITS).rev() {
        out[d] = dict_node_hash(&out[d + 1], &out[d + 1]);
    }
    out
}

/// Sparse 256-bit key-addressed authenticated bit-path trie (`Dictionaries.thy`:
/// `one_leaf`, `dictionary_is_a_function`, `written_entry_stays`).
///
/// Because every 32-byte key's 256-bit path uniquely fixes its leaf position, even an
/// arbitrarily malicious state root inherited across a handover from a corrupt prior
/// validator set defines at most ONE value per key (`one_leaf`) — defeating the
/// overlapping-interval sorted-list attack (`sorted_list_fails`, Run K2).
#[derive(Clone, Debug)]
pub struct KeyTriedDict {
    entries: BTreeMap<Hash, Vec<u8>>,
    empty_hashes: [Hash; TRIE_BITS + 1],
}

impl KeyTriedDict {
    pub fn empty() -> Self {
        Self {
            entries: BTreeMap::new(),
            empty_hashes: default_empty_hashes(),
        }
    }

    pub fn get(&self, key: &Hash) -> Option<&[u8]> {
        self.entries.get(key).map(Vec::as_slice)
    }

    pub fn insert(&mut self, key: Hash, value: Vec<u8>) {
        self.entries.insert(key, value);
    }

    pub fn remove(&mut self, key: &Hash) {
        self.entries.remove(key);
    }

    fn subtree_hash(&self, depth: usize, items: &[(&Hash, &[u8])]) -> Hash {
        if items.is_empty() {
            return self.empty_hashes[depth];
        }
        if depth == TRIE_BITS {
            debug_assert_eq!(items.len(), 1);
            return dict_leaf_hash(Some(items[0].1));
        }
        let mut left = Vec::new();
        let mut right = Vec::new();
        for &(k, v) in items {
            if key_bit(k, depth) {
                right.push((k, v));
            } else {
                left.push((k, v));
            }
        }
        let lh = self.subtree_hash(depth + 1, &left);
        let rh = self.subtree_hash(depth + 1, &right);
        dict_node_hash(&lh, &rh)
    }

    pub fn root(&self) -> Hash {
        let all: Vec<(&Hash, &[u8])> = self
            .entries
            .iter()
            .map(|(k, v)| (k, v.as_slice()))
            .collect();
        self.subtree_hash(0, &all)
    }

    /// Produce the 256 sibling hashes along `key`'s fixed bit-path (from depth `0` to `255`).
    pub fn prove(&self, key: &Hash) -> Vec<Hash> {
        let mut cur: Vec<(&Hash, &[u8])> = self
            .entries
            .iter()
            .map(|(k, v)| (k, v.as_slice()))
            .collect();
        let mut siblings = Vec::with_capacity(TRIE_BITS);
        for d in 0..TRIE_BITS {
            let mut left = Vec::new();
            let mut right = Vec::new();
            for &(k, v) in &cur {
                if key_bit(k, d) {
                    right.push((k, v));
                } else {
                    left.push((k, v));
                }
            }
            if key_bit(key, d) {
                siblings.push(self.subtree_hash(d + 1, &left));
                cur = right;
            } else {
                siblings.push(self.subtree_hash(d + 1, &right));
                cur = left;
            }
        }
        siblings
    }

    /// Fold `siblings` (ordered depth `0..256`) from `leaf_val` at `key`'s bit-path up to the root.
    pub fn compute_root_from_path(
        key: &Hash,
        siblings: &[Hash],
        leaf_val: Option<&[u8]>,
    ) -> Option<Hash> {
        if siblings.len() != TRIE_BITS {
            return None;
        }
        let mut acc = dict_leaf_hash(leaf_val);
        for d in (0..TRIE_BITS).rev() {
            let sib = &siblings[d];
            acc = if key_bit(key, d) {
                dict_node_hash(sib, &acc)
            } else {
                dict_node_hash(&acc, sib)
            };
        }
        Some(acc)
    }

    /// Verify that `siblings` opens `root` at `key`'s bit-path to `expected` (`Some(v)` or `None`).
    pub fn verify_opening(
        root: &Hash,
        key: &Hash,
        siblings: &[Hash],
        expected: Option<&[u8]>,
    ) -> bool {
        Self::compute_root_from_path(key, siblings, expected).as_ref() == Some(root)
    }

    /// Compute the updated root after writing `new_val` at `key`, verifying `old_root` opened first
    /// (`put` / `dictionary_is_a_function` in `Dictionaries.thy`).
    pub fn verified_put(
        old_root: &Hash,
        key: &Hash,
        siblings: &[Hash],
        old_val: Option<&[u8]>,
        new_val: Option<&[u8]>,
    ) -> Result<Hash, WitnessError> {
        if !Self::verify_opening(old_root, key, siblings, old_val) {
            return Err(WitnessError::DictionaryProofInvalid);
        }
        Self::compute_root_from_path(key, siblings, new_val)
            .ok_or(WitnessError::DictionaryProofInvalid)
    }
}

// ---------------------------------------------------------------------------
// Position-Addressed Block Tree with Explicit Length Check (`BlockLengthTree`)
// ---------------------------------------------------------------------------

pub const BLOCK_TREE_BITS: usize = 64;

fn block_leaf_hash(val: Option<&Hash>) -> Hash {
    match val {
        None => keccak256(&[b"pqois/v1/block-trie/empty"]),
        Some(h) => keccak256(&[b"pqois/v1/block-trie/block", h]),
    }
}

fn block_node_hash(left: &Hash, right: &Hash) -> Hash {
    keccak256(&[b"pqois/v1/block-trie/node", left, right])
}

fn pos_bit(index: u64, depth: usize) -> bool {
    // Low bit at root (`odd k # position n (k div 2)` in `Dictionaries.thy`).
    ((index >> depth) & 1) == 1
}

fn default_empty_block_hashes() -> [Hash; BLOCK_TREE_BITS + 1] {
    let mut out = [[0u8; 32]; BLOCK_TREE_BITS + 1];
    out[BLOCK_TREE_BITS] = block_leaf_hash(None);
    for d in (0..BLOCK_TREE_BITS).rev() {
        out[d] = block_node_hash(&out[d + 1], &out[d + 1]);
    }
    out
}

/// Outcome of an atomic transaction.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum Outcome {
    Commit = 1,
    Fail = 2,
}

impl Outcome {
    pub fn from_u8(b: u8) -> Option<Self> {
        match b {
            1 => Some(Self::Commit),
            2 => Some(Self::Fail),
            _ => None,
        }
    }
}

/// Certified statements emitted inside authority blocks.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Statement {
    Sealed {
        cell: CellId,
        seq: u64,
        digest: Hash,
    },
    LaneClosed {
        cell: CellId,
        seq: u64,
        deadline_height: u64,
    },
    Locked {
        tx_id: Hash,
        object_id: Hash,
        version: u64,
    },
    Confirmed {
        tx_id: Hash,
    },
    Decided {
        tx_id: Hash,
        outcome: Outcome,
    },
    Endorsed {
        tx_id: Hash,
        outcome: Outcome,
    },
    Applied {
        tx_id: Hash,
        outcome: Outcome,
    },
    Handover {
        next_epoch: u64,
        next_roster_digest: Hash,
    },
}

impl Statement {
    pub fn hash(&self) -> Hash {
        match self {
            Self::Sealed { cell, seq, digest } => {
                keccak256(&[b"pqois/v1/stmt/sealed", cell, &seq.to_le_bytes(), digest])
            }
            Self::LaneClosed {
                cell,
                seq,
                deadline_height,
            } => keccak256(&[
                b"pqois/v1/stmt/lane-closed",
                cell,
                &seq.to_le_bytes(),
                &deadline_height.to_le_bytes(),
            ]),
            Self::Locked {
                tx_id,
                object_id,
                version,
            } => keccak256(&[
                b"pqois/v1/stmt/locked",
                tx_id,
                object_id,
                &version.to_le_bytes(),
            ]),
            Self::Confirmed { tx_id } => keccak256(&[b"pqois/v1/stmt/confirmed", tx_id]),
            Self::Decided { tx_id, outcome } => {
                keccak256(&[b"pqois/v1/stmt/decided", tx_id, &[*outcome as u8]])
            }
            Self::Endorsed { tx_id, outcome } => {
                keccak256(&[b"pqois/v1/stmt/endorsed", tx_id, &[*outcome as u8]])
            }
            Self::Applied { tx_id, outcome } => {
                keccak256(&[b"pqois/v1/stmt/applied", tx_id, &[*outcome as u8]])
            }
            Self::Handover {
                next_epoch,
                next_roster_digest,
            } => keccak256(&[
                b"pqois/v1/stmt/handover",
                &next_epoch.to_le_bytes(),
                next_roster_digest,
            ]),
        }
    }
}

/// Block committed at `height` in an instance's [`BlockLengthTree`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BlockEntry {
    pub height: u64,
    pub statements: Vec<Statement>,
    pub handover_roster_digest: Option<Hash>,
}

impl BlockEntry {
    pub fn hash(&self) -> Hash {
        let mut buf = Vec::new();
        buf.extend_from_slice(&self.height.to_le_bytes());
        buf.extend_from_slice(&(self.statements.len() as u32).to_le_bytes());
        for s in &self.statements {
            buf.extend_from_slice(&s.hash());
        }
        match self.handover_roster_digest {
            Some(h) => {
                buf.push(1);
                buf.extend_from_slice(&h);
            }
            None => {
                buf.push(0);
                buf.extend_from_slice(&[0u8; 32]);
            }
        }
        keccak256(&[b"pqois/v1/block-entry", &buf])
    }
}

/// Position-addressed block tree paired with explicit `block_count` (`Dictionaries.thy`:
/// `blocks_shown`, `position_must_be_checked`, Run K5).
#[derive(Clone, Debug)]
pub struct BlockLengthTree {
    blocks: Vec<BlockEntry>,
    empty_hashes: [Hash; BLOCK_TREE_BITS + 1],
}

impl BlockLengthTree {
    pub fn empty() -> Self {
        Self {
            blocks: Vec::new(),
            empty_hashes: default_empty_block_hashes(),
        }
    }

    pub fn len(&self) -> u64 {
        self.blocks.len() as u64
    }

    pub fn is_empty(&self) -> bool {
        self.blocks.is_empty()
    }

    pub fn get(&self, height: u64) -> Option<&BlockEntry> {
        self.blocks.get(height as usize)
    }

    pub fn append(&mut self, mut block: BlockEntry) {
        block.height = self.len();
        self.blocks.push(block);
    }

    fn subtree_hash(&self, depth: usize, items: &[(u64, Hash)]) -> Hash {
        if items.is_empty() {
            return self.empty_hashes[depth];
        }
        if depth == BLOCK_TREE_BITS {
            return block_leaf_hash(Some(&items[0].1));
        }
        let mut left = Vec::new();
        let mut right = Vec::new();
        for &(idx, h) in items {
            if pos_bit(idx, depth) {
                right.push((idx, h));
            } else {
                left.push((idx, h));
            }
        }
        block_node_hash(
            &self.subtree_hash(depth + 1, &left),
            &self.subtree_hash(depth + 1, &right),
        )
    }

    pub fn root(&self) -> Hash {
        let items: Vec<(u64, Hash)> = self
            .blocks
            .iter()
            .enumerate()
            .map(|(i, b)| (i as u64, b.hash()))
            .collect();
        self.subtree_hash(0, &items)
    }

    pub fn prove(&self, index: u64) -> Option<Vec<Hash>> {
        if index >= self.len() {
            return None;
        }
        let mut cur: Vec<(u64, Hash)> = self
            .blocks
            .iter()
            .enumerate()
            .map(|(i, b)| (i as u64, b.hash()))
            .collect();
        let mut siblings = Vec::with_capacity(BLOCK_TREE_BITS);
        for d in 0..BLOCK_TREE_BITS {
            let mut left = Vec::new();
            let mut right = Vec::new();
            for &(idx, h) in &cur {
                if pos_bit(idx, d) {
                    right.push((idx, h));
                } else {
                    left.push((idx, h));
                }
            }
            if pos_bit(index, d) {
                siblings.push(self.subtree_hash(d + 1, &left));
                cur = right;
            } else {
                siblings.push(self.subtree_hash(d + 1, &right));
                cur = left;
            }
        }
        Some(siblings)
    }

    /// Verify `block_hash` at `index` under `(root, block_count)`, enforcing `index < block_count`
    /// (`position_must_be_checked`: rejects pre-planted blocks beyond `block_count`!).
    pub fn verify_block_at(
        root: &Hash,
        block_count: u64,
        index: u64,
        siblings: &[Hash],
        block_hash: &Hash,
    ) -> bool {
        if index >= block_count || siblings.len() != BLOCK_TREE_BITS {
            return false;
        }
        let mut acc = block_leaf_hash(Some(block_hash));
        for d in (0..BLOCK_TREE_BITS).rev() {
            let sib = &siblings[d];
            acc = if pos_bit(index, d) {
                block_node_hash(sib, &acc)
            } else {
                block_node_hash(&acc, sib)
            };
        }
        &acc == root
    }
}

// ---------------------------------------------------------------------------
// Sequential Multi-Epoch Handover Verifier `(V1)`–`(V2)`
// ---------------------------------------------------------------------------

/// Full consensus state tuple `(e, V, n, q, f, H)` (`proposition_23a`, `numbers_in_the_entry_needed`).
/// Exact equality compares ALL components including `(n, q, f, boundary_digest)` so a third-party
/// transaction cannot poison shared handover tables with `q = 1` (Run H18) or mismatched epochs (H10/H11).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConsensusState {
    pub epoch: u64,
    pub roster: Roster,
    pub n: usize,
    pub q: usize,
    pub f: usize,
    pub boundary_digest: ChainDigest,
}

impl ConsensusState {
    pub fn new(roster: Roster, boundary_digest: ChainDigest) -> Result<Self, WitnessError> {
        if roster.n == 0 || roster.q > roster.n || 2 * roster.q < roster.n + roster.f + 1 {
            return Err(WitnessError::InvalidRosterThresholds);
        }
        Ok(Self {
            epoch: roster.epoch,
            n: roster.n,
            q: roster.q,
            f: roster.f,
            roster,
            boundary_digest,
        })
    }

    pub fn instance_id(&self) -> InstanceId {
        self.roster.instance_id
    }
}

/// Verified handover transition `E -> E'` recorded by `(V1)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HandoverStep {
    pub from_state: ConsensusState,
    pub closing_cert: FinalityCert,
    pub closing_block: BlockEntry,
    pub closing_block_proof: Vec<Hash>,
    pub next_roster_spec: NextRosterSpec,
    pub next_state: ConsensusState,
}

/// How a statement of instance `X` is presented under `(V2)`.
#[allow(clippy::large_enum_variant)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StatementReceipt {
    /// Active latest consensus state certificate at `height >= latest.boundary_digest.block_count`.
    ByLatestCert {
        cert: FinalityCert,
        block: BlockEntry,
        block_proof: Vec<Hash>,
    },
    /// Retired epoch (`recorded_step_index < steps.len()`): accepted strictly via a Merkle
    /// path into that epoch's recorded closing boundary digest `H_e` (rejecting post-handover
    /// retired-key forks H1/H2 while keeping pre-handover decisions live if `e+1` crashes H5).
    ByBoundaryPath {
        recorded_step_index: usize,
        block: BlockEntry,
        block_proof: Vec<Hash>,
    },
}

/// Self-contained proof of a statement from `F`'s checkpoint alone (`walk + receipt`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SelfContainedReceipt {
    pub handovers: Vec<HandoverStep>,
    pub receipt: StatementReceipt,
}

/// Sequential light-client verifier enforcing `(V1)` and `(V2)` starting strictly from
/// a descriptor's full `checkpoint` tuple under `rule`.
#[derive(Clone, Debug)]
pub struct HandoverVerifier {
    checkpoint: ConsensusState,
    rule: ThresholdRule,
    steps: Vec<HandoverStep>,
}

impl HandoverVerifier {
    pub fn from_checkpoint(
        checkpoint: ConsensusState,
        rule: ThresholdRule,
    ) -> Result<Self, WitnessError> {
        // Re-validate counted distinct keys and thresholds on the checkpoint, and require the
        // roster that certificates are verified against to be exactly that validated roster:
        // `(n, q, f)` stated on the tuple and on its roster must be the same numbers.
        let counted = Roster::new(
            checkpoint.roster.validators.clone(),
            checkpoint.n,
            checkpoint.q,
            checkpoint.f,
            checkpoint.roster.c,
        )?;
        if counted != checkpoint.roster || checkpoint.epoch != checkpoint.roster.epoch {
            return Err(WitnessError::HandoverCheckpointMismatch);
        }
        Ok(Self {
            checkpoint,
            rule,
            steps: Vec::new(),
        })
    }

    pub fn checkpoint(&self) -> &ConsensusState {
        &self.checkpoint
    }

    pub fn latest_state(&self) -> &ConsensusState {
        self.steps
            .last()
            .map_or(&self.checkpoint, |s| &s.next_state)
    }

    pub fn recorded_steps(&self) -> &[HandoverStep] {
        &self.steps
    }

    /// Rule `(V1)`: Verify a certificate under an explicit `ConsensusState` and `ThresholdRule`.
    pub fn verify_cert_under_state(
        state: &ConsensusState,
        rule: ThresholdRule,
        cert: &FinalityCert,
    ) -> Result<BTreeSet<u32>, WitnessError> {
        if cert.payload.instance_id != state.instance_id()
            || cert.payload.epoch != state.epoch
            || cert.payload.prev_boundary != state.boundary_digest
        {
            return Err(WitnessError::BoundaryMismatch);
        }
        if cert.payload.chain_digest.block_count <= state.boundary_digest.block_count {
            return Err(WitnessError::MonotonicityViolation);
        }
        let kappa = rule.evaluate(&state.roster);
        cert.verify(&state.roster, kappa)
    }

    /// Rule `(V1)`: Record the next consensus state `(e+1, V', n', q', f', H_e)` if valid.
    /// Only the *first* valid handover from `latest_state()` is recorded.
    pub fn record_handover(
        &mut self,
        closing_cert: FinalityCert,
        closing_block: BlockEntry,
        closing_block_proof: Vec<Hash>,
        next_roster_spec: NextRosterSpec,
    ) -> Result<&ConsensusState, WitnessError> {
        let cur = self.latest_state().clone();
        Self::verify_cert_under_state(&cur, self.rule, &closing_cert)?;

        let h_e = closing_cert.payload.chain_digest;
        let tip_index = h_e.block_count - 1;
        if closing_block.height != tip_index || tip_index < cur.boundary_digest.block_count {
            return Err(WitnessError::BlockIndexOutOfRange {
                index: closing_block.height,
                block_count: h_e.block_count,
            });
        }
        if !BlockLengthTree::verify_block_at(
            &h_e.block_tree_root,
            h_e.block_count,
            tip_index,
            &closing_block_proof,
            &closing_block.hash(),
        ) {
            return Err(WitnessError::DictionaryProofInvalid);
        }

        let next_epoch = cur
            .epoch
            .checked_add(1)
            .ok_or(WitnessError::InvalidEpochLayout)?;
        let next_roster = next_roster_spec.validate(cur.instance_id(), next_epoch)?;
        let next_digest = next_roster.digest();

        // Check that `h_e` and `closing_block` commit to `next_digest` and no other handover!
        if h_e.handover_roster_digest != Some(next_digest)
            || closing_block.handover_roster_digest != Some(next_digest)
        {
            return Err(WitnessError::BoundaryMismatch);
        }
        let hnd_stmts: Vec<&Statement> = closing_block
            .statements
            .iter()
            .filter(|s| matches!(s, Statement::Handover { .. }))
            .collect();
        if hnd_stmts.len() != 1
            || hnd_stmts[0]
                != &(Statement::Handover {
                    next_epoch,
                    next_roster_digest: next_digest,
                })
        {
            return Err(WitnessError::InvalidEncoding);
        }

        let next_state = ConsensusState::new(next_roster, h_e)?;
        self.steps.push(HandoverStep {
            from_state: cur,
            closing_cert,
            closing_block,
            closing_block_proof,
            next_roster_spec,
            next_state,
        });
        Ok(self.latest_state())
    }

    /// Rule `(V2)`: Verify that `statement` was certified by `X` along the verified sequence
    /// starting strictly at `self.checkpoint`. Returns the verified block height.
    pub fn verify_statement(
        &self,
        receipt: &StatementReceipt,
        expected: &Statement,
    ) -> Result<u64, WitnessError> {
        match receipt {
            StatementReceipt::ByLatestCert {
                cert,
                block,
                block_proof,
            } => {
                let latest = self.latest_state();
                if cert.payload.epoch < latest.epoch {
                    return Err(WitnessError::RetiredEpochDirectCertRejected);
                }
                Self::verify_cert_under_state(latest, self.rule, cert)?;
                let d = &cert.payload.chain_digest;
                if block.height < latest.boundary_digest.block_count || block.height >= d.block_count
                {
                    return Err(WitnessError::BlockIndexOutOfRange {
                        index: block.height,
                        block_count: d.block_count,
                    });
                }
                if !BlockLengthTree::verify_block_at(
                    &d.block_tree_root,
                    d.block_count,
                    block.height,
                    block_proof,
                    &block.hash(),
                ) {
                    return Err(WitnessError::DictionaryProofInvalid);
                }
                if !block.statements.contains(expected) {
                    return Err(WitnessError::InvalidEncoding);
                }
                Ok(block.height)
            }
            StatementReceipt::ByBoundaryPath {
                recorded_step_index,
                block,
                block_proof,
            } => {
                let step = self
                    .steps
                    .get(*recorded_step_index)
                    .ok_or(WitnessError::InvalidEncoding)?;
                let lower = step.from_state.boundary_digest.block_count;
                let h_e = &step.next_state.boundary_digest;
                if block.height < lower || block.height >= h_e.block_count {
                    return Err(WitnessError::BlockIndexOutOfRange {
                        index: block.height,
                        block_count: h_e.block_count,
                    });
                }
                if !BlockLengthTree::verify_block_at(
                    &h_e.block_tree_root,
                    h_e.block_count,
                    block.height,
                    block_proof,
                    &block.hash(),
                ) {
                    return Err(WitnessError::DictionaryProofInvalid);
                }
                if !block.statements.contains(expected) {
                    return Err(WitnessError::InvalidEncoding);
                }
                Ok(block.height)
            }
        }
    }

    /// Verify a [`SelfContainedReceipt`] strictly from `(checkpoint, rule)` alone (as required
    /// for `Theta` at `R_{i >= 2}` so local handover-table splits never block endorsements, Run M3/M12).
    pub fn verify_self_contained(
        checkpoint: &ConsensusState,
        rule: ThresholdRule,
        proof: &SelfContainedReceipt,
        expected: &Statement,
    ) -> Result<u64, WitnessError> {
        let mut verifier = Self::from_checkpoint(checkpoint.clone(), rule)?;
        for step in &proof.handovers {
            if &step.from_state != verifier.latest_state() {
                return Err(WitnessError::HandoverCheckpointMismatch);
            }
            verifier.record_handover(
                step.closing_cert.clone(),
                step.closing_block.clone(),
                step.closing_block_proof.clone(),
                step.next_roster_spec.clone(),
            )?;
            if verifier.latest_state() != &step.next_state {
                return Err(WitnessError::HandoverCheckpointMismatch);
            }
        }
        verifier.verify_statement(&proof.receipt, expected)
    }
}

// ---------------------------------------------------------------------------
// Cross-Authority Atomic Commit (`Descriptor F`, Table 2 Guards, Rule W, `(m, l, s)`)
// ---------------------------------------------------------------------------

pub const OWNER_DESCRIPTOR_CTX: &[u8] = b"pqois/v1/tx-descriptor-owner";

/// Per-participant leg inside a cross-authority transaction [`Descriptor`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParticipantLeg {
    pub instance: InstanceId,
    pub object_id: Hash,
    pub version: u64,
    pub max_lock_height: u64,
    pub owner_vk: CutVerifyKey,
    pub commit_effect_digest: Hash,
}

/// Cross-authority atomic commit descriptor `F` (`T = F.tx_id()`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Descriptor {
    pub participants: Vec<ParticipantLeg>,
    pub arbiters: Vec<InstanceId>,
    pub r1_deadline_height: u64,
    pub checkpoints: BTreeMap<InstanceId, ConsensusState>,
    pub threshold_rules: BTreeMap<InstanceId, ThresholdRule>,
    pub owner_signatures: Vec<Vec<u8>>,
}

impl Descriptor {
    pub fn tx_id(&self) -> Hash {
        let mut buf = Vec::new();
        buf.extend_from_slice(&(self.participants.len() as u32).to_le_bytes());
        for p in &self.participants {
            buf.extend_from_slice(&p.instance);
            buf.extend_from_slice(&p.object_id);
            buf.extend_from_slice(&p.version.to_le_bytes());
            buf.extend_from_slice(&p.max_lock_height.to_le_bytes());
            buf.extend_from_slice(p.owner_vk.as_bytes());
            buf.extend_from_slice(&p.commit_effect_digest);
        }
        buf.extend_from_slice(&(self.arbiters.len() as u32).to_le_bytes());
        for r in &self.arbiters {
            buf.extend_from_slice(r);
        }
        buf.extend_from_slice(&self.r1_deadline_height.to_le_bytes());
        buf.extend_from_slice(&(self.checkpoints.len() as u32).to_le_bytes());
        for (inst, cp) in &self.checkpoints {
            buf.extend_from_slice(inst);
            buf.extend_from_slice(&cp.epoch.to_le_bytes());
            buf.extend_from_slice(&cp.roster.digest());
            buf.extend_from_slice(&(cp.n as u64).to_le_bytes());
            buf.extend_from_slice(&(cp.q as u64).to_le_bytes());
            buf.extend_from_slice(&(cp.f as u64).to_le_bytes());
            buf.extend_from_slice(&cp.boundary_digest.hash());
        }
        buf.extend_from_slice(&(self.threshold_rules.len() as u32).to_le_bytes());
        for (inst, rule) in &self.threshold_rules {
            buf.extend_from_slice(inst);
            match rule {
                ThresholdRule::Quorum => buf.push(0),
                ThresholdRule::Supermajority { num, den } => {
                    buf.push(1);
                    buf.extend_from_slice(&num.to_le_bytes());
                    buf.extend_from_slice(&den.to_le_bytes());
                }
            }
        }
        keccak256(&[b"pqois/v1/atomic-descriptor", &buf])
    }

    /// Validate that `F` is complete, arbiters are distinct and non-empty, every participant
    /// and arbiter has a valid counted-key checkpoint and threshold rule, and all owners signed `T`.
    pub fn validate(&self) -> Result<Hash, WitnessError> {
        if self.participants.is_empty()
            || self.arbiters.is_empty()
            || self.owner_signatures.len() != self.participants.len()
        {
            return Err(WitnessError::InvalidDescriptor);
        }
        let mut distinct_parts = BTreeSet::new();
        for leg in &self.participants {
            if !distinct_parts.insert(leg.instance) {
                return Err(WitnessError::InvalidDescriptor);
            }
        }
        let mut distinct_arbs = BTreeSet::new();
        for arb in &self.arbiters {
            if !distinct_arbs.insert(*arb) {
                return Err(WitnessError::InvalidDescriptor);
            }
        }
        for inst in self
            .participants
            .iter()
            .map(|p| &p.instance)
            .chain(self.arbiters.iter())
        {
            let cp = self
                .checkpoints
                .get(inst)
                .ok_or(WitnessError::InvalidDescriptor)?;
            if &cp.instance_id() != inst || !self.threshold_rules.contains_key(inst) {
                return Err(WitnessError::InvalidDescriptor);
            }
            let _ = HandoverVerifier::from_checkpoint(cp.clone(), self.threshold_rules[inst])?;
        }
        let tx_id = self.tx_id();
        for (leg, sig) in self.participants.iter().zip(&self.owner_signatures) {
            if !leg.owner_vk.verify(OWNER_DESCRIPTOR_CTX, &tx_id, sig) {
                return Err(WitnessError::InvalidDescriptor);
            }
        }
        Ok(tx_id)
    }
}

/// Either a normal `(V1)`–`(V2)` certified arbiter outcome receipt, OR under **Rule W**
/// (`Convictions.thy`) an unsigned wildcard accompanied by a self-contained conviction of `R_r`
/// from `F.checkpoints[R_r]`.
#[allow(clippy::large_enum_variant)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ArbiterSlotEvidence {
    Certified(SelfContainedReceipt),
    RuleWConvicted(ArbiterConviction),
}

pub fn arbiter_record_dict_key(tx_id: &Hash) -> Hash {
    keccak256(&[b"pqois/v1/dict/arbiter-outcome", tx_id])
}

pub fn encode_arbiter_record(outcome: Outcome) -> Vec<u8> {
    vec![outcome as u8]
}

fn verify_arbiter_slot(
    descriptor: &Descriptor,
    tx_id: &Hash,
    arbiter_index: usize,
    outcome: Outcome,
    evidence: &ArbiterSlotEvidence,
    allow_rule_w: bool,
) -> Result<(), WitnessError> {
    let arb_id = descriptor
        .arbiters
        .get(arbiter_index)
        .ok_or(WitnessError::MissingArbiterOutcome)?;
    let cp = descriptor
        .checkpoints
        .get(arb_id)
        .ok_or(WitnessError::MissingArbiterOutcome)?;
    let rule = descriptor.threshold_rules[arb_id];

    match evidence {
        ArbiterSlotEvidence::Certified(proof) => {
            let expected_stmt = if arbiter_index == 0 {
                Statement::Decided {
                    tx_id: *tx_id,
                    outcome,
                }
            } else {
                Statement::Endorsed {
                    tx_id: *tx_id,
                    outcome,
                }
            };
            HandoverVerifier::verify_self_contained(cp, rule, proof, &expected_stmt)?;
            Ok(())
        }
        ArbiterSlotEvidence::RuleWConvicted(conviction) => {
            if !allow_rule_w {
                return Err(WitnessError::InvalidConviction);
            }
            let r1_tx_deadline =
                (arbiter_index == 0).then_some((*tx_id, descriptor.r1_deadline_height));
            verify_arbiter_conviction(cp, rule, r1_tx_deadline, conviction).map(|_| ())
        }
    }
}

/// Lock state of an object at a participant authority.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ObjectState {
    pub version: u64,
    pub active_lock: Option<ActiveLock>,
    pub last_applied_effect: Option<Hash>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ActiveLock {
    pub tx_id: Hash,
    pub confirmed: bool,
}

/// Participant authority execution engine enforcing Table 2 (`Lock`, `Confirm`, `Apply`)
/// with zero local lock timeouts (`Proposition 8a` / Run L1) and optional **Rule W** support.
pub struct ParticipantEngine {
    pub instance_id: InstanceId,
    pub allow_rule_w: bool,
    pub current_height: u64,
    pub objects: BTreeMap<Hash, ObjectState>,
    pub blocks: BlockLengthTree,
    pub state_dict: KeyTriedDict,
}

impl ParticipantEngine {
    pub fn new(instance_id: InstanceId, allow_rule_w: bool) -> Self {
        Self {
            instance_id,
            allow_rule_w,
            current_height: 0,
            objects: BTreeMap::new(),
            blocks: BlockLengthTree::empty(),
            state_dict: KeyTriedDict::empty(),
        }
    }

    pub fn register_object(&mut self, object_id: Hash, initial_version: u64) {
        self.objects.insert(
            object_id,
            ObjectState {
                version: initial_version,
                active_lock: None,
                last_applied_effect: None,
            },
        );
    }

    fn leg_for<'a>(&self, f: &'a Descriptor) -> Result<&'a ParticipantLeg, WitnessError> {
        f.participants
            .iter()
            .find(|p| p.instance == self.instance_id)
            .ok_or(WitnessError::InvalidDescriptor)
    }

    /// `LOCK(F)`: checks owner signed `F`, `x_j` free at `v_j`, `height < a_j`.
    pub fn lock(&mut self, f: &Descriptor) -> Result<Statement, WitnessError> {
        let tx_id = f.validate()?;
        let leg = self.leg_for(f)?.clone();
        if self.current_height >= leg.max_lock_height {
            return Err(WitnessError::InvalidLockGuard);
        }
        let obj = self
            .objects
            .get_mut(&leg.object_id)
            .ok_or(WitnessError::InvalidLockGuard)?;
        if obj.version != leg.version || obj.active_lock.is_some() {
            return Err(WitnessError::InvalidLockGuard);
        }
        obj.active_lock = Some(ActiveLock {
            tx_id,
            confirmed: false,
        });
        let stmt = Statement::Locked {
            tx_id,
            object_id: leg.object_id,
            version: leg.version,
        };
        self.blocks.append(BlockEntry {
            height: self.current_height,
            statements: vec![stmt.clone()],
            handover_roster_digest: None,
        });
        self.current_height += 1;
        Ok(stmt)
    }

    /// `CONFIRM(F, Lambda)`: verifies every participant's `Locked(T, x_i, v_i)` receipt from `F`'s
    /// checkpoints and marks local lock `confirmed = true` (`unaware_no_commit`, Run M1).
    pub fn confirm(
        &mut self,
        f: &Descriptor,
        lambda_locks: &BTreeMap<InstanceId, SelfContainedReceipt>,
    ) -> Result<Statement, WitnessError> {
        let tx_id = f.validate()?;
        let leg = self.leg_for(f)?.clone();
        let obj = self
            .objects
            .get(&leg.object_id)
            .ok_or(WitnessError::InvalidLockGuard)?;
        if obj.version != leg.version
            || obj.active_lock.as_ref().map(|l| l.tx_id) != Some(tx_id)
        {
            return Err(WitnessError::InvalidLockGuard);
        }

        for peer in &f.participants {
            let receipt = lambda_locks
                .get(&peer.instance)
                .ok_or(WitnessError::MissingParticipantReceipts)?;
            let cp = &f.checkpoints[&peer.instance];
            let rule = f.threshold_rules[&peer.instance];
            let expected = Statement::Locked {
                tx_id,
                object_id: peer.object_id,
                version: peer.version,
            };
            HandoverVerifier::verify_self_contained(cp, rule, receipt, &expected)?;
        }

        let obj = self.objects.get_mut(&leg.object_id).expect("checked");
        obj.active_lock = Some(ActiveLock {
            tx_id,
            confirmed: true,
        });
        let stmt = Statement::Confirmed { tx_id };
        self.blocks.append(BlockEntry {
            height: self.current_height,
            statements: vec![stmt.clone()],
            handover_roster_digest: None,
        });
        self.current_height += 1;
        Ok(stmt)
    }

    /// `APPLY(F, outcome, Phi)`: applies `outcome` to a locked object (or cancels a free object
    /// on `Fail` below `a_j`), verifying `Phi` across all `m` arbiters (`R_1..R_m`) and strictly
    /// requiring `confirmed == true` whenever `outcome == Commit` (`validity_with_convictions`).
    pub fn apply(
        &mut self,
        f: &Descriptor,
        outcome: Outcome,
        phi: &[ArbiterSlotEvidence],
    ) -> Result<Statement, WitnessError> {
        let tx_id = f.validate()?;
        if phi.len() != f.arbiters.len() {
            return Err(WitnessError::MissingArbiterOutcome);
        }
        for (idx, ev) in phi.iter().enumerate() {
            verify_arbiter_slot(f, &tx_id, idx, outcome, ev, self.allow_rule_w)?;
        }

        let leg = self.leg_for(f)?.clone();
        let obj = self
            .objects
            .get_mut(&leg.object_id)
            .ok_or(WitnessError::InvalidLockGuard)?;
        if obj.version != leg.version {
            return Err(WitnessError::InvalidLockGuard);
        }

        match &obj.active_lock {
            Some(lock) if lock.tx_id == tx_id => {
                if outcome == Outcome::Commit && !lock.confirmed {
                    return Err(WitnessError::UnconfirmedCommit);
                }
                obj.active_lock = None;
                obj.version += 1;
                if outcome == Outcome::Commit {
                    obj.last_applied_effect = Some(leg.commit_effect_digest);
                }
            }
            None if outcome == Outcome::Fail => {
                if self.current_height >= leg.max_lock_height {
                    return Err(WitnessError::InvalidLockGuard);
                }
                obj.version += 1;
            }
            _ => return Err(WitnessError::InvalidLockGuard),
        }

        let app_key = keccak256(&[b"pqois/v1/dict/participant-applied", &tx_id]);
        self.state_dict.insert(app_key, vec![outcome as u8]);
        let stmt = Statement::Applied { tx_id, outcome };
        self.blocks.append(BlockEntry {
            height: self.current_height,
            statements: vec![stmt.clone()],
            handover_roster_digest: None,
        });
        self.current_height += 1;
        Ok(stmt)
    }
}

/// Arbiter authority execution engine (`R_1` deadline decider and `R_{i >= 2}` chain endorser)
/// maintaining permanent `KeyTriedDict` outcome records (preventing pruning framing Run P1/Q1).
pub struct ArbiterEngine {
    pub instance_id: InstanceId,
    pub allow_rule_w: bool,
    pub current_height: u64,
    pub blocks: BlockLengthTree,
    pub state_dict: KeyTriedDict,
}

impl ArbiterEngine {
    pub fn new(instance_id: InstanceId, allow_rule_w: bool) -> Self {
        Self {
            instance_id,
            allow_rule_w,
            current_height: 0,
            blocks: BlockLengthTree::empty(),
            state_dict: KeyTriedDict::empty(),
        }
    }

    fn verify_all_confirmations(
        f: &Descriptor,
        tx_id: &Hash,
        confirmations: &BTreeMap<InstanceId, SelfContainedReceipt>,
    ) -> Result<(), WitnessError> {
        for leg in &f.participants {
            let proof = confirmations
                .get(&leg.instance)
                .ok_or(WitnessError::MissingParticipantReceipts)?;
            let cp = &f.checkpoints[&leg.instance];
            let rule = f.threshold_rules[&leg.instance];
            HandoverVerifier::verify_self_contained(
                cp,
                rule,
                proof,
                &Statement::Confirmed { tx_id: *tx_id },
            )?;
        }
        Ok(())
    }

    /// At `R_1`: `COMMIT(F, Gamma)` — requires `height < d`, `Gamma` valid confirmations for all
    /// participants, and `Commit` not yet recorded for `T`. Writes permanent `Commit` entry.
    pub fn r1_commit(
        &mut self,
        f: &Descriptor,
        gamma_confirmations: &BTreeMap<InstanceId, SelfContainedReceipt>,
    ) -> Result<Statement, WitnessError> {
        let tx_id = f.validate()?;
        if f.arbiters.first() != Some(&self.instance_id) {
            return Err(WitnessError::InvalidDescriptor);
        }
        if self.current_height >= f.r1_deadline_height {
            return Err(WitnessError::DeadlineNotReached {
                current: self.current_height,
                deadline: f.r1_deadline_height,
            });
        }
        let key = arbiter_record_dict_key(&tx_id);
        if self.state_dict.get(&key).is_some() {
            return Err(WitnessError::AlreadyDecided);
        }
        Self::verify_all_confirmations(f, &tx_id, gamma_confirmations)?;

        self.state_dict
            .insert(key, encode_arbiter_record(Outcome::Commit));
        let stmt = Statement::Decided {
            tx_id,
            outcome: Outcome::Commit,
        };
        self.blocks.append(BlockEntry {
            height: self.current_height,
            statements: vec![stmt.clone()],
            handover_roster_digest: None,
        });
        self.current_height += 1;
        Ok(stmt)
    }

    /// At `R_1`: `FAIL(F)` — requires `height >= d` and `Commit` not recorded in `KeyTriedDict`.
    pub fn r1_fail(&mut self, f: &Descriptor) -> Result<Statement, WitnessError> {
        let tx_id = f.validate()?;
        if f.arbiters.first() != Some(&self.instance_id) {
            return Err(WitnessError::InvalidDescriptor);
        }
        if self.current_height < f.r1_deadline_height {
            return Err(WitnessError::DeadlineNotReached {
                current: self.current_height,
                deadline: f.r1_deadline_height,
            });
        }
        let key = arbiter_record_dict_key(&tx_id);
        if self.state_dict.get(&key).is_some() {
            return Err(WitnessError::AlreadyDecided);
        }
        self.state_dict
            .insert(key, encode_arbiter_record(Outcome::Fail));
        let stmt = Statement::Decided {
            tx_id,
            outcome: Outcome::Fail,
        };
        self.blocks.append(BlockEntry {
            height: self.current_height,
            statements: vec![stmt.clone()],
            handover_roster_digest: None,
        });
        self.current_height += 1;
        Ok(stmt)
    }

    /// At `R_i` (`i >= 2`, 0-indexed `arb_pos >= 1`): `ENDORSE(F, outcome, Psi, Theta)`.
    /// Checks `Psi` covers `R_1..R_{i-1}` (accepting Rule W convictions if enabled), checks
    /// self-contained `Theta` confirmations from `F`'s checkpoints when `outcome == Commit`
    /// (Runs M3, M12), and writes permanent `KeyTriedDict` outcome record once.
    pub fn endorse(
        &mut self,
        f: &Descriptor,
        outcome: Outcome,
        psi_predecessors: &[ArbiterSlotEvidence],
        theta_confirmations: Option<&BTreeMap<InstanceId, SelfContainedReceipt>>,
    ) -> Result<Statement, WitnessError> {
        let tx_id = f.validate()?;
        let arb_pos = f
            .arbiters
            .iter()
            .position(|a| a == &self.instance_id)
            .ok_or(WitnessError::InvalidDescriptor)?;
        if arb_pos == 0 || psi_predecessors.len() != arb_pos {
            return Err(WitnessError::MissingArbiterOutcome);
        }
        let key = arbiter_record_dict_key(&tx_id);
        if self.state_dict.get(&key).is_some() {
            return Err(WitnessError::AlreadyDecided);
        }
        for (idx, ev) in psi_predecessors.iter().enumerate() {
            verify_arbiter_slot(f, &tx_id, idx, outcome, ev, self.allow_rule_w)?;
        }
        if outcome == Outcome::Commit {
            let theta = theta_confirmations.ok_or(WitnessError::MissingParticipantReceipts)?;
            Self::verify_all_confirmations(f, &tx_id, theta)?;
        }

        self.state_dict.insert(key, encode_arbiter_record(outcome));
        let stmt = Statement::Endorsed { tx_id, outcome };
        self.blocks.append(BlockEntry {
            height: self.current_height,
            statements: vec![stmt.clone()],
            handover_roster_digest: None,
        });
        self.current_height += 1;
        Ok(stmt)
    }
}

// ---------------------------------------------------------------------------
// Interior `(m, l, s)` Trade-Off & Quorum-`l` PBFT-View Arbiter Panel
// ---------------------------------------------------------------------------

/// Check the tight `(m, l, s)` safety-liveness inequality (`theorem_11_tradeoff` / Result 9):
/// `m >= 1`, `l > m / 2` (`2 * l > m`), `l <= m`, and `2 * (m - l) + 1 <= s <= m`.
/// Note: the arbiter chain operates at `(l, s) = (m, 1)`.
pub const fn check_mls_tradeoff(m: usize, l: usize, s: usize) -> bool {
    if m == 0 || l > m || s == 0 || s > m {
        return false;
    }
    (2 * l > m) && (s >= 2 * (m - l) + 1)
}

/// View-entry threshold `m - l + 1` for interior `(m, l, s)` PBFT-view panels (`theorem_12_every_point`).
pub const fn panel_view_entry_threshold(m: usize, l: usize) -> usize {
    m.saturating_sub(l) + 1
}

/// Vote or Rule W conviction from one arbiter `R_r` in a quorum-`l` PBFT-view panel (`view_w`).
#[allow(clippy::large_enum_variant)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PanelVoteEvidence {
    /// Certified `Endorsed(T, outcome)` / view-accept statement emitted by `R_r` at `(view, outcome)`.
    SignedAccept(SelfContainedReceipt),
    /// Self-contained conviction of `R_r` under closed epochs (`prop:rulew_interior`).
    RuleWConvicted(ArbiterConviction),
}

/// Verify an interior `(m, l, s)` panel decision certificate with quorum `l` and `s = 2(m - l) + 1`:
/// checks `check_mls_tradeoff(m, l, s)`, verifies `>= l` distinct arbiters in `F.arbiters`
/// accepted `(tx_id, outcome)` (or were convicted under Rule W), and when `outcome == Commit`
/// verifies self-contained participant confirmations `Gamma` from `F`'s checkpoints!
pub fn verify_interior_panel_outcome(
    f: &Descriptor,
    l: usize,
    s: usize,
    outcome: Outcome,
    panel_votes: &BTreeMap<InstanceId, PanelVoteEvidence>,
    confirmations_if_commit: Option<&BTreeMap<InstanceId, SelfContainedReceipt>>,
    allow_rule_w: bool,
) -> Result<(), WitnessError> {
    let m = f.arbiters.len();
    if !check_mls_tradeoff(m, l, s) {
        return Err(WitnessError::InvalidMlsParameters);
    }
    let tx_id = f.validate()?;
    if outcome == Outcome::Commit {
        let confs = confirmations_if_commit.ok_or(WitnessError::MissingParticipantReceipts)?;
        ArbiterEngine::verify_all_confirmations(f, &tx_id, confs)?;
    }

    let mut counted = 0usize;
    for (idx, arb_id) in f.arbiters.iter().enumerate() {
        let Some(ev) = panel_votes.get(arb_id) else {
            continue;
        };
        let cp = &f.checkpoints[arb_id];
        let rule = f.threshold_rules[arb_id];
        match ev {
            PanelVoteEvidence::SignedAccept(receipt) => {
                let stmt = if idx == 0 {
                    Statement::Decided { tx_id, outcome }
                } else {
                    Statement::Endorsed { tx_id, outcome }
                };
                HandoverVerifier::verify_self_contained(cp, rule, receipt, &stmt)?;
                counted += 1;
            }
            PanelVoteEvidence::RuleWConvicted(conv) => {
                if !allow_rule_w {
                    return Err(WitnessError::InvalidConviction);
                }
                let r1_tx_d = (idx == 0).then_some((tx_id, f.r1_deadline_height));
                verify_arbiter_conviction(cp, rule, r1_tx_d, conv)?;
                counted += 1;
            }
        }
    }
    if counted < l {
        return Err(WitnessError::InsufficientQuorum {
            got: counted,
            need: l,
        });
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn key_tried_dict_pins_unique_leaf_and_block_tree_rejects_planted_out_of_range() {
        let mut dict = KeyTriedDict::empty();
        let k1 = keccak256(&[b"tx-1"]);
        let k2 = keccak256(&[b"tx-2"]);
        let r0 = dict.root();
        let p1_empty = dict.prove(&k1);
        assert!(KeyTriedDict::verify_opening(&r0, &k1, &p1_empty, None));
        assert!(!KeyTriedDict::verify_opening(&r0, &k1, &p1_empty, Some(&[1])));

        dict.insert(k1, vec![Outcome::Commit as u8]);
        let r1 = dict.root();
        let p1_val = dict.prove(&k1);
        let p2_empty = dict.prove(&k2);
        assert!(KeyTriedDict::verify_opening(
            &r1,
            &k1,
            &p1_val,
            Some(&[Outcome::Commit as u8])
        ));
        assert!(!KeyTriedDict::verify_opening(&r1, &k1, &p1_val, None));
        assert!(KeyTriedDict::verify_opening(&r1, &k2, &p2_empty, None));
        assert_eq!(
            KeyTriedDict::verified_put(&r0, &k1, &p1_empty, None, Some(&[Outcome::Commit as u8])),
            Ok(r1)
        );

        // `BlockLengthTree` (`position_must_be_checked`, Run K5):
        let mut btree = BlockLengthTree::empty();
        let b0 = BlockEntry {
            height: 0,
            statements: vec![Statement::Confirmed { tx_id: k1 }],
            handover_roster_digest: None,
        };
        let b1 = BlockEntry {
            height: 1,
            statements: vec![Statement::Confirmed { tx_id: k2 }],
            handover_roster_digest: None,
        };
        btree.append(b0.clone());
        btree.append(b1.clone());
        let root2 = btree.root();
        let proof1 = btree.prove(1).unwrap();
        assert!(BlockLengthTree::verify_block_at(&root2, 2, 1, &proof1, &b1.hash()));
        // If `block_count` is stated as 1, index 1 MUST be rejected even though it sits in `root2`!
        assert!(!BlockLengthTree::verify_block_at(&root2, 1, 1, &proof1, &b1.hash()));
    }

    #[test]
    fn mls_tradeoff_matches_isabelle_theorem_11_bounds() {
        // m = 5 (`Figure 2`): (5, 1), (4, 3), (3, 5) achievable; (4, 2), (3, 4), (2, 5) impossible.
        assert!(check_mls_tradeoff(5, 5, 1));
        assert!(check_mls_tradeoff(5, 4, 3));
        assert!(check_mls_tradeoff(5, 3, 5));
        assert!(!check_mls_tradeoff(5, 4, 2));
        assert!(!check_mls_tradeoff(5, 3, 4));
        assert!(!check_mls_tradeoff(5, 2, 5));
        // m = 2 ("I trust mine, you trust yours"): ONLY l = 2 (`s >= 1`) is valid!
        assert!(check_mls_tradeoff(2, 2, 1));
        assert!(!check_mls_tradeoff(2, 1, 2));
        assert_eq!(panel_view_entry_threshold(5, 4), 2);
        assert_eq!(panel_view_entry_threshold(5, 3), 3);
    }

    #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
    struct CommitKey(u32);
    impl crate::puncture::RecordName for CommitKey {
        fn record_name(&self) -> String {
            format!("ck-{}", self.0)
        }
        fn parse_name(name: &str) -> Option<Self> {
            name.strip_prefix("ck-")?.parse().ok().map(CommitKey)
        }
    }

    fn mk_cluster(
        inst: InstanceId,
        epoch: u64,
        base_id: u32,
        store: &mut crate::puncture::MemDurableStore<CommitKey>,
    ) -> (Vec<crate::puncture::EpochVoter>, Roster) {
        use crate::puncture::{EpochVoteLayout, EpochVoter, StoreSink, Winternitz};
        use zeroize::Zeroizing;
        let layout = EpochVoteLayout {
            instance_id: inst,
            epoch,
            first_height: 1,
            num_heights: 6,
            views_per_height: 1,
            w: Winternitz::W32,
        };
        let mut voters = Vec::new();
        let mut recs = Vec::new();
        for i in 0..4u32 {
            let member = base_id + i;
            let mut sink = StoreSink::new(store, CommitKey(member * 100 + epoch as u32));
            let v = EpochVoter::initialize(
                member,
                layout,
                Zeroizing::new([(member as u8).wrapping_add(epoch as u8); 32]),
                Zeroizing::new([(member as u8).wrapping_add(55); 32]),
                &mut sink,
            )
            .unwrap();
            recs.push(v.record().clone());
            voters.push(v);
        }
        let roster = Roster::new(recs, 4, 3, 1, 0).unwrap();
        (voters, roster)
    }

    #[allow(clippy::too_many_arguments)]
    fn mk_cert(
        voters: &mut [crate::puncture::EpochVoter],
        store: &mut crate::puncture::MemDurableStore<CommitKey>,
        inst: InstanceId,
        epoch: u64,
        vote_height: u32,
        prev_boundary: ChainDigest,
        chain_digest: ChainDigest,
        signers: &[usize],
    ) -> FinalityCert {
        use crate::authority::FinalityPayload;
        use crate::puncture::{StoreSink, VoteKind, VotePosition};
        let payload = FinalityPayload {
            instance_id: inst,
            epoch,
            vote_height,
            prev_boundary,
            chain_digest,
        };
        let msg = payload.signing_digest();
        let mut votes = Vec::new();
        for &idx in signers {
            let member = voters[idx].record().member;
            let mut sink = StoreSink::new(store, CommitKey(member * 100 + epoch as u32));
            let v = if chain_digest.handover_roster_digest.is_some() {
                voters[idx].close_epoch(&msg, &mut sink).unwrap()
            } else {
                voters[idx]
                    .vote(
                        VotePosition {
                            height: vote_height,
                            view: 0,
                            kind: VoteKind::Ratify,
                        },
                        Some(&msg),
                        &mut sink,
                    )
                    .unwrap()
            };
            votes.push(v);
        }
        FinalityCert { payload, votes }
    }

    #[test]
    fn checkpoint_whose_roster_disagrees_with_its_stated_thresholds_is_refused() {
        use crate::puncture::MemDurableStore;

        let mut store = MemDurableStore::<CommitKey>::new();
        let inst = [0x41; 32];
        let (mut voters, roster) = mk_cluster(inst, 1, 10, &mut store);
        let honest = ConsensusState::new(roster, ChainDigest::genesis()).unwrap();

        let stmt = Statement::Confirmed { tx_id: [0x07; 32] };
        let mut blocks = BlockLengthTree::empty();
        blocks.append(BlockEntry {
            height: 0,
            statements: vec![stmt.clone()],
            handover_roster_digest: None,
        });
        let digest = ChainDigest::of(&blocks, &KeyTriedDict::empty(), None);
        let lone = mk_cert(&mut voters, &mut store, inst, 1, 1, ChainDigest::genesis(), digest, &[0]);
        let receipt = SelfContainedReceipt {
            handovers: Vec::new(),
            receipt: StatementReceipt::ByLatestCert {
                cert: lone,
                block: blocks.get(0).unwrap().clone(),
                block_proof: blocks.prove(0).unwrap(),
            },
        };
        assert_eq!(
            HandoverVerifier::verify_self_contained(&honest, ThresholdRule::Quorum, &receipt, &stmt),
            Err(WitnessError::InsufficientQuorum { got: 1, need: 3 })
        );

        // The tuple still states `(n, q, f) = (4, 3, 1)`, but the roster that certificates are
        // counted against says `q = 1`: one signature must not become a quorum.
        let mut lowered = honest.clone();
        lowered.roster.q = 1;
        assert_eq!(
            HandoverVerifier::verify_self_contained(&lowered, ThresholdRule::Quorum, &receipt, &stmt),
            Err(WitnessError::HandoverCheckpointMismatch)
        );
        // Member lookup is a binary search over the roster, so its order is part of the tuple too.
        let mut reordered = honest.clone();
        reordered.roster.validators.swap(0, 3);
        assert_eq!(
            HandoverVerifier::from_checkpoint(reordered, ThresholdRule::Quorum).err(),
            Some(WitnessError::HandoverCheckpointMismatch)
        );
        assert!(HandoverVerifier::from_checkpoint(honest, ThresholdRule::Quorum).is_ok());
    }

    #[test]
    fn descriptor_binds_threshold_rules_and_v2_rejects_retired_direct_cert() {
        use crate::puncture::{MemDurableStore, derive_cut_verify_key};
        use fips204::ml_dsa_65;
        use fips204::traits::{KeyGen, Signer};

        let mut store = MemDurableStore::<CommitKey>::new();
        let p1_id = [0x21; 32];
        let r1_id = [0x31; 32];
        let (mut p1_e1, p1_r1) = mk_cluster(p1_id, 1, 10, &mut store);
        let (_p1_e2, p1_r2) = mk_cluster(p1_id, 2, 20, &mut store);
        let (_r1_e1, r1_r1) = mk_cluster(r1_id, 1, 30, &mut store);

        let owner_seed = [0x99; 32];
        let (_, sk) = ml_dsa_65::KG::keygen_from_seed(&owner_seed);
        let mut checkpoints = BTreeMap::new();
        checkpoints.insert(p1_id, ConsensusState::new(p1_r1.clone(), ChainDigest::genesis()).unwrap());
        checkpoints.insert(r1_id, ConsensusState::new(r1_r1, ChainDigest::genesis()).unwrap());
        let mut threshold_rules = BTreeMap::new();
        threshold_rules.insert(p1_id, ThresholdRule::Supermajority { num: 4, den: 5 });
        threshold_rules.insert(r1_id, ThresholdRule::Quorum);

        let mut desc = Descriptor {
            participants: vec![ParticipantLeg {
                instance: p1_id,
                object_id: keccak256(&[b"obj-1"]),
                version: 0,
                max_lock_height: 5,
                owner_vk: derive_cut_verify_key(&owner_seed),
                commit_effect_digest: keccak256(&[b"eff-1"]),
            }],
            arbiters: vec![r1_id],
            r1_deadline_height: 3,
            checkpoints,
            threshold_rules,
            owner_signatures: Vec::new(),
        };
        let tx_id = desc.tx_id();
        desc.owner_signatures = vec![
            sk.try_sign_with_seed(&[0; 32], &tx_id, OWNER_DESCRIPTOR_CTX)
                .unwrap()
                .to_vec(),
        ];
        assert_eq!(desc.validate(), Ok(tx_id));

        // Tampering with threshold_rules MUST invalidate owner signature!
        let mut tampered = desc.clone();
        tampered.threshold_rules.insert(p1_id, ThresholdRule::Quorum);
        assert_eq!(tampered.validate(), Err(WitnessError::InvalidDescriptor));

        // Duplicate participant instance MUST be rejected!
        let mut dup_part = desc.clone();
        dup_part.participants.push(desc.participants[0].clone());
        dup_part.owner_signatures.push(desc.owner_signatures[0].clone());
        assert_eq!(dup_part.validate(), Err(WitnessError::InvalidDescriptor));

        // Test (V1)-(V2): epoch 1 certifies block 0, then hands over at block 1 to epoch 2.
        let mut blocks = BlockLengthTree::empty();
        let stmt0 = Statement::Confirmed { tx_id };
        let b0 = BlockEntry {
            height: 0,
            statements: vec![stmt0.clone()],
            handover_roster_digest: None,
        };
        blocks.append(b0.clone());
        let d0 = ChainDigest {
            block_tree_root: blocks.root(),
            block_count: blocks.len(),
            state_dict_root: KeyTriedDict::empty().root(),
            handover_roster_digest: None,
        };
        let cert_e1_direct = mk_cert(
            &mut p1_e1,
            &mut store,
            p1_id,
            1,
            1,
            ChainDigest::genesis(),
            d0,
            &[0, 1, 2],
        );

        let next_dig = p1_r2.digest();
        let b1 = BlockEntry {
            height: 1,
            statements: vec![Statement::Handover {
                next_epoch: 2,
                next_roster_digest: next_dig,
            }],
            handover_roster_digest: Some(next_dig),
        };
        blocks.append(b1.clone());
        let h1 = ChainDigest {
            block_tree_root: blocks.root(),
            block_count: blocks.len(),
            state_dict_root: KeyTriedDict::empty().root(),
            handover_roster_digest: Some(next_dig),
        };
        let hnd_cert = mk_cert(
            &mut p1_e1,
            &mut store,
            p1_id,
            1,
            2,
            ChainDigest::genesis(),
            h1,
            &[0, 1, 2],
        );

        let mut verifier = HandoverVerifier::from_checkpoint(
            ConsensusState::new(p1_r1, ChainDigest::genesis()).unwrap(),
            ThresholdRule::Quorum,
        )
        .unwrap();
        verifier
            .record_handover(
                hnd_cert,
                b1,
                blocks.prove(1).unwrap(),
                NextRosterSpec {
                    validators: p1_r2.validators,
                    stated_n: 4,
                    q: 3,
                    f: 1,
                    c: 0,
                },
            )
            .unwrap();

        // Direct certificate from retired epoch 1 is REJECTED by (V2)!
        let direct_receipt = StatementReceipt::ByLatestCert {
            cert: cert_e1_direct,
            block: b0.clone(),
            block_proof: blocks.prove(0).unwrap(),
        };
        assert_eq!(
            verifier.verify_statement(&direct_receipt, &stmt0),
            Err(WitnessError::RetiredEpochDirectCertRejected)
        );
        // Boundary Merkle path into recorded H_1 is ACCEPTED by (V2)!
        let boundary_receipt = StatementReceipt::ByBoundaryPath {
            recorded_step_index: 0,
            block: b0,
            block_proof: blocks.prove(0).unwrap(),
        };
        assert_eq!(verifier.verify_statement(&boundary_receipt, &stmt0), Ok(0));
    }

    #[test]
    fn full_atomic_commit_lock_confirm_endorse_apply_and_unconfirmed_guard() {
        use crate::puncture::{MemDurableStore, derive_cut_verify_key};
        use fips204::ml_dsa_65;
        use fips204::traits::{KeyGen, Signer};

        let mut store = MemDurableStore::<CommitKey>::new();
        let p1_id = [0x41; 32];
        let p2_id = [0x42; 32];
        let r1_id = [0x51; 32];
        let r2_id = [0x52; 32];
        let (mut p1_v, p1_r) = mk_cluster(p1_id, 1, 10, &mut store);
        let (mut p2_v, p2_r) = mk_cluster(p2_id, 1, 20, &mut store);
        let (mut r1_v, r1_r) = mk_cluster(r1_id, 1, 30, &mut store);
        let (mut r2_v, r2_r) = mk_cluster(r2_id, 1, 40, &mut store);

        let s1 = [0xB1; 32];
        let s2 = [0xB2; 32];
        let (_, sk1) = ml_dsa_65::KG::keygen_from_seed(&s1);
        let (_, sk2) = ml_dsa_65::KG::keygen_from_seed(&s2);

        let mut checkpoints = BTreeMap::new();
        checkpoints.insert(p1_id, ConsensusState::new(p1_r, ChainDigest::genesis()).unwrap());
        checkpoints.insert(p2_id, ConsensusState::new(p2_r, ChainDigest::genesis()).unwrap());
        checkpoints.insert(r1_id, ConsensusState::new(r1_r, ChainDigest::genesis()).unwrap());
        checkpoints.insert(r2_id, ConsensusState::new(r2_r, ChainDigest::genesis()).unwrap());
        let mut rules = BTreeMap::new();
        for id in [p1_id, p2_id, r1_id, r2_id] {
            rules.insert(id, ThresholdRule::Quorum);
        }

        let obj1 = keccak256(&[b"x1"]);
        let obj2 = keccak256(&[b"x2"]);
        let eff1 = keccak256(&[b"eff1"]);
        let eff2 = keccak256(&[b"eff2"]);
        let mut desc = Descriptor {
            participants: vec![
                ParticipantLeg {
                    instance: p1_id,
                    object_id: obj1,
                    version: 0,
                    max_lock_height: 10,
                    owner_vk: derive_cut_verify_key(&s1),
                    commit_effect_digest: eff1,
                },
                ParticipantLeg {
                    instance: p2_id,
                    object_id: obj2,
                    version: 0,
                    max_lock_height: 10,
                    owner_vk: derive_cut_verify_key(&s2),
                    commit_effect_digest: eff2,
                },
            ],
            arbiters: vec![r1_id, r2_id],
            r1_deadline_height: 2,
            checkpoints,
            threshold_rules: rules,
            owner_signatures: Vec::new(),
        };
        let tx_id = desc.tx_id();
        desc.owner_signatures = vec![
            sk1.try_sign_with_seed(&[0; 32], &tx_id, OWNER_DESCRIPTOR_CTX)
                .unwrap()
                .to_vec(),
            sk2.try_sign_with_seed(&[0; 32], &tx_id, OWNER_DESCRIPTOR_CTX)
                .unwrap()
                .to_vec(),
        ];

        let mut p1 = ParticipantEngine::new(p1_id, true);
        p1.register_object(obj1, 0);
        let mut p2 = ParticipantEngine::new(p2_id, true);
        p2.register_object(obj2, 0);
        let mut r1 = ArbiterEngine::new(r1_id, true);
        let mut r2 = ArbiterEngine::new(r2_id, true);

        // Step 1: Lock both participants.
        p1.lock(&desc).unwrap();
        p2.lock(&desc).unwrap();

        let make_receipt = |voters: &mut [crate::puncture::EpochVoter],
                            store: &mut MemDurableStore<CommitKey>,
                            inst: InstanceId,
                            vh: u32,
                            blocks: &BlockLengthTree,
                            dict: &KeyTriedDict,
                            blk_idx: u64| {
            let d = ChainDigest {
                block_tree_root: blocks.root(),
                block_count: blocks.len(),
                state_dict_root: dict.root(),
                handover_roster_digest: None,
            };
            let cert = mk_cert(voters, store, inst, 1, vh, ChainDigest::genesis(), d, &[0, 1, 2]);
            SelfContainedReceipt {
                handovers: Vec::new(),
                receipt: StatementReceipt::ByLatestCert {
                    cert,
                    block: blocks.get(blk_idx).unwrap().clone(),
                    block_proof: blocks.prove(blk_idx).unwrap(),
                },
            }
        };

        let mut locks = BTreeMap::new();
        locks.insert(p1_id, make_receipt(&mut p1_v, &mut store, p1_id, 1, &p1.blocks, &p1.state_dict, 0));
        locks.insert(p2_id, make_receipt(&mut p2_v, &mut store, p2_id, 1, &p2.blocks, &p2.state_dict, 0));

        // Step 2: Confirm both participants.
        p1.confirm(&desc, &locks).unwrap();
        p2.confirm(&desc, &locks).unwrap();
        let mut confs = BTreeMap::new();
        confs.insert(p1_id, make_receipt(&mut p1_v, &mut store, p1_id, 2, &p1.blocks, &p1.state_dict, 1));
        confs.insert(p2_id, make_receipt(&mut p2_v, &mut store, p2_id, 2, &p2.blocks, &p2.state_dict, 1));

        // R1 cannot Fail before deadline d = 2.
        assert!(matches!(
            r1.r1_fail(&desc),
            Err(WitnessError::DeadlineNotReached { current: 0, deadline: 2 })
        ));
        // Step 3: R1 commits at height 0 < 2, R2 endorses Commit with Theta.
        r1.r1_commit(&desc, &confs).unwrap();
        assert_eq!(r1.r1_commit(&desc, &confs), Err(WitnessError::AlreadyDecided));
        let r1_rec = make_receipt(&mut r1_v, &mut store, r1_id, 1, &r1.blocks, &r1.state_dict, 0);
        r2.endorse(&desc, Outcome::Commit, &[ArbiterSlotEvidence::Certified(r1_rec.clone())], Some(&confs))
            .unwrap();
        let r2_rec = make_receipt(&mut r2_v, &mut store, r2_id, 1, &r2.blocks, &r2.state_dict, 0);

        let phi = vec![
            ArbiterSlotEvidence::Certified(r1_rec),
            ArbiterSlotEvidence::Certified(r2_rec),
        ];

        // Verify unconfirmed Commit guard: a freshly locked-only participant MUST reject Apply(Commit)!
        let mut p1_unconf = ParticipantEngine::new(p1_id, true);
        p1_unconf.register_object(obj1, 0);
        p1_unconf.lock(&desc).unwrap();
        assert_eq!(
            p1_unconf.apply(&desc, Outcome::Commit, &phi),
            Err(WitnessError::UnconfirmedCommit)
        );

        // Confirmed participants apply Commit cleanly and bump version + apply effect!
        assert_eq!(
            p1.apply(&desc, Outcome::Commit, &phi),
            Ok(Statement::Applied { tx_id, outcome: Outcome::Commit })
        );
        assert_eq!(
            p2.apply(&desc, Outcome::Commit, &phi),
            Ok(Statement::Applied { tx_id, outcome: Outcome::Commit })
        );
        assert_eq!(p1.objects[&obj1].version, 1);
        assert_eq!(p1.objects[&obj1].last_applied_effect, Some(eff1));
        assert_eq!(p2.objects[&obj2].last_applied_effect, Some(eff2));
    }
}
