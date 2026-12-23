//! Minimal four-operation sovereign witness engine (`Seal`, `Cut`, `Lane`, `Release`),
//! Rule P position-bound puncturable GGM + WOTS+C epoch votes, sequential multi-epoch
//! handover verification `(V1)`–`(V2)` with Rule W convicted-arbiter wildcards, and the
//! 9-case non-re-executing cross-epoch accountability auditor.
#![forbid(unsafe_code)]

pub mod audit;
pub mod authority;
pub mod commit;
pub mod puncture;

use sha3::{
    Digest, Keccak256, Shake256, TurboShake256, TurboShake256Core,
    digest::{ExtendableOutput, Update, XofReader, core_api::CoreWrapper},
};

/// 32-byte cryptographic digest.
pub type Hash = [u8; 32];

/// Numeric identifier of a validator within an epoch roster.
pub type MemberId = u32;

/// Unique 32-byte identifier of a witness authority / consensus instance.
pub type InstanceId = [u8; 32];

/// Unique 32-byte identifier of a proof-checked ledger cell.
pub type CellId = [u8; 32];

/// Compute `Keccak-256` over the concatenation of byte slices.
/// Callers must include unambiguous domain tags and fixed-width length framing.
pub fn keccak256(parts: &[&[u8]]) -> Hash {
    let mut hasher = Keccak256::default();
    for part in parts {
        Digest::update(&mut hasher, part);
    }
    hasher.finalize().into()
}

/// Squeeze `out.len()` bytes from `SHAKE256` over the concatenation of byte slices.
pub fn shake256(parts: &[&[u8]], out: &mut [u8]) {
    let mut hasher = Shake256::default();
    for part in parts {
        Update::update(&mut hasher, part);
    }
    hasher.finalize_xof().read(out);
}

/// Squeeze `out.len()` bytes from 12-round `TurboSHAKE256` (domain separator `0x1F`)
/// over the concatenation of byte slices.
pub fn turboshake256(parts: &[&[u8]], out: &mut [u8]) {
    let mut hasher: TurboShake256 = CoreWrapper::from_core(TurboShake256Core::new(0x1f));
    for part in parts {
        Update::update(&mut hasher, part);
    }
    hasher.finalize_xof().read(out);
}

/// Convenience wrapper squeezing 32 bytes from `TurboSHAKE256`.
pub fn turboshake256_hash(parts: &[&[u8]]) -> Hash {
    let mut out = [0u8; 32];
    turboshake256(parts, &mut out);
    out
}

/// Consume a fixed-width `N`-byte array from the front of `input`.
/// On underflow, `input` is left unchanged and `None` is returned.
pub fn take<const N: usize>(input: &mut &[u8]) -> Option<[u8; N]> {
    let (chunk, rest) = input.split_first_chunk()?;
    *input = rest;
    Some(*chunk)
}

/// Unified error type across the `pqois-witness` engine.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WitnessError {
    /// Requested GGM tree prefix or leaf was already punctured.
    Punctured,
    /// Durable persistence failed before signature emission (Rule P).
    DurableIo(String),
    /// Cryptographic signature or seed preimage failed verification.
    InvalidSignature,
    /// WOTS+C fixed-sum checksum mismatch.
    InvalidChecksum,
    /// Wire encoding was truncated, had trailing bytes, or malformed tags.
    InvalidEncoding,
    /// Epoch vote layout dimensions overflowed or were zero.
    InvalidEpochLayout,
    /// Operation attempted after `close_epoch` retired the epoch.
    EpochAlreadyClosed,
    /// Attempted to ratify a non-extending height or conflicting digest in one epoch.
    MonotonicityViolation,
    /// Boundary digest carried by message did not match epoch's starting boundary.
    BoundaryMismatch,
    /// Roster contained duplicate member IDs, vote roots, or cut public keys.
    DuplicateValidatorKey,
    /// Roster failed crash-on-top inequality `n >= 3f + 2c + 1` or `2q - n >= f + 1`.
    InvalidRosterThresholds,
    /// Certificate had fewer than `kappa` valid distinct signers.
    InsufficientQuorum { got: usize, need: usize },
    /// Single-writer `Seal` already admitted a different digest for `(cell, seq)`.
    ConflictingSealAdmission,
    /// `TurnSys` transition omitted one or more requests from a forced-inclusion `SignedCut`.
    UnconsumedCutRequest,
    /// Seat asked to sign a `Cut` naming a payload it does not hold, or to take custody of a
    /// payload no request in the cut names.
    CustodyMismatch,
    /// `Lane` absence certificate requested before `deadline_height` was decided.
    DeadlineNotReached { current: u64, deadline: u64 },
    /// `Lane` absence certificate refused because `(cell, seq)` was already admitted.
    AdmissionAlreadyPresent,
    /// Threshold `Release` share requested before local durable ratification and `FinalityCert`.
    ShareNotRatified,
    /// Key-addressed bit-path trie proof failed root verification.
    DictionaryProofInvalid,
    /// Block Merkle index exceeded the digest's committed `block_count` (`position_must_be_checked`).
    BlockIndexOutOfRange { index: u64, block_count: u64 },
    /// Verification attempted from a state other than `F`'s exact full checkpoint tuple.
    HandoverCheckpointMismatch,
    /// Retired epoch certificate rejected because boundary `H_e` is already recorded (`(V2)`).
    RetiredEpochDirectCertRejected,
    /// Transaction descriptor `F` failed structural validation or owner signature checks.
    InvalidDescriptor,
    /// Participant lock guard failed (wrong version, already locked, or `height >= max_lock_height`).
    InvalidLockGuard,
    /// Attempted `Apply(..., Commit, ...)` on an unconfirmed local lock.
    UnconfirmedCommit,
    /// Missing or invalid `Locked` / `Confirmed` receipts from one or more participants.
    MissingParticipantReceipts,
    /// Missing or invalid outcome receipt (and no valid Rule W conviction) for an arbiter.
    MissingArbiterOutcome,
    /// Arbiter already recorded an outcome for this transaction.
    AlreadyDecided,
    /// Rule W conviction failed self-contained verification from `F`'s checkpoint.
    InvalidConviction,
    /// `(m, l, s)` triple violated `l > m / 2` or `s >= 2(m - l) + 1`.
    InvalidMlsParameters,
    /// Auditor input did not exhibit two incompatible accepted statements from one checkpoint.
    AuditPreconditionFailed,
    /// Votes did not constitute equivocation at the same position on distinct digests.
    NotEquivocation,
}

/// Domain-separated leaf hash for binary Keccak Merkle trees.
pub fn merkle_leaf(data: &[u8]) -> Hash {
    keccak256(&[b"pqois/v1/merkle-leaf", data])
}

fn merkle_node(left: &Hash, right: &Hash) -> Hash {
    keccak256(&[b"pqois/v1/merkle-node", left, right])
}

/// Inclusion path in a binary [`MerkleTree`] with odd-tail duplication.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MerklePath {
    pub index: u32,
    pub siblings: Vec<Hash>,
}

impl MerklePath {
    /// Expected number of sibling levels for a tree of `count` leaves.
    pub fn expected_depth(mut count: u32) -> usize {
        let mut depth = 0usize;
        while count > 1 {
            count = count.div_ceil(2);
            depth += 1;
        }
        depth
    }

    /// Verify that `prehashed_leaf` at `self.index` folds to `root` in a tree of `count` leaves.
    /// Enforces `self.index < count` and exact sibling path depth so out-of-range or padded paths fail.
    pub fn verify(&self, root: &Hash, count: u32, prehashed_leaf: Hash) -> bool {
        if count == 0 || self.index >= count || self.siblings.len() != Self::expected_depth(count) {
            return false;
        }
        let mut idx = self.index;
        let mut width = count;
        let mut acc = prehashed_leaf;
        for sib in &self.siblings {
            // If `idx` is an unpaired even tail node, its sibling in the tree MUST equal `acc`.
            if (idx & 1) == 0 && idx + 1 >= width && sib != &acc {
                return false;
            }
            acc = if (idx & 1) == 0 {
                merkle_node(&acc, sib)
            } else {
                merkle_node(sib, &acc)
            };
            idx >>= 1;
            width = width.div_ceil(2);
        }
        &acc == root
    }

    pub fn encode(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.index.to_le_bytes());
        out.extend_from_slice(&(self.siblings.len() as u32).to_le_bytes());
        for sib in &self.siblings {
            out.extend_from_slice(sib);
        }
    }

    pub fn decode(input: &mut &[u8]) -> Option<Self> {
        let index = u32::from_le_bytes(take(input)?);
        let len = u32::from_le_bytes(take(input)?) as usize;
        if len > 32 {
            return None;
        }
        let mut siblings = Vec::with_capacity(len);
        for _ in 0..len {
            siblings.push(take(input)?);
        }
        Some(Self { index, siblings })
    }
}

/// Binary Keccak Merkle tree over prehashed 32-byte leaves.
#[derive(Clone, Debug)]
pub struct MerkleTree {
    levels: Vec<Vec<Hash>>,
}

impl MerkleTree {
    pub fn new(leaves: Vec<Hash>) -> Option<Self> {
        if leaves.is_empty() || leaves.len() > u32::MAX as usize {
            return None;
        }
        let mut levels = vec![leaves];
        while levels.last()?.len() > 1 {
            let prev = levels.last()?;
            let next = prev
                .chunks(2)
                .map(|pair| merkle_node(&pair[0], pair.get(1).unwrap_or(&pair[0])))
                .collect();
            levels.push(next);
        }
        Some(Self { levels })
    }

    pub fn count(&self) -> u32 {
        self.levels[0].len() as u32
    }

    pub fn root(&self) -> Hash {
        self.levels.last().expect("non-empty levels")[0]
    }

    pub fn path(&self, index: u32) -> Option<MerklePath> {
        let mut idx = index as usize;
        self.levels[0].get(idx)?;
        let siblings = self.levels[..self.levels.len() - 1]
            .iter()
            .map(|level| {
                let sib = *level.get(idx ^ 1).unwrap_or(&level[idx]);
                idx >>= 1;
                sib
            })
            .collect();
        Some(MerklePath { index, siblings })
    }
}
