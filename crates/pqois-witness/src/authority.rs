//! The four sovereign witness operations (`Seal`, `Cut`, `Lane`, `Release`), counted-key
//! crash-on-top rosters (`n >= 3f + 2c + 1`), and `kappa`-quorum `FinalityCert` assembly.

use crate::commit::{BlockEntry, BlockLengthTree, KeyTriedDict, Statement};
use crate::puncture::{
    DoubleSignEvidence, DurableSink, EpochVote, EpochVoteRecord, EpochVoter,
    VoteKind, VotePosition,
};
use crate::{CellId, Hash, InstanceId, MemberId, MerklePath, MerkleTree, WitnessError, keccak256, shake256};
use std::collections::{BTreeMap, BTreeSet};
use zeroize::Zeroizing;

pub const CUT_SIG_CONTEXT: &[u8] = b"pqois/v1/cut-checkpoint";

/// Admissible threshold rule `kappa(e)` satisfying `q(e) <= kappa(e) <= n(e)` on every valid roster.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ThresholdRule {
    /// Standard roster quorum `q(e) = n(e) - f(e) - c(e)`.
    Quorum,
    /// Supermajority fraction `ceil(n(e) * num / den)`, clamped into `[q(e), n(e)]`.
    Supermajority { num: u32, den: u32 },
}

impl ThresholdRule {
    pub fn evaluate(self, roster: &Roster) -> usize {
        match self {
            Self::Quorum => roster.q,
            Self::Supermajority { num, den } => {
                if den == 0 {
                    return roster.n;
                }
                let raw = (roster.n as u128 * u128::from(num)).div_ceil(u128::from(den));
                (raw.min(roster.n as u128) as usize).max(roster.q)
            }
        }
    }
}

/// Validated epoch roster with strictly counted distinct validator keys
/// (`stated_size_must_be_counted` / Result 1) and crash-on-top quorum bounds
/// (`n >= 3f + 2c + 1`, `q <= n - f - c`, `2q - n >= f + 1`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Roster {
    pub instance_id: InstanceId,
    pub epoch: u64,
    pub validators: Vec<EpochVoteRecord>,
    pub n: usize,
    pub q: usize,
    pub f: usize,
    pub c: usize,
}

impl Roster {
    /// Crash-on-top sizing `n >= 3f + 2c + 1`, a quorum that `f` Byzantine plus `c` crashed
    /// members cannot block (`q <= n - f - c`), and quorum intersection `2q - n >= f + 1`.
    ///
    /// Every admissible threshold `kappa` lies in `[q, n]`, so any two `kappa`-certificates
    /// over one roster share at least `2*kappa - n >= 2q - n >= f + 1` signers.
    pub fn thresholds_hold(n: usize, q: usize, f: usize, c: usize) -> bool {
        let Some(min_n) = 3usize
            .checked_mul(f)
            .and_then(|v| v.checked_add(2usize.checked_mul(c)?))
            .and_then(|v| v.checked_add(1))
        else {
            return false;
        };
        let (Some(blocked), Some(two_q), Some(need)) = (
            q.checked_add(f).and_then(|v| v.checked_add(c)),
            q.checked_mul(2),
            n.checked_add(f).and_then(|v| v.checked_add(1)),
        ) else {
            return false;
        };
        n >= min_n && blocked <= n && two_q >= need
    }

    pub fn new(
        mut validators: Vec<EpochVoteRecord>,
        stated_n: usize,
        q: usize,
        f: usize,
        c: usize,
    ) -> Result<Self, WitnessError> {
        if validators.is_empty()
            || validators.len() != stated_n
            || !Self::thresholds_hold(stated_n, q, f, c)
        {
            return Err(WitnessError::InvalidRosterThresholds);
        }

        let instance_id = validators[0].layout.instance_id;
        let epoch = validators[0].layout.epoch;
        validators.sort_by_key(|v| v.member);

        let mut seen_members = BTreeSet::new();
        let mut seen_roots = BTreeSet::new();
        let mut seen_cut_keys = BTreeSet::new();
        for v in &validators {
            if v.layout.instance_id != instance_id || v.layout.epoch != epoch || !v.layout.valid() {
                return Err(WitnessError::InvalidEpochLayout);
            }
            if !seen_members.insert(v.member)
                || !seen_roots.insert(v.vote_merkle_root)
                || !seen_cut_keys.insert(*v.cut_verify_key.as_bytes())
            {
                return Err(WitnessError::DuplicateValidatorKey);
            }
        }

        Ok(Self {
            instance_id,
            epoch,
            validators,
            n: stated_n,
            q,
            f,
            c,
        })
    }

    pub fn validator(&self, member: MemberId) -> Option<&EpochVoteRecord> {
        self.validators
            .binary_search_by_key(&member, |v| v.member)
            .ok()
            .map(|idx| &self.validators[idx])
    }

    /// Minimum common signers shared by any two threshold-`kappa` certificates (`2*kappa - n`).
    pub fn overlap(&self, kappa: usize) -> usize {
        (2 * kappa).saturating_sub(self.n)
    }

    pub fn digest(&self) -> Hash {
        let mut buf = Vec::new();
        buf.extend_from_slice(&self.instance_id);
        buf.extend_from_slice(&self.epoch.to_le_bytes());
        buf.extend_from_slice(&(self.n as u64).to_le_bytes());
        buf.extend_from_slice(&(self.q as u64).to_le_bytes());
        buf.extend_from_slice(&(self.f as u64).to_le_bytes());
        buf.extend_from_slice(&(self.c as u64).to_le_bytes());
        for v in &self.validators {
            buf.extend_from_slice(&v.digest());
        }
        keccak256(&[b"pqois/v1/roster", &buf])
    }
}

/// Specification of a successor epoch roster carried inside an epoch-closing handover block.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NextRosterSpec {
    pub validators: Vec<EpochVoteRecord>,
    pub stated_n: usize,
    pub q: usize,
    pub f: usize,
    pub c: usize,
}

impl NextRosterSpec {
    pub fn validate(&self, expected_instance: InstanceId, expected_epoch: u64) -> Result<Roster, WitnessError> {
        let roster = Roster::new(
            self.validators.clone(),
            self.stated_n,
            self.q,
            self.f,
            self.c,
        )?;
        if roster.instance_id != expected_instance || roster.epoch != expected_epoch {
            return Err(WitnessError::InvalidRosterThresholds);
        }
        Ok(roster)
    }
}

/// Commitment to an instance's chain prefix `chain(D)`, its block count (height),
/// its key-addressed permanent state dictionary root, and any closing handover roster digest.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ChainDigest {
    pub block_tree_root: Hash,
    pub block_count: u64,
    pub state_dict_root: Hash,
    pub handover_roster_digest: Option<Hash>,
}

impl ChainDigest {
    pub fn genesis() -> Self {
        Self::of(&BlockLengthTree::empty(), &KeyTriedDict::empty(), None)
    }

    /// Digest committing to `blocks`, its length, and `state_dict`.
    pub fn of(blocks: &BlockLengthTree, state_dict: &KeyTriedDict, handover: Option<Hash>) -> Self {
        Self {
            block_tree_root: blocks.root(),
            block_count: blocks.len(),
            state_dict_root: state_dict.root(),
            handover_roster_digest: handover,
        }
    }

    pub fn hash(&self) -> Hash {
        let (flag, hnd) = match self.handover_roster_digest {
            Some(d) => (1u8, d),
            None => (0u8, [0u8; 32]),
        };
        keccak256(&[
            b"pqois/v1/chain-digest",
            &self.block_tree_root,
            &self.block_count.to_le_bytes(),
            &self.state_dict_root,
            &[flag],
            &hnd,
        ])
    }
}

/// Statement signed by post-decision `Ratify` (or `Handover`) votes: `<X, e, h, H, D>`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FinalityPayload {
    pub instance_id: InstanceId,
    pub epoch: u64,
    pub vote_height: u32,
    pub prev_boundary: ChainDigest,
    pub chain_digest: ChainDigest,
}

impl FinalityPayload {
    /// The one vote position that may sign this payload: the epoch-closing `Handover` leaf
    /// when the digest names a successor roster (Rule P3), else `Ratify` at `vote_height`.
    pub fn vote_position(&self) -> VotePosition {
        if self.chain_digest.handover_roster_digest.is_some() {
            VotePosition::HANDOVER
        } else {
            VotePosition {
                height: self.vote_height,
                view: 0,
                kind: VoteKind::Ratify,
            }
        }
    }

    pub fn signing_digest(&self) -> Hash {
        keccak256(&[
            b"pqois/v1/finality-payload",
            &self.instance_id,
            &self.epoch.to_le_bytes(),
            &self.vote_height.to_le_bytes(),
            &self.prev_boundary.hash(),
            &self.chain_digest.hash(),
        ])
    }
}

/// Threshold-`kappa` finality certificate over a [`FinalityPayload`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FinalityCert {
    pub payload: FinalityPayload,
    pub votes: Vec<EpochVote>,
}

impl FinalityCert {
    /// Verify `>= kappa` distinct valid roster signers on `self.payload`, enforcing Rule F4
    /// (`chain_digest.block_count > prev_boundary.block_count`).
    pub fn verify(&self, roster: &Roster, kappa: usize) -> Result<BTreeSet<MemberId>, WitnessError> {
        if roster.instance_id != self.payload.instance_id
            || roster.epoch != self.payload.epoch
            || kappa < roster.q
            || kappa > roster.n
        {
            return Err(WitnessError::InvalidRosterThresholds);
        }
        if self.payload.chain_digest.block_count <= self.payload.prev_boundary.block_count {
            return Err(WitnessError::MonotonicityViolation);
        }
        let target_digest = self.payload.signing_digest();
        let expected_position = self.payload.vote_position();
        let mut signers = BTreeSet::new();
        for vote in &self.votes {
            if vote.position != expected_position {
                return Err(WitnessError::InvalidSignature);
            }
            let rec = roster
                .validator(vote.member)
                .ok_or(WitnessError::InvalidSignature)?;
            let signed = rec.verify_vote(vote)?;
            if signed != Some(target_digest) {
                return Err(WitnessError::InvalidSignature);
            }
            if !signers.insert(vote.member) {
                return Err(WitnessError::DuplicateValidatorKey);
            }
        }
        if signers.len() < kappa {
            return Err(WitnessError::InsufficientQuorum {
                got: signers.len(),
                need: kappa,
            });
        }
        Ok(signers)
    }
}

// ---------------------------------------------------------------------------
// Operation 1: Seal (Single-Writer Consistent Broadcast)
// ---------------------------------------------------------------------------

/// Tag `(cell, seq)` of a single-writer proof-checked cell turn or input batch.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SealTag {
    pub cell: CellId,
    pub seq: u64,
}

impl SealTag {
    pub fn dict_key(&self) -> Hash {
        keccak256(&[b"pqois/v1/dict/seal", &self.cell, &self.seq.to_le_bytes()])
    }
}

const DICT_VAL_SEALED_PREFIX: u8 = 0x01;
const DICT_VAL_LANE_CLOSED: u8 = 0x02;

pub fn encode_sealed_value(admitted_digest: &Hash, height: u64) -> Vec<u8> {
    let mut out = Vec::with_capacity(1 + 32 + 8);
    out.push(DICT_VAL_SEALED_PREFIX);
    out.extend_from_slice(admitted_digest);
    out.extend_from_slice(&height.to_le_bytes());
    out
}

pub fn encode_lane_closed_value(deadline_height: u64, closed_at_height: u64) -> Vec<u8> {
    let mut out = Vec::with_capacity(1 + 8 + 8);
    out.push(DICT_VAL_LANE_CLOSED);
    out.extend_from_slice(&deadline_height.to_le_bytes());
    out.extend_from_slice(&closed_at_height.to_le_bytes());
    out
}

/// Collector assembling `Ratify` votes at `(epoch, vote_height)` into `FinalityCert`s
/// while automatically extracting [`DoubleSignEvidence`] if any validator equivocates.
pub struct SealAggregator {
    roster: Roster,
    by_member: BTreeMap<(VotePosition, MemberId), (Hash, EpochVote)>,
    by_payload: BTreeMap<Hash, (FinalityPayload, Vec<EpochVote>)>,
}

impl SealAggregator {
    pub fn new(roster: Roster) -> Self {
        Self {
            roster,
            by_member: BTreeMap::new(),
            by_payload: BTreeMap::new(),
        }
    }

    /// Ingest a `Ratify` or `Handover` vote for `payload`.
    /// Returns `Err` on a bad signature or a vote at any position other than the one
    /// [`FinalityCert::verify`] accepts for `payload`, `Ok(Err(DoubleSignEvidence))` on
    /// equivocation at that position, or `Ok(Ok(Some(FinalityCert)))` once `kappa` votes accumulate.
    pub fn ingest(
        &mut self,
        payload: FinalityPayload,
        vote: EpochVote,
        kappa: usize,
    ) -> Result<Result<Option<FinalityCert>, DoubleSignEvidence>, WitnessError> {
        if payload.instance_id != self.roster.instance_id || payload.epoch != self.roster.epoch {
            return Err(WitnessError::InvalidRosterThresholds);
        }
        if vote.position != payload.vote_position() {
            return Err(WitnessError::InvalidSignature);
        }
        let rec = self
            .roster
            .validator(vote.member)
            .ok_or(WitnessError::InvalidSignature)?;
        let msg_digest = payload.signing_digest();
        if rec.verify_vote(&vote)? != Some(msg_digest) {
            return Err(WitnessError::InvalidSignature);
        }
        let slot_key = (vote.position, vote.member);
        if let Some((prev_digest, prev_vote)) = self.by_member.get(&slot_key) {
            if prev_digest != &msg_digest {
                let ev = DoubleSignEvidence {
                    vote_a: prev_vote.clone(),
                    vote_b: vote,
                };
                ev.verify(rec)?;
                return Ok(Err(ev));
            }
            return Ok(Ok(None));
        }
        self.by_member
            .insert(slot_key, (msg_digest, vote.clone()));
        let entry = self
            .by_payload
            .entry(msg_digest)
            .or_insert_with(|| (payload, Vec::new()));
        entry.1.push(vote);
        if entry.1.len() >= kappa {
            let cert = FinalityCert {
                payload: entry.0,
                votes: entry.1.clone(),
            };
            cert.verify(&self.roster, kappa)?;
            return Ok(Ok(Some(cert)));
        }
        Ok(Ok(None))
    }
}

// ---------------------------------------------------------------------------
// Operation 2: Cut (Forced-Inclusion Request Cut & Custody + TurnSys Check)
// ---------------------------------------------------------------------------

/// Forced-inclusion request submitted directly to the witness authority.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CutRequest {
    pub cell: CellId,
    pub request_id: Hash,
    pub payload_digest: Hash,
}

impl CutRequest {
    pub fn leaf_hash(&self) -> Hash {
        keccak256(&[
            b"pqois/v1/cut-request",
            &self.cell,
            &self.request_id,
            &self.payload_digest,
        ])
    }
}

/// Witness-certified forced-inclusion cut at `cut_height` signed under per-epoch ML-DSA-65 keys.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignedCut {
    pub instance_id: InstanceId,
    pub epoch: u64,
    pub cut_height: u64,
    pub requests: Vec<CutRequest>,
    pub requests_root: Hash,
    pub signatures: Vec<(MemberId, Vec<u8>)>,
}

impl SignedCut {
    pub fn compute_requests_root(requests: &[CutRequest]) -> Hash {
        if requests.is_empty() {
            return keccak256(&[b"pqois/v1/cut-empty"]);
        }
        let leaves: Vec<Hash> = requests.iter().map(CutRequest::leaf_hash).collect();
        MerkleTree::new(leaves).expect("non-empty").root()
    }

    pub fn signing_digest_for(
        instance_id: &InstanceId,
        epoch: u64,
        cut_height: u64,
        requests_root: &Hash,
        request_count: u32,
    ) -> Hash {
        keccak256(&[
            b"pqois/v1/signed-cut",
            instance_id,
            &epoch.to_le_bytes(),
            &cut_height.to_le_bytes(),
            requests_root,
            &request_count.to_le_bytes(),
        ])
    }

    pub fn signing_digest(&self) -> Hash {
        Self::signing_digest_for(
            &self.instance_id,
            self.epoch,
            self.cut_height,
            &self.requests_root,
            self.requests.len() as u32,
        )
    }

    pub fn verify(&self, roster: &Roster, kappa: usize) -> Result<(), WitnessError> {
        if self.instance_id != roster.instance_id
            || self.epoch != roster.epoch
            || kappa < roster.q
            || kappa > roster.n
        {
            return Err(WitnessError::InvalidRosterThresholds);
        }
        if Self::compute_requests_root(&self.requests) != self.requests_root {
            return Err(WitnessError::InvalidEncoding);
        }
        let digest = self.signing_digest();
        let mut seen = BTreeSet::new();
        for (member, sig) in &self.signatures {
            if !seen.insert(*member) {
                return Err(WitnessError::DuplicateValidatorKey);
            }
            let rec = roster
                .validator(*member)
                .ok_or(WitnessError::InvalidSignature)?;
            if !rec.cut_verify_key.verify(CUT_SIG_CONTEXT, &digest, sig) {
                return Err(WitnessError::InvalidSignature);
            }
        }
        if seen.len() < kappa {
            return Err(WitnessError::InsufficientQuorum {
                got: seen.len(),
                need: kappa,
            });
        }
        Ok(())
    }
}

/// Outcome recorded by a cell's total-step `TurnSys` transition for one cut request.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TurnRequestDisposition {
    /// Request executed and updated cell state.
    Consumed,
    /// Invalid/unauthorized request explicitly refused without changing cell state.
    Refused { reason_code: u32 },
}

/// Public record produced by a cell's `TurnSys` proof for a request in a [`SignedCut`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TurnCutOutcome {
    pub request_id: Hash,
    pub payload_digest: Hash,
    pub disposition: TurnRequestDisposition,
}

/// Verify that a cell's `TurnSys` transition for `cell` processed every request targeting
/// `cell` inside `cut` (converting censorship absence into an existential positive check).
///
/// Coverage is all this layer can judge. A request the turn `Refused` is covered but not
/// executed, so the refusals are returned as `(request_id, reason_code)` in cut order: whether
/// each reason is legitimate is for the cell's own rules, and a consumer that ignores the list
/// lets a turn censor by refusing.
pub fn verify_turn_consumed_cut(
    cell: &CellId,
    cut: &SignedCut,
    roster: &Roster,
    kappa: usize,
    turn_outcomes: &[TurnCutOutcome],
) -> Result<Vec<(Hash, u32)>, WitnessError> {
    cut.verify(roster, kappa)?;
    let expected: Vec<(&Hash, &Hash)> = cut
        .requests
        .iter()
        .filter(|r| &r.cell == cell)
        .map(|r| (&r.request_id, &r.payload_digest))
        .collect();
    if turn_outcomes.len() != expected.len() {
        return Err(WitnessError::UnconsumedCutRequest);
    }
    let mut refused = Vec::new();
    for ((req_id, payload_dig), out) in expected.into_iter().zip(turn_outcomes) {
        if &out.request_id != req_id || &out.payload_digest != payload_dig {
            return Err(WitnessError::UnconsumedCutRequest);
        }
        if let TurnRequestDisposition::Refused { reason_code } = out.disposition {
            refused.push((out.request_id, reason_code));
        }
    }
    Ok(refused)
}

// ---------------------------------------------------------------------------
// Operation 3: Lane (Post-Deadline Absence Certificate)
// ---------------------------------------------------------------------------

/// Certified absence proof (`LaneClosed(tag, deadline_h)`) attesting via quorum intersection
/// that no `Seal` admission occurred for `tag` before `deadline_height`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LaneClosedCert {
    pub tag: SealTag,
    pub deadline_height: u64,
    pub closed_at_height: u64,
    pub finality_cert: FinalityCert,
    pub dict_proof: Vec<Hash>,
    pub block_proof: Vec<Hash>,
    pub closing_block: BlockEntry,
}

impl LaneClosedCert {
    pub fn verify(&self, roster: &Roster, kappa: usize) -> Result<(), WitnessError> {
        self.finality_cert.verify(roster, kappa)?;
        let d = &self.finality_cert.payload.chain_digest;
        if self.closed_at_height < self.deadline_height || d.block_count <= self.closed_at_height {
            return Err(WitnessError::DeadlineNotReached {
                current: d.block_count,
                deadline: self.deadline_height,
            });
        }
        // 1. Verify permanent dictionary entry pins `tag` to `LaneClosed` (excluding any `Seal`).
        let expected_val = encode_lane_closed_value(self.deadline_height, self.closed_at_height);
        if !KeyTriedDict::verify_opening(
            &d.state_dict_root,
            &self.tag.dict_key(),
            &self.dict_proof,
            Some(&expected_val),
        ) {
            return Err(WitnessError::DictionaryProofInvalid);
        }
        // 2. Verify block at `closed_at_height < d.block_count` emitted `Statement::LaneClosed`.
        if !BlockLengthTree::verify_block_at(
            &d.block_tree_root,
            d.block_count,
            self.closed_at_height,
            &self.block_proof,
            &self.closing_block.hash(),
        ) {
            return Err(WitnessError::BlockIndexOutOfRange {
                index: self.closed_at_height,
                block_count: d.block_count,
            });
        }
        let expected_stmt = Statement::LaneClosed {
            cell: self.tag.cell,
            seq: self.tag.seq,
            deadline_height: self.deadline_height,
        };
        if !self.closing_block.statements.contains(&expected_stmt) {
            return Err(WitnessError::InvalidEncoding);
        }
        Ok(())
    }
}

// ---------------------------------------------------------------------------
// Operation 4: Release (Ratification-Gated Threshold Key Share Release)
// ---------------------------------------------------------------------------

/// Public commitment published by a witness seat for its per-slot threshold release shares.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SeatReleaseCommitment {
    pub member: MemberId,
    pub epoch: u64,
    pub tags: Vec<SealTag>,
    pub merkle_root: Hash,
}

/// Ratification-gated threshold key share released strictly after a seat's own `Ratify`
/// and a verified `kappa`-quorum `FinalityCert` on `(tag, ratified_digest)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReleaseShare {
    pub member: MemberId,
    pub epoch: u64,
    pub tag: SealTag,
    pub ratified_digest: Hash,
    pub share_bytes: [u8; 32],
    pub commitment_path: MerklePath,
}

fn derive_raw_release_share(
    release_master_seed: &[u8; 32],
    member: MemberId,
    epoch: u64,
    tag: SealTag,
) -> Zeroizing<[u8; 32]> {
    let mut out = Zeroizing::new([0u8; 32]);
    shake256(
        &[
            b"pqois/v1/release-share",
            release_master_seed,
            &member.to_le_bytes(),
            &epoch.to_le_bytes(),
            &tag.cell,
            &tag.seq.to_le_bytes(),
        ],
        &mut *out,
    );
    out
}

fn release_share_leaf(member: MemberId, epoch: u64, tag: SealTag, share: &[u8; 32]) -> Hash {
    let share_hash = keccak256(&[b"pqois/v1/release-share-hash", share]);
    keccak256(&[
        b"pqois/v1/release-leaf",
        &member.to_le_bytes(),
        &epoch.to_le_bytes(),
        &tag.cell,
        &tag.seq.to_le_bytes(),
        &share_hash,
    ])
}

impl SeatReleaseCommitment {
    pub fn verify_share(&self, release: &ReleaseShare) -> Result<(), WitnessError> {
        if release.member != self.member || release.epoch != self.epoch {
            return Err(WitnessError::InvalidSignature);
        }
        let idx = self
            .tags
            .iter()
            .position(|t| t == &release.tag)
            .ok_or(WitnessError::InvalidSignature)? as u32;
        if release.commitment_path.index != idx {
            return Err(WitnessError::InvalidSignature);
        }
        let leaf = release_share_leaf(
            self.member,
            self.epoch,
            release.tag,
            &release.share_bytes,
        );
        if !release
            .commitment_path
            .verify(&self.merkle_root, self.tags.len() as u32, leaf)
        {
            return Err(WitnessError::InvalidSignature);
        }
        Ok(())
    }
}

// ---------------------------------------------------------------------------
// Sovereign Witness Seat State Machine (Executing All 4 Operations)
// ---------------------------------------------------------------------------

/// Output tuple produced by [`WitnessSeat::certify_lane_closed`].
pub type LaneClosedOutput = (FinalityPayload, EpochVote, BlockEntry, Vec<Hash>, Vec<Hash>);

/// Stateful witness seat combining a Rule P [`EpochVoter`], key-addressed admission dictionary,
/// length-checked block tree, payload custody store, and ratification-gated share release.
pub struct WitnessSeat {
    pub voter: EpochVoter,
    roster: Roster,
    pub prev_boundary: ChainDigest,
    pub blocks: BlockLengthTree,
    pub state_dict: KeyTriedDict,
    next_vote_height: u32,
    local_ratified_seals: BTreeMap<SealTag, (Hash, u64)>,
    custody_blobs: BTreeMap<Hash, Vec<u8>>,
    release_master_seed: Zeroizing<[u8; 32]>,
    release_commitment: SeatReleaseCommitment,
    release_tree: MerkleTree,
}

impl WitnessSeat {
    /// `roster` is the epoch roster this seat sits in; it must list the seat's own vote record.
    pub fn new(
        voter: EpochVoter,
        roster: Roster,
        prev_boundary: ChainDigest,
        blocks: BlockLengthTree,
        state_dict: KeyTriedDict,
        release_master_seed: Zeroizing<[u8; 32]>,
        release_tags: Vec<SealTag>,
    ) -> Result<Self, WitnessError> {
        if release_tags.is_empty() {
            return Err(WitnessError::InvalidEpochLayout);
        }
        if roster.validator(voter.record().member) != Some(voter.record()) {
            return Err(WitnessError::InvalidRosterThresholds);
        }
        let member = voter.record().member;
        let epoch = voter.record().layout.epoch;
        let first_vote_height = voter.record().layout.first_height;
        let leaves: Vec<Hash> = release_tags
            .iter()
            .map(|&tag| {
                let sh = derive_raw_release_share(&release_master_seed, member, epoch, tag);
                release_share_leaf(member, epoch, tag, &sh)
            })
            .collect();
        let release_tree = MerkleTree::new(leaves).ok_or(WitnessError::InvalidEpochLayout)?;
        let release_commitment = SeatReleaseCommitment {
            member,
            epoch,
            tags: release_tags,
            merkle_root: release_tree.root(),
        };
        Ok(Self {
            voter,
            roster,
            prev_boundary,
            blocks,
            state_dict,
            next_vote_height: first_vote_height,
            local_ratified_seals: BTreeMap::new(),
            custody_blobs: BTreeMap::new(),
            release_master_seed,
            release_commitment,
            release_tree,
        })
    }

    pub fn release_commitment(&self) -> &SeatReleaseCommitment {
        &self.release_commitment
    }

    pub fn roster(&self) -> &Roster {
        &self.roster
    }

    pub fn current_chain_digest(&self, handover: Option<Hash>) -> ChainDigest {
        ChainDigest::of(&self.blocks, &self.state_dict, handover)
    }

    /// Ratify the candidate `(blocks, state_dict)` at the next vote height and adopt it only
    /// once the vote exists. If the voter refuses or its sink fails, the seat keeps its
    /// previous chain, dictionary and vote height, so the operation may be retried.
    fn ratify_and_adopt(
        &mut self,
        blocks: BlockLengthTree,
        state_dict: KeyTriedDict,
        store: &mut dyn DurableSink,
    ) -> Result<(FinalityPayload, EpochVote), WitnessError> {
        let vote_height = self.next_vote_height;
        let next_vote_height = vote_height
            .checked_add(1)
            .ok_or(WitnessError::InvalidEpochLayout)?;
        let payload = FinalityPayload {
            instance_id: self.voter.record().layout.instance_id,
            epoch: self.voter.record().layout.epoch,
            vote_height,
            prev_boundary: self.prev_boundary,
            chain_digest: ChainDigest::of(&blocks, &state_dict, None),
        };
        let vote = self.voter.vote(
            payload.vote_position(),
            Some(&payload.signing_digest()),
            store,
        )?;
        self.blocks = blocks;
        self.state_dict = state_dict;
        self.next_vote_height = next_vote_height;
        Ok((payload, vote))
    }

    /// Operation 1 (`Seal`): Admit at most one digest per `(cell, seq)` tag in single-writer
    /// consistent broadcast, append a block, and emit a Rule P punctured `Ratify` vote.
    pub fn seal_admit(
        &mut self,
        admissions: &[(SealTag, Hash)],
        store: &mut dyn DurableSink,
    ) -> Result<(FinalityPayload, EpochVote), WitnessError> {
        if admissions.is_empty() {
            return Err(WitnessError::InvalidEncoding);
        }
        // Check zero conflicts before mutating state.
        let mut batch_seen = BTreeMap::new();
        for &(tag, digest) in admissions {
            if let Some(prev) = batch_seen.insert(tag, digest)
                && prev != digest
            {
                return Err(WitnessError::ConflictingSealAdmission);
            }
            if self.state_dict.get(&tag.dict_key()).is_some() {
                return Err(WitnessError::ConflictingSealAdmission);
            }
        }

        let block_height = self.blocks.len();
        let mut state_dict = self.state_dict.clone();
        let mut blocks = self.blocks.clone();
        let mut stmts = Vec::with_capacity(admissions.len());
        for &(tag, digest) in admissions {
            state_dict.insert(tag.dict_key(), encode_sealed_value(&digest, block_height));
            stmts.push(Statement::Sealed {
                cell: tag.cell,
                seq: tag.seq,
                digest,
            });
        }
        blocks.append(BlockEntry {
            height: block_height,
            statements: stmts,
            handover_roster_digest: None,
        });

        let (payload, vote) = self.ratify_and_adopt(blocks, state_dict, store)?;
        for &(tag, digest) in admissions {
            self.local_ratified_seals.insert(tag, (digest, block_height));
        }
        Ok((payload, vote))
    }

    /// Operation 2 (`Cut` & Custody): Sign a forced-inclusion request cut at current height
    /// under the per-epoch ML-DSA-65 `Cut` key, retaining contracted payload bytes in custody.
    ///
    /// The signature is a custody promise, so it is given only when this seat holds (from this
    /// call or an earlier one) the payload of every request it signs, and a handed-over blob is
    /// kept only when some request names it.
    pub fn sign_cut_and_custody(
        &mut self,
        requests: &[CutRequest],
        payload_blobs: &[(Hash, Vec<u8>)],
    ) -> Result<(MemberId, Vec<u8>), WitnessError> {
        for (expected_digest, bytes) in payload_blobs {
            if &keccak256(&[b"pqois/v1/custody-blob", bytes]) != expected_digest {
                return Err(WitnessError::InvalidEncoding);
            }
            if !requests.iter().any(|r| &r.payload_digest == expected_digest) {
                return Err(WitnessError::CustodyMismatch);
            }
        }
        for request in requests {
            if !self.custody_blobs.contains_key(&request.payload_digest)
                && !payload_blobs.iter().any(|(digest, _)| digest == &request.payload_digest)
            {
                return Err(WitnessError::CustodyMismatch);
            }
        }
        let requests_root = SignedCut::compute_requests_root(requests);
        let cut_digest = SignedCut::signing_digest_for(
            &self.voter.record().layout.instance_id,
            self.voter.record().layout.epoch,
            self.blocks.len(),
            &requests_root,
            requests.len() as u32,
        );
        let sig = self.voter.sign_cut(CUT_SIG_CONTEXT, &cut_digest)?;
        for (digest, bytes) in payload_blobs {
            self.custody_blobs.insert(*digest, bytes.clone());
        }
        Ok((self.voter.record().member, sig))
    }

    pub fn get_custody_blob(&self, payload_digest: &Hash) -> Option<&[u8]> {
        self.custody_blobs.get(payload_digest).map(Vec::as_slice)
    }

    /// Operation 3 (`Lane`): Certify post-deadline absence `LaneClosed(tag, deadline_height)`
    /// once `blocks.len() >= deadline_height` and `tag` was never admitted.
    pub fn certify_lane_closed(
        &mut self,
        tag: SealTag,
        deadline_height: u64,
        store: &mut dyn DurableSink,
    ) -> Result<LaneClosedOutput, WitnessError> {
        let current_height = self.blocks.len();
        if current_height < deadline_height {
            return Err(WitnessError::DeadlineNotReached {
                current: current_height,
                deadline: deadline_height,
            });
        }
        if self.state_dict.get(&tag.dict_key()).is_some() {
            return Err(WitnessError::AdmissionAlreadyPresent);
        }

        let mut state_dict = self.state_dict.clone();
        let mut blocks = self.blocks.clone();
        state_dict.insert(
            tag.dict_key(),
            encode_lane_closed_value(deadline_height, current_height),
        );
        let block = BlockEntry {
            height: current_height,
            statements: vec![Statement::LaneClosed {
                cell: tag.cell,
                seq: tag.seq,
                deadline_height,
            }],
            handover_roster_digest: None,
        };
        blocks.append(block.clone());
        let dict_proof = state_dict.prove(&tag.dict_key());
        let block_proof = blocks
            .prove(current_height)
            .ok_or(WitnessError::InvalidEncoding)?;

        let (payload, vote) = self.ratify_and_adopt(blocks, state_dict, store)?;
        Ok((payload, vote, block, dict_proof, block_proof))
    }

    /// Operation 4 (`Release`): Release this seat's threshold key share for `tag` strictly
    /// after (1) this seat durably ratified `(tag, ratified_digest)`, AND (2) a valid
    /// `kappa`-quorum `FinalityCert` + `KeyTriedDict` opening proves `(tag, ratified_digest)` is final.
    /// The certificate is counted against this seat's own roster and must start at this
    /// seat's own boundary, so no caller-chosen validator set can open the gate.
    pub fn release_share(
        &self,
        tag: SealTag,
        ratified_digest: Hash,
        finality_cert: &FinalityCert,
        dict_proof: &[Hash],
        kappa: usize,
    ) -> Result<ReleaseShare, WitnessError> {
        let &(local_dig, local_height) = self
            .local_ratified_seals
            .get(&tag)
            .ok_or(WitnessError::ShareNotRatified)?;
        if local_dig != ratified_digest {
            return Err(WitnessError::ShareNotRatified);
        }
        if finality_cert.payload.prev_boundary != self.prev_boundary {
            return Err(WitnessError::ShareNotRatified);
        }
        finality_cert.verify(&self.roster, kappa)?;
        let expected_val = encode_sealed_value(&ratified_digest, local_height);
        if !KeyTriedDict::verify_opening(
            &finality_cert.payload.chain_digest.state_dict_root,
            &tag.dict_key(),
            dict_proof,
            Some(&expected_val),
        ) {
            return Err(WitnessError::ShareNotRatified);
        }

        let idx = self
            .release_commitment
            .tags
            .iter()
            .position(|t| t == &tag)
            .ok_or(WitnessError::ShareNotRatified)? as u32;
        let share = derive_raw_release_share(
            &self.release_master_seed,
            self.voter.record().member,
            self.voter.record().layout.epoch,
            tag,
        );
        let commitment_path = self
            .release_tree
            .path(idx)
            .ok_or(WitnessError::InvalidEpochLayout)?;
        Ok(ReleaseShare {
            member: self.voter.record().member,
            epoch: self.voter.record().layout.epoch,
            tag,
            ratified_digest,
            share_bytes: *share,
            commitment_path,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::puncture::{DurableStore, EpochVoteLayout, MemDurableStore, RecordName, StoreSink, Winternitz};

    #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
    struct SeatSlot(u32);
    impl RecordName for SeatSlot {
        fn record_name(&self) -> String {
            format!("seat-{}", self.0)
        }
        fn parse_name(name: &str) -> Option<Self> {
            name.strip_prefix("seat-")?.parse().ok().map(SeatSlot)
        }
    }

    /// Four seats (`n = 4, q = 3, f = 1, c = 0`) over one shared store, seat `m` under `SeatSlot(m)`.
    fn build_seats(
        layout: EpochVoteLayout,
        store: &mut MemDurableStore<SeatSlot>,
        release_tags: &[SealTag],
    ) -> (Vec<WitnessSeat>, Roster) {
        let mut voters = Vec::new();
        for m in 0..4u32 {
            let mut sink = StoreSink::new(store, SeatSlot(m));
            voters.push(
                EpochVoter::initialize(
                    m,
                    layout,
                    Zeroizing::new([m as u8 + 1; 32]),
                    Zeroizing::new([m as u8 + 51; 32]),
                    &mut sink,
                )
                .unwrap(),
            );
        }
        let roster =
            Roster::new(voters.iter().map(|v| v.record().clone()).collect(), 4, 3, 1, 0).unwrap();
        let seats = voters
            .into_iter()
            .map(|voter| {
                let seed = Zeroizing::new([voter.record().member as u8 + 101; 32]);
                WitnessSeat::new(
                    voter,
                    roster.clone(),
                    ChainDigest::genesis(),
                    BlockLengthTree::empty(),
                    KeyTriedDict::empty(),
                    seed,
                    release_tags.to_vec(),
                )
                .unwrap()
            })
            .collect();
        (seats, roster)
    }

    #[test]
    fn four_operations_seal_cut_lane_release_end_to_end() {
        let inst = [0xAA; 32];
        let cell = [0xBB; 32];
        let tag_seal = SealTag { cell, seq: 1 };
        let tag_lane = SealTag { cell, seq: 2 };
        let layout = EpochVoteLayout {
            instance_id: inst,
            epoch: 1,
            first_height: 1,
            num_heights: 8,
            views_per_height: 1,
            w: Winternitz::W256,
        };
        let mut store = MemDurableStore::<SeatSlot>::new();
        // Roster: n = 4, f = 1, c = 0, q = 3 (`n >= 3f + 2c + 1` -> `4 >= 4`, `2q - n = 2 >= f + 1`).
        let (mut seats, roster) = build_seats(layout, &mut store, &[tag_seal, tag_lane]);

        // 1. Before ratification, Release MUST refuse!
        let batch_digest = keccak256(&[b"cell-turn-1"]);
        let mut agg = SealAggregator::new(roster.clone());
        let mut cert_opt = None;
        for m in 0..3usize {
            let mut sink = StoreSink::new(&mut store, SeatSlot(m as u32));
            let (payload, vote) = seats[m]
                .seal_admit(&[(tag_seal, batch_digest)], &mut sink)
                .unwrap();
            // Single-writer consistent broadcast refuses a conflicting digest for `tag_seal`.
            assert_eq!(
                seats[m].seal_admit(&[(tag_seal, [0xFF; 32])], &mut sink),
                Err(WitnessError::ConflictingSealAdmission)
            );
            if let Ok(Some(cert)) = agg.ingest(payload, vote, roster.q).unwrap() {
                cert_opt = Some(cert);
            }
        }
        let seal_cert = cert_opt.unwrap();
        let seal_dict_proof = seats[0].state_dict.prove(&tag_seal.dict_key());

        // Seat 3 never ratified locally, so `release_share` from seat 3 is refused!
        assert_eq!(
            seats[3].release_share(tag_seal, batch_digest, &seal_cert, &seal_dict_proof, roster.q),
            Err(WitnessError::ShareNotRatified)
        );
        // Seat 0 ratified locally and holds valid `FinalityCert` -> releases verified share!
        let rel0 = seats[0]
            .release_share(tag_seal, batch_digest, &seal_cert, &seal_dict_proof, roster.q)
            .unwrap();
        assert_eq!(seats[0].release_commitment().verify_share(&rel0), Ok(()));

        // 2. Cut + TurnSys forced-inclusion verification.
        let blob = b"forced-order-bytes".to_vec();
        let blob_dig = keccak256(&[b"pqois/v1/custody-blob", &blob]);
        let req = CutRequest {
            cell,
            request_id: [0x55; 32],
            payload_digest: blob_dig,
        };
        let mut cut_sigs = Vec::new();
        for m in 0..3usize {
            cut_sigs.push(
                seats[m]
                    .sign_cut_and_custody(std::slice::from_ref(&req), &[(blob_dig, blob.clone())])
                    .unwrap(),
            );
        }
        assert_eq!(seats[0].get_custody_blob(&blob_dig), Some(blob.as_slice()));
        let signed_cut = SignedCut {
            instance_id: inst,
            epoch: 1,
            cut_height: 1,
            requests: vec![req.clone()],
            requests_root: SignedCut::compute_requests_root(std::slice::from_ref(&req)),
            signatures: cut_sigs,
        };
        // Skipping the cut request fails TurnSys check:
        assert_eq!(
            verify_turn_consumed_cut(&cell, &signed_cut, &roster, roster.q, &[]),
            Err(WitnessError::UnconsumedCutRequest)
        );
        // Consuming or explicitly refusing passes:
        assert_eq!(
            verify_turn_consumed_cut(
                &cell,
                &signed_cut,
                &roster,
                roster.q,
                &[TurnCutOutcome {
                    request_id: req.request_id,
                    payload_digest: req.payload_digest,
                    disposition: TurnRequestDisposition::Refused { reason_code: 7 },
                }]
            ),
            Ok(vec![(req.request_id, 7)])
        );
        assert_eq!(
            verify_turn_consumed_cut(
                &cell,
                &signed_cut,
                &roster,
                roster.q,
                &[TurnCutOutcome {
                    request_id: req.request_id,
                    payload_digest: req.payload_digest,
                    disposition: TurnRequestDisposition::Consumed,
                }]
            ),
            Ok(Vec::new())
        );
        // A seat signs only cuts whose payloads it holds, and holds only payloads a cut names.
        assert_eq!(
            seats[0].sign_cut_and_custody(std::slice::from_ref(&req), &[]).map(|_| ()),
            Ok(())
        );
        let stranger = CutRequest {
            payload_digest: keccak256(&[b"pqois/v1/custody-blob", b"never handed over"]),
            ..req.clone()
        };
        assert_eq!(
            seats[0].sign_cut_and_custody(std::slice::from_ref(&stranger), &[]).map(|_| ()),
            Err(WitnessError::CustodyMismatch)
        );
        assert_eq!(
            seats[0]
                .sign_cut_and_custody(&[], &[(blob_dig, blob.clone())])
                .map(|_| ()),
            Err(WitnessError::CustodyMismatch)
        );

        // 3. Lane post-deadline absence certificate (`deadline_height = 1 <= current_height = 1`).
        let mut lane_agg = SealAggregator::new(roster.clone());
        let mut lane_cert_raw = None;
        let mut closing_data = None;
        for m in 0..3usize {
            let mut sink = StoreSink::new(&mut store, SeatSlot(m as u32));
            let (p, v, blk, dp, bp) = seats[m]
                .certify_lane_closed(tag_lane, 1, &mut sink)
                .unwrap();
            closing_data = Some((blk, dp, bp));
            if let Ok(Some(c)) = lane_agg.ingest(p, v, roster.q).unwrap() {
                lane_cert_raw = Some(c);
            }
        }
        let (closing_block, dict_proof, block_proof) = closing_data.unwrap();
        let lane_cert = LaneClosedCert {
            tag: tag_lane,
            deadline_height: 1,
            closed_at_height: 1,
            finality_cert: lane_cert_raw.unwrap(),
            dict_proof,
            block_proof,
            closing_block,
        };
        assert_eq!(lane_cert.verify(&roster, roster.q), Ok(()));
    }

    #[test]
    fn roster_thresholds_handover_rule_p3_and_aggregator_double_sign() {
        let inst = [0xCC; 32];
        let layout = EpochVoteLayout {
            instance_id: inst,
            epoch: 1,
            first_height: 1,
            num_heights: 4,
            views_per_height: 1,
            w: Winternitz::W32,
        };
        let mut store = MemDurableStore::<SeatSlot>::new();
        let mut voters = Vec::new();
        let mut recs = Vec::new();
        for m in 0..4u32 {
            let mut sink = StoreSink::new(&mut store, SeatSlot(100 + m));
            let v = EpochVoter::initialize(
                m,
                layout,
                Zeroizing::new([m as u8 + 11; 32]),
                Zeroizing::new([m as u8 + 61; 32]),
                &mut sink,
            )
            .unwrap();
            recs.push(v.record().clone());
            voters.push(v);
        }
        // Duplicate key rejected; n < 3f + 2c + 1 rejected; 2q - n < f + 1 rejected.
        let mut dup = recs.clone();
        dup[3] = recs[0].clone();
        assert_eq!(Roster::new(dup, 4, 3, 1, 0), Err(WitnessError::DuplicateValidatorKey));
        assert_eq!(
            Roster::new(recs.clone(), 4, 3, 1, 1),
            Err(WitnessError::InvalidRosterThresholds)
        );
        assert_eq!(
            Roster::new(recs.clone(), 4, 2, 1, 0),
            Err(WitnessError::InvalidRosterThresholds)
        );
        let roster = Roster::new(recs, 4, 3, 1, 0).unwrap();
        assert_eq!(
            ThresholdRule::Supermajority { num: 4, den: 5 }.evaluate(&roster),
            4
        );

        // Handover payload MUST reject VoteKind::Ratify (enforcing Rule P3 closed-epoch erasure).
        let hnd_digest = ChainDigest {
            block_tree_root: BlockLengthTree::empty().root(),
            block_count: 1,
            state_dict_root: KeyTriedDict::empty().root(),
            handover_roster_digest: Some([0x77; 32]),
        };
        let hnd_payload = FinalityPayload {
            instance_id: inst,
            epoch: 1,
            vote_height: 1,
            prev_boundary: ChainDigest::genesis(),
            chain_digest: hnd_digest,
        };
        let hnd_msg = hnd_payload.signing_digest();
        // Save pre-snapshot of voter 0 to also test SealAggregator double-sign extraction.
        let snap0 = crate::puncture::VoterSecretState::import(
            &store.get(SeatSlot(100)).unwrap().unwrap(),
        )
        .unwrap();

        let mut ratify_votes = Vec::new();
        for m in 0..3usize {
            let mut sink = StoreSink::new(&mut store, SeatSlot(100 + m as u32));
            let pos = VotePosition {
                height: 1,
                view: 0,
                kind: VoteKind::Ratify,
            };
            ratify_votes.push(voters[m].vote(pos, Some(&hnd_msg), &mut sink).unwrap());
        }
        let bogus_handover_cert = FinalityCert {
            payload: hnd_payload,
            votes: ratify_votes,
        };
        assert_eq!(
            bogus_handover_cert.verify(&roster, roster.q),
            Err(WitnessError::InvalidSignature)
        );

        // Closing epoch properly with VotePosition::HANDOVER passes FinalityCert::verify!
        let mut hnd_votes = Vec::new();
        for m in 0..3usize {
            let mut sink = StoreSink::new(&mut store, SeatSlot(100 + m as u32));
            hnd_votes.push(voters[m].close_epoch(&hnd_msg, &mut sink).unwrap());
            assert!(voters[m].is_epoch_closed());
        }
        let valid_handover_cert = FinalityCert {
            payload: hnd_payload,
            votes: hnd_votes,
        };
        assert_eq!(
            valid_handover_cert.verify(&roster, roster.q),
            Ok(BTreeSet::from([0, 1, 2]))
        );

        // SealAggregator catches double-signing at height 2!
        let mut agg = SealAggregator::new(roster);
        let p_a = FinalityPayload {
            instance_id: inst,
            epoch: 1,
            vote_height: 2,
            prev_boundary: ChainDigest::genesis(),
            chain_digest: ChainDigest {
                block_tree_root: [0x11; 32],
                block_count: 1,
                state_dict_root: [0x12; 32],
                handover_roster_digest: None,
            },
        };
        let p_b = FinalityPayload {
            chain_digest: ChainDigest {
                block_tree_root: [0x22; 32],
                block_count: 1,
                state_dict_root: [0x23; 32],
                handover_roster_digest: None,
            },
            ..p_a
        };
        let pos2 = VotePosition {
            height: 2,
            view: 0,
            kind: VoteKind::Ratify,
        };
        let va = voters[0]
            .adversarial_forge_from_state(&snap0, pos2, &p_a.signing_digest())
            .unwrap();
        let vb = voters[0]
            .adversarial_forge_from_state(&snap0, pos2, &p_b.signing_digest())
            .unwrap();
        assert_eq!(agg.ingest(p_a, va, 3).unwrap(), Ok(None));
        assert!(agg.ingest(p_b, vb, 3).unwrap().is_err());
    }

    #[test]
    fn seat_operations_retry_after_sink_failure_and_release_counts_only_the_seat_roster() {
        let inst = [0xA1; 32];
        let cell = [0xB1; 32];
        let tag_seal = SealTag { cell, seq: 1 };
        let tag_lane = SealTag { cell, seq: 2 };
        let layout = EpochVoteLayout {
            instance_id: inst,
            epoch: 1,
            first_height: 1,
            num_heights: 4,
            views_per_height: 1,
            w: Winternitz::W32,
        };
        let mut store = MemDurableStore::<SeatSlot>::new();
        let faults = store.clone();
        let (mut seats, roster) = build_seats(layout, &mut store, &[tag_seal, tag_lane]);
        let digest = keccak256(&[b"turn-under-flaky-disk"]);

        // Seat 0's disk fails during `Seal` and during `Lane`: nothing of either sticks.
        let untouched = seats[0].current_chain_digest(None);
        faults.fail_writes();
        {
            let mut sink = StoreSink::new(&mut store, SeatSlot(0));
            assert!(matches!(
                seats[0].seal_admit(&[(tag_seal, digest)], &mut sink),
                Err(WitnessError::DurableIo(_))
            ));
            assert!(matches!(
                seats[0].certify_lane_closed(tag_lane, 0, &mut sink),
                Err(WitnessError::DurableIo(_))
            ));
        }
        assert_eq!(seats[0].current_chain_digest(None), untouched);
        faults.revive();

        // The retry ratifies exactly what the seats that never failed ratify.
        let mut agg = SealAggregator::new(roster.clone());
        let mut payloads = Vec::new();
        let mut cert = None;
        for m in 0..3usize {
            let mut sink = StoreSink::new(&mut store, SeatSlot(m as u32));
            let (payload, vote) = seats[m].seal_admit(&[(tag_seal, digest)], &mut sink).unwrap();
            payloads.push(payload);
            if let Ok(Some(c)) = agg.ingest(payload, vote, roster.q).unwrap() {
                cert = Some(c);
            }
        }
        assert_eq!(payloads[0], payloads[1]);
        let cert = cert.unwrap();
        let proof = seats[0].state_dict.prove(&tag_seal.dict_key());
        let share = seats[0]
            .release_share(tag_seal, digest, &cert, &proof, roster.q)
            .unwrap();
        assert_eq!(seats[0].release_commitment().verify_share(&share), Ok(()));

        // `Lane` after a failed attempt, on the same seat.
        faults.fail_writes();
        {
            let mut sink = StoreSink::new(&mut store, SeatSlot(0));
            assert!(seats[0].certify_lane_closed(tag_lane, 1, &mut sink).is_err());
        }
        faults.revive();
        let mut lane_agg = SealAggregator::new(roster.clone());
        let mut lane = None;
        for m in 0..3usize {
            let mut sink = StoreSink::new(&mut store, SeatSlot(m as u32));
            let (p, v, blk, dp, bp) = seats[m].certify_lane_closed(tag_lane, 1, &mut sink).unwrap();
            if let Ok(Some(c)) = lane_agg.ingest(p, v, roster.q).unwrap() {
                lane = Some(LaneClosedCert {
                    tag: tag_lane,
                    deadline_height: 1,
                    closed_at_height: 1,
                    finality_cert: c,
                    dict_proof: dp,
                    block_proof: bp,
                    closing_block: blk,
                });
            }
        }
        assert_eq!(lane.unwrap().verify(&roster, roster.q), Ok(()));

        // A quorum of validators the seat has never heard of certifies the very same payload.
        // The seat counts certificates against its own roster only.
        let mut sybil_store = MemDurableStore::<SeatSlot>::new();
        let mut sybil_votes = Vec::new();
        for m in 0..3u32 {
            let mut sink = StoreSink::new(&mut sybil_store, SeatSlot(m));
            let mut sybil = EpochVoter::initialize(
                m,
                layout,
                Zeroizing::new([m as u8 + 201; 32]),
                Zeroizing::new([m as u8 + 221; 32]),
                &mut sink,
            )
            .unwrap();
            sybil_votes.push(
                sybil
                    .vote(cert.payload.vote_position(), Some(&cert.payload.signing_digest()), &mut sink)
                    .unwrap(),
            );
        }
        let sybil_cert = FinalityCert {
            payload: cert.payload,
            votes: sybil_votes,
        };
        assert_eq!(
            seats[0].release_share(tag_seal, digest, &sybil_cert, &proof, roster.q),
            Err(WitnessError::InvalidSignature)
        );
        // Nor does a real certificate that starts from some other boundary open the gate.
        let mut elsewhere = cert.clone();
        elsewhere.payload.prev_boundary.block_tree_root = [0xEE; 32];
        assert_eq!(
            seats[0].release_share(tag_seal, digest, &elsewhere, &proof, roster.q),
            Err(WitnessError::ShareNotRatified)
        );
        // A seat cannot be seated in a roster that does not list its own vote record.
        let stranger = {
            let mut sink = StoreSink::new(&mut sybil_store, SeatSlot(9));
            EpochVoter::initialize(
                9,
                layout,
                Zeroizing::new([0x99; 32]),
                Zeroizing::new([0x9A; 32]),
                &mut sink,
            )
            .unwrap()
        };
        assert!(matches!(
            WitnessSeat::new(
                stranger,
                roster,
                ChainDigest::genesis(),
                BlockLengthTree::empty(),
                KeyTriedDict::empty(),
                Zeroizing::new([0x9B; 32]),
                vec![tag_seal],
            ),
            Err(WitnessError::InvalidRosterThresholds)
        ));
    }

    #[test]
    fn aggregator_refuses_votes_cast_at_a_position_the_certificate_cannot_use() {
        let inst = [0xA2; 32];
        let tag = SealTag { cell: [0xB2; 32], seq: 1 };
        let layout = EpochVoteLayout {
            instance_id: inst,
            epoch: 1,
            first_height: 1,
            num_heights: 2,
            views_per_height: 1,
            w: Winternitz::W32,
        };
        let mut store = MemDurableStore::<SeatSlot>::new();
        let (mut seats, roster) = build_seats(layout, &mut store, &[tag]);
        let digest = keccak256(&[b"turn"]);

        let mut honest = Vec::new();
        for m in 0..3usize {
            let mut sink = StoreSink::new(&mut store, SeatSlot(m as u32));
            honest.push(seats[m].seal_admit(&[(tag, digest)], &mut sink).unwrap());
        }
        let payload = honest[0].0;

        // Member 3 signs the same payload digest with its `Notarize` leaf of that height.
        // Counted, it would sit in the payload's bucket and fail every certificate built from it.
        let off_position = {
            let mut sink = StoreSink::new(&mut store, SeatSlot(3));
            seats[3]
                .voter
                .vote(
                    VotePosition {
                        height: payload.vote_height,
                        view: 0,
                        kind: VoteKind::Notarize,
                    },
                    Some(&payload.signing_digest()),
                    &mut sink,
                )
                .unwrap()
        };
        assert_eq!(roster.validator(3).unwrap().verify_vote(&off_position), Ok(Some(payload.signing_digest())));
        let mut agg = SealAggregator::new(roster.clone());
        assert_eq!(
            agg.ingest(payload, off_position, roster.q),
            Err(WitnessError::InvalidSignature)
        );
        let mut cert = None;
        for (p, v) in honest {
            if let Ok(Some(c)) = agg.ingest(p, v, roster.q).unwrap() {
                cert = Some(c);
            }
        }
        assert_eq!(
            cert.unwrap().verify(&roster, roster.q),
            Ok(BTreeSet::from([0, 1, 2]))
        );
    }

    #[test]
    fn every_admissible_threshold_keeps_two_certificates_overlapping_in_more_than_f() {
        let rules = [
            ThresholdRule::Quorum,
            ThresholdRule::Supermajority { num: 0, den: 1 },
            ThresholdRule::Supermajority { num: 1, den: 2 },
            ThresholdRule::Supermajority { num: 2, den: 3 },
            ThresholdRule::Supermajority { num: 3, den: 4 },
            ThresholdRule::Supermajority { num: 1, den: 1 },
            ThresholdRule::Supermajority { num: 7, den: 0 },
            ThresholdRule::Supermajority { num: u32::MAX, den: 1 },
        ];
        let mut accepted = 0usize;
        for n in 1..=22usize {
            for q in 0..=n + 1 {
                for f in 0..=n {
                    for c in 0..=n {
                        if !Roster::thresholds_hold(n, q, f, c) {
                            continue;
                        }
                        accepted += 1;
                        let roster = Roster {
                            instance_id: [0; 32],
                            epoch: 0,
                            validators: Vec::new(),
                            n,
                            q,
                            f,
                            c,
                        };
                        for rule in rules {
                            let kappa = rule.evaluate(&roster);
                            assert!(q <= kappa && kappa <= n, "{rule:?} on {n}/{q}/{f}/{c}");
                            assert!(roster.overlap(kappa) > f);
                            // The closed-epoch bound (Result 2) is defined on every such
                            // threshold and tolerates at least the roster's own `f`.
                            let b = crate::puncture::closed_epoch_max_corrupt(n, q, kappa).unwrap();
                            assert!(b >= f);
                        }
                    }
                }
            }
        }
        let admitted_n4: Vec<(usize, usize, usize)> = (0..=5)
            .flat_map(|q| (0..=4).flat_map(move |f| (0..=4).map(move |c| (q, f, c))))
            .filter(|&(q, f, c)| Roster::thresholds_hold(4, q, f, c))
            .collect();
        assert_eq!(admitted_n4, vec![(3, 0, 0), (3, 0, 1), (3, 1, 0), (4, 0, 0)]);
        assert!(!Roster::thresholds_hold(usize::MAX, usize::MAX, usize::MAX / 3, 0));
        assert!(accepted > 1_000);
    }
}
