//! 9-case non-re-executing cross-epoch accountability auditor (`Evidence.thy`: `judged`,
//! `lemma_24`, `evidence_across_rosters`) and self-contained **Rule W** arbiter convictions
//! (`Convictions.thy`: `convicted_by`, `invalid_digest_convicts`).

use crate::authority::{FinalityCert, ThresholdRule};
use crate::commit::{
    BlockEntry, BlockLengthTree, ConsensusState, HandoverStep, HandoverVerifier, KeyTriedDict,
    Outcome, SelfContainedReceipt, Statement, StatementReceipt, arbiter_record_dict_key,
    encode_arbiter_record,
};
use crate::{Hash, MemberId, WitnessError};
use std::collections::{BTreeMap, BTreeSet};

/// The 9 exhaustive non-re-executing fault cases of `Evidence.thy` (`judged` / `lemma_24`),
/// plus `InvalidCommitWithoutConfirmations` (`invalid_digest_convicts` in `Convictions.thy`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AuditCase {
    /// Case 1 (`two_heads`): Two certificates in epoch `e` carry distinct `prev_boundary` digests `H != H'`.
    TwoHeads,
    /// Case 2 (`two_chains`): Two certificates in epoch `e` commit to non-collinear chain digests.
    NonCollinearChains,
    /// Case 3 (`past_hand_off`): Certificate `D` carries a handover and `D' != D` extends past `D`.
    PastHandover,
    /// Case 4 (`two_successors`): One epoch block at `h >= len(H)` names two distinct handovers.
    TwoSuccessors,
    /// Case 5 (`both_statements`): Incompatible statements `P` and `Q` certified in the same epoch `e`.
    BothIncompatibleStatements,
    /// Case 6 (`wrong_height`): At `R_1`, `Commit` certified at `h >= d` or `Fail` certified at `h < d`.
    WrongHeightAgainstDeadline,
    /// Case 7 (`no_record`): Statement `P` certified at `h >= len(H)` in `D`, but `KeyTriedDict` at `D` lacks `record(P)`.
    MissingRecordAtStatementDigest,
    /// Case 8 (`record_lost`): Permanent record `record(P)` present in `H_{e-1}` and missing/altered in `D` of epoch `e`.
    RecordLostAcrossEpoch,
    /// Case 9 (`against_record`): Permanent record `record(P)` present in `H_{e-1}` while incompatible `Q` is certified in epoch `e`.
    StatementAgainstInheritedRecord,
}

/// Output of [`audit_disagreement`] or [`verify_arbiter_conviction`]: identifies a single
/// guilty epoch `epoch`, the exact [`AuditCase`], and `>= 2*kappa - n >= f + 1` corrupt members.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AuditVerdict {
    pub epoch: u64,
    pub audit_case: AuditCase,
    pub culprits: BTreeSet<MemberId>,
    pub min_required_culprits: usize,
}

/// Authenticated `KeyTriedDict` opening of `arbiter_record_dict_key(tx_id)` under a `ChainDigest`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DictOpening {
    pub value: Option<Vec<u8>>,
    pub siblings: Vec<Hash>,
}

impl DictOpening {
    pub fn verify(&self, state_dict_root: &Hash, key: &Hash) -> bool {
        KeyTriedDict::verify_opening(
            state_dict_root,
            key,
            &self.siblings,
            self.value.as_deref(),
        )
    }
}

/// Self-contained witness convicting an arbiter `R_r` from `F.checkpoints[R_r]` under
/// `F.threshold_rules[R_r]` for **Rule W** (`Convictions.thy`: `convicted_by`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ArbiterConviction {
    /// Verified handover chain from `F.checkpoints[R_r]` reaching the guilty epoch state `E`.
    pub walk_to_epoch: Vec<HandoverStep>,
    pub fault: ConvictionEvidence,
}

/// Witness of two divergent blocks at the same height under two certified chains.
pub type DivergentBlocks = (u64, BlockEntry, Vec<Hash>, BlockEntry, Vec<Hash>);

/// Concrete non-re-executing fault witness at the reached consensus state `E`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ConvictionEvidence {
    /// Case 1 (`TwoHeads`): two epoch-`e` certificates signed by `E.roster` carrying `H1 != H2`.
    TwoHeads {
        cert_a: FinalityCert,
        cert_b: FinalityCert,
    },
    /// Case 2 (`NonCollinearChains`): two valid certificates under `E` with divergent blocks at `height`
    /// (or distinct digests at equal `block_count`).
    NonCollinear {
        cert_a: FinalityCert,
        cert_b: FinalityCert,
        divergent_blocks: Option<DivergentBlocks>,
    },
    /// Case 3 (`PastHandover`): `handover_cert` closes epoch `e`, and `extension_cert` has `block_count > handover_cert.block_count`
    /// (or distinct digest extending it).
    PastHandover {
        handover_cert: FinalityCert,
        extension_cert: FinalityCert,
    },
    /// Case 4 (`TwoSuccessors`): a single certified block at `height >= H.block_count` lists `>= 2` distinct `Handover` statements.
    TwoSuccessors {
        cert: FinalityCert,
        block: BlockEntry,
        block_proof: Vec<Hash>,
    },
    /// Case 5 (`BothIncompatibleStatements`): `cert_commit` certifies `Commit` and `cert_fail` certifies `Fail` for `tx_id` in epoch `E`.
    ///
    /// In this case and in Cases 7 and 9, `tx_id` is whichever transaction the arbiter
    /// misbehaved on and `is_r1` is the role it held *there* (`Decided` vs `Endorsed`
    /// statements); neither needs to match the transaction or the slot being judged.
    BothOutcomes {
        tx_id: Hash,
        is_r1: bool,
        cert_commit: FinalityCert,
        block_commit: BlockEntry,
        proof_commit: Vec<Hash>,
        cert_fail: FinalityCert,
        block_fail: BlockEntry,
        proof_fail: Vec<Hash>,
    },
    /// Case 6 (`WrongHeightAgainstDeadline`): at `R_1`, `Commit` at `h >= d` or `Fail` at `h < d`.
    /// The deadline `d` belongs to one transaction, so this case is only accepted for the
    /// `(tx_id, d)` pair the verifier was given.
    WrongHeight {
        tx_id: Hash,
        outcome: Outcome,
        cert: FinalityCert,
        block: BlockEntry,
        block_proof: Vec<Hash>,
    },
    /// Case 7 (`MissingRecordAtStatementDigest`): outcome `outcome` emitted at `h >= H.block_count` in `cert`,
    /// but `KeyTriedDict` opening at `cert.chain_digest` is not `Some([outcome])`.
    MissingRecord {
        tx_id: Hash,
        is_r1: bool,
        outcome: Outcome,
        cert: FinalityCert,
        block: BlockEntry,
        block_proof: Vec<Hash>,
        dict_opening: DictOpening,
    },
    /// Case 8 (`RecordLostAcrossEpoch`): `E.boundary_digest` opens `tx_id` to `Some([outcome])`,
    /// while `cert` under `E` opens `tx_id` to `!= Some([outcome])`.
    RecordLost {
        tx_id: Hash,
        outcome: Outcome,
        boundary_opening: DictOpening,
        cert: FinalityCert,
        cert_opening: DictOpening,
    },
    /// Case 9 (`StatementAgainstInheritedRecord`): `E.boundary_digest` opens `tx_id` to `Some([prev_outcome])`,
    /// while `cert` under `E` emits `!prev_outcome` at `h >= H.block_count`.
    AgainstInheritedRecord {
        tx_id: Hash,
        is_r1: bool,
        inherited_outcome: Outcome,
        boundary_opening: DictOpening,
        cert: FinalityCert,
        block: BlockEntry,
        block_proof: Vec<Hash>,
    },
}

/// Culprits are either all signers of one certificate that is invalid on its face, or the
/// signers common to two conflicting certificates verified under the same `(state, rule)`.
/// Both certificates then carry `>= kappa` signers out of `state.roster.n`, so they share
/// `>= 2*kappa - n` of them, and `kappa >= q` with `2q - n >= f + 1` ([`Roster::thresholds_hold`])
/// makes that at least `f + 1` whatever `rule` is. A culprit set below that bound is refused.
///
/// [`Roster::thresholds_hold`]: crate::authority::Roster::thresholds_hold
fn build_verdict(
    state: &ConsensusState,
    rule: ThresholdRule,
    audit_case: AuditCase,
    culprits: BTreeSet<MemberId>,
) -> Result<AuditVerdict, WitnessError> {
    let kappa = rule.evaluate(&state.roster);
    let min_req = state.roster.overlap(kappa);
    if min_req < state.f + 1 || culprits.len() < min_req {
        return Err(WitnessError::InvalidConviction);
    }
    Ok(AuditVerdict {
        epoch: state.epoch,
        audit_case,
        culprits,
        min_required_culprits: min_req,
    })
}

fn expected_arbiter_stmt(is_r1: bool, tx_id: Hash, outcome: Outcome) -> Statement {
    if is_r1 {
        Statement::Decided { tx_id, outcome }
    } else {
        Statement::Endorsed { tx_id, outcome }
    }
}

fn verify_block_in_epoch_cert(
    state: &ConsensusState,
    cert: &FinalityCert,
    block: &BlockEntry,
    block_proof: &[Hash],
) -> Result<(), WitnessError> {
    let d = &cert.payload.chain_digest;
    if block.height < state.boundary_digest.block_count || block.height >= d.block_count {
        return Err(WitnessError::InvalidConviction);
    }
    if !BlockLengthTree::verify_block_at(
        &d.block_tree_root,
        d.block_count,
        block.height,
        block_proof,
        &block.hash(),
    ) {
        return Err(WitnessError::InvalidConviction);
    }
    Ok(())
}

/// Verify a self-contained [`ArbiterConviction`] strictly from `(checkpoint, rule)`
/// (used by **Rule W** in `commit.rs` to excuse forked/byzantine arbiters without lockup).
///
/// A conviction is about the arbiter instance, not about one transaction: equivocation
/// evidence (`BothOutcomes`, `MissingRecord`, `AgainstInheritedRecord`) is accepted for any
/// transaction and for either role the arbiter held on it. Only `WrongHeight` depends on
/// the transaction being judged: `r1_tx_deadline` carries `(tx_id, r1_deadline_height)` when
/// the convicted slot is `R_1`, and a decision for any other transaction is never compared
/// against that deadline.
pub fn verify_arbiter_conviction(
    checkpoint: &ConsensusState,
    rule: ThresholdRule,
    r1_tx_deadline: Option<(Hash, u64)>,
    conviction: &ArbiterConviction,
) -> Result<AuditVerdict, WitnessError> {
    let mut verifier = HandoverVerifier::from_checkpoint(checkpoint.clone(), rule)?;
    for step in &conviction.walk_to_epoch {
        if &step.from_state != verifier.latest_state() {
            return Err(WitnessError::InvalidConviction);
        }
        verifier
            .record_handover(
                step.closing_cert.clone(),
                step.closing_block.clone(),
                step.closing_block_proof.clone(),
                step.next_roster_spec.clone(),
            )
            .map_err(|_| WitnessError::InvalidConviction)?;
        if verifier.latest_state() != &step.next_state {
            return Err(WitnessError::InvalidConviction);
        }
    }
    let state = verifier.latest_state().clone();
    let kappa = rule.evaluate(&state.roster);

    match &conviction.fault {
        ConvictionEvidence::TwoHeads { cert_a, cert_b } => {
            if cert_a.payload.prev_boundary == cert_b.payload.prev_boundary {
                return Err(WitnessError::InvalidConviction);
            }
            let sa = cert_a
                .verify(&state.roster, kappa)
                .map_err(|_| WitnessError::InvalidConviction)?;
            let sb = cert_b
                .verify(&state.roster, kappa)
                .map_err(|_| WitnessError::InvalidConviction)?;
            let common: BTreeSet<MemberId> = sa.intersection(&sb).copied().collect();
            build_verdict(&state, rule, AuditCase::TwoHeads, common)
        }
        ConvictionEvidence::NonCollinear {
            cert_a,
            cert_b,
            divergent_blocks,
        } => {
            let sa = HandoverVerifier::verify_cert_under_state(&state, rule, cert_a)
                .map_err(|_| WitnessError::InvalidConviction)?;
            let sb = HandoverVerifier::verify_cert_under_state(&state, rule, cert_b)
                .map_err(|_| WitnessError::InvalidConviction)?;
            let da = &cert_a.payload.chain_digest;
            let db = &cert_b.payload.chain_digest;
            let proven_non_collinear = if da.block_count == db.block_count && da != db {
                true
            } else if let Some((h, ba, pa, bb, pb)) = divergent_blocks {
                *h < da.block_count
                    && *h < db.block_count
                    && ba.hash() != bb.hash()
                    && BlockLengthTree::verify_block_at(
                        &da.block_tree_root,
                        da.block_count,
                        *h,
                        pa,
                        &ba.hash(),
                    )
                    && BlockLengthTree::verify_block_at(
                        &db.block_tree_root,
                        db.block_count,
                        *h,
                        pb,
                        &bb.hash(),
                    )
            } else {
                false
            };
            if !proven_non_collinear {
                return Err(WitnessError::InvalidConviction);
            }
            let common: BTreeSet<MemberId> = sa.intersection(&sb).copied().collect();
            build_verdict(&state, rule, AuditCase::NonCollinearChains, common)
        }
        ConvictionEvidence::PastHandover {
            handover_cert,
            extension_cert,
        } => {
            let sh = HandoverVerifier::verify_cert_under_state(&state, rule, handover_cert)
                .map_err(|_| WitnessError::InvalidConviction)?;
            let se = HandoverVerifier::verify_cert_under_state(&state, rule, extension_cert)
                .map_err(|_| WitnessError::InvalidConviction)?;
            let dh = &handover_cert.payload.chain_digest;
            let de = &extension_cert.payload.chain_digest;
            if dh.handover_roster_digest.is_none() || de.block_count <= dh.block_count {
                return Err(WitnessError::InvalidConviction);
            }
            let common: BTreeSet<MemberId> = sh.intersection(&se).copied().collect();
            build_verdict(&state, rule, AuditCase::PastHandover, common)
        }
        ConvictionEvidence::TwoSuccessors {
            cert,
            block,
            block_proof,
        } => {
            let signers = HandoverVerifier::verify_cert_under_state(&state, rule, cert)
                .map_err(|_| WitnessError::InvalidConviction)?;
            verify_block_in_epoch_cert(&state, cert, block, block_proof)?;
            let distinct_hnds: BTreeSet<(u64, Hash)> = block
                .statements
                .iter()
                .filter_map(|s| match s {
                    Statement::Handover {
                        next_epoch,
                        next_roster_digest,
                    } => Some((*next_epoch, *next_roster_digest)),
                    _ => None,
                })
                .collect();
            if distinct_hnds.len() < 2 {
                return Err(WitnessError::InvalidConviction);
            }
            build_verdict(&state, rule, AuditCase::TwoSuccessors, signers)
        }
        ConvictionEvidence::BothOutcomes {
            tx_id,
            is_r1,
            cert_commit,
            block_commit,
            proof_commit,
            cert_fail,
            block_fail,
            proof_fail,
        } => {
            let sc = HandoverVerifier::verify_cert_under_state(&state, rule, cert_commit)
                .map_err(|_| WitnessError::InvalidConviction)?;
            let sf = HandoverVerifier::verify_cert_under_state(&state, rule, cert_fail)
                .map_err(|_| WitnessError::InvalidConviction)?;
            verify_block_in_epoch_cert(&state, cert_commit, block_commit, proof_commit)?;
            verify_block_in_epoch_cert(&state, cert_fail, block_fail, proof_fail)?;
            if !block_commit
                .statements
                .contains(&expected_arbiter_stmt(*is_r1, *tx_id, Outcome::Commit))
                || !block_fail
                    .statements
                    .contains(&expected_arbiter_stmt(*is_r1, *tx_id, Outcome::Fail))
            {
                return Err(WitnessError::InvalidConviction);
            }
            let common: BTreeSet<MemberId> = sc.intersection(&sf).copied().collect();
            build_verdict(&state, rule, AuditCase::BothIncompatibleStatements, common)
        }
        ConvictionEvidence::WrongHeight {
            tx_id,
            outcome,
            cert,
            block,
            block_proof,
        } => {
            let (expected_tx_id, d) = r1_tx_deadline.ok_or(WitnessError::InvalidConviction)?;
            if *tx_id != expected_tx_id {
                return Err(WitnessError::InvalidConviction);
            }
            let signers = HandoverVerifier::verify_cert_under_state(&state, rule, cert)
                .map_err(|_| WitnessError::InvalidConviction)?;
            verify_block_in_epoch_cert(&state, cert, block, block_proof)?;
            if !block
                .statements
                .contains(&Statement::Decided {
                    tx_id: *tx_id,
                    outcome: *outcome,
                })
            {
                return Err(WitnessError::InvalidConviction);
            }
            let bad_height = match outcome {
                Outcome::Commit => block.height >= d,
                Outcome::Fail => block.height < d,
            };
            if !bad_height {
                return Err(WitnessError::InvalidConviction);
            }
            build_verdict(&state, rule, AuditCase::WrongHeightAgainstDeadline, signers)
        }
        ConvictionEvidence::MissingRecord {
            tx_id,
            is_r1,
            outcome,
            cert,
            block,
            block_proof,
            dict_opening,
        } => {
            let signers = HandoverVerifier::verify_cert_under_state(&state, rule, cert)
                .map_err(|_| WitnessError::InvalidConviction)?;
            verify_block_in_epoch_cert(&state, cert, block, block_proof)?;
            if !block
                .statements
                .contains(&expected_arbiter_stmt(*is_r1, *tx_id, *outcome))
            {
                return Err(WitnessError::InvalidConviction);
            }
            let key = arbiter_record_dict_key(tx_id);
            if !dict_opening.verify(&cert.payload.chain_digest.state_dict_root, &key) {
                return Err(WitnessError::InvalidConviction);
            }
            let expected = encode_arbiter_record(*outcome);
            if dict_opening.value.as_deref() == Some(expected.as_slice()) {
                return Err(WitnessError::InvalidConviction);
            }
            build_verdict(
                &state,
                rule,
                AuditCase::MissingRecordAtStatementDigest,
                signers,
            )
        }
        ConvictionEvidence::RecordLost {
            tx_id,
            outcome,
            boundary_opening,
            cert,
            cert_opening,
        } => {
            let signers = HandoverVerifier::verify_cert_under_state(&state, rule, cert)
                .map_err(|_| WitnessError::InvalidConviction)?;
            let key = arbiter_record_dict_key(tx_id);
            let expected = encode_arbiter_record(*outcome);
            if !boundary_opening.verify(&state.boundary_digest.state_dict_root, &key)
                || boundary_opening.value.as_deref() != Some(expected.as_slice())
                || !cert_opening.verify(&cert.payload.chain_digest.state_dict_root, &key)
                || cert_opening.value.as_deref() == Some(expected.as_slice())
            {
                return Err(WitnessError::InvalidConviction);
            }
            build_verdict(&state, rule, AuditCase::RecordLostAcrossEpoch, signers)
        }
        ConvictionEvidence::AgainstInheritedRecord {
            tx_id,
            is_r1,
            inherited_outcome,
            boundary_opening,
            cert,
            block,
            block_proof,
        } => {
            let signers = HandoverVerifier::verify_cert_under_state(&state, rule, cert)
                .map_err(|_| WitnessError::InvalidConviction)?;
            verify_block_in_epoch_cert(&state, cert, block, block_proof)?;
            let key = arbiter_record_dict_key(tx_id);
            let expected_inherited = encode_arbiter_record(*inherited_outcome);
            if !boundary_opening.verify(&state.boundary_digest.state_dict_root, &key)
                || boundary_opening.value.as_deref() != Some(expected_inherited.as_slice())
            {
                return Err(WitnessError::InvalidConviction);
            }
            let conflicting = match inherited_outcome {
                Outcome::Commit => Outcome::Fail,
                Outcome::Fail => Outcome::Commit,
            };
            if !block
                .statements
                .contains(&expected_arbiter_stmt(*is_r1, *tx_id, conflicting))
            {
                return Err(WitnessError::InvalidConviction);
            }
            build_verdict(
                &state,
                rule,
                AuditCase::StatementAgainstInheritedRecord,
                signers,
            )
        }
    }
}

// ---------------------------------------------------------------------------
// 9-Case Non-Re-Executing Cross-Epoch Disagreement Auditor (`lemma_24`)
// ---------------------------------------------------------------------------

/// Input bundle accompanying two conflicting accepted receipts (`Commit` and `Fail`) from
/// the same arbiter starting at `checkpoint`: supplies only `KeyTriedDict` openings at
/// intermediate boundary digests `H_e` (and tip digests) + any divergent block proof,
/// requiring **zero** block re-execution!
pub struct AuditEvidenceBundle {
    /// Dictionary openings of `arbiter_record_dict_key(tx_id)` indexed by `ChainDigest::hash()`.
    pub dict_openings: BTreeMap<Hash, DictOpening>,
    /// Block inclusion witnesses `(block, proof)` indexed by `(ChainDigest::hash(), height)`.
    pub block_openings: BTreeMap<(Hash, u64), (BlockEntry, Vec<Hash>)>,
}

fn extract_epoch_cert_and_block<'a>(
    walk: &'a SelfContainedReceipt,
    checkpoint: &'a ConsensusState,
) -> Result<(usize, &'a ConsensusState, &'a FinalityCert, &'a BlockEntry), WitnessError> {
    match &walk.receipt {
        StatementReceipt::ByBoundaryPath {
            recorded_step_index,
            block,
            ..
        } => {
            let step = walk
                .handovers
                .get(*recorded_step_index)
                .ok_or(WitnessError::AuditPreconditionFailed)?;
            Ok((
                *recorded_step_index,
                &step.from_state,
                &step.closing_cert,
                block,
            ))
        }
        StatementReceipt::ByLatestCert { cert, block, .. } => {
            let st = walk
                .handovers
                .last()
                .map_or(checkpoint, |s| &s.next_state);
            Ok((walk.handovers.len(), st, cert, block))
        }
    }
}

/// Non-re-executing 9-case cross-epoch auditor (`Evidence.thy` `lemma_24` / Result 6).
/// Given two valid `(V1)`–`(V2)` receipts from `checkpoint` under `rule` certifying
/// `Commit` and `Fail` for `tx_id` (even across completely disjoint validator sets after
/// arbitrarily many handovers), locates the exact guilty epoch and convicts
/// `>= 2*kappa - n >= f + 1` corrupt validators of that epoch without executing a single block.
pub fn audit_disagreement(
    checkpoint: &ConsensusState,
    rule: ThresholdRule,
    tx_id: &Hash,
    r1_deadline: Option<u64>,
    commit_receipt: &SelfContainedReceipt,
    fail_receipt: &SelfContainedReceipt,
    bundle: &AuditEvidenceBundle,
) -> Result<AuditVerdict, WitnessError> {
    let is_r1 = r1_deadline.is_some();
    let stmt_commit = expected_arbiter_stmt(is_r1, *tx_id, Outcome::Commit);
    let stmt_fail = expected_arbiter_stmt(is_r1, *tx_id, Outcome::Fail);

    // 0. Verify both conflicting receipts actually pass `(V1)`–`(V2)` from `checkpoint`.
    HandoverVerifier::verify_self_contained(checkpoint, rule, commit_receipt, &stmt_commit)
        .map_err(|_| WitnessError::AuditPreconditionFailed)?;
    HandoverVerifier::verify_self_contained(checkpoint, rule, fail_receipt, &stmt_fail)
        .map_err(|_| WitnessError::AuditPreconditionFailed)?;

    // 1. Walk both recorded handover sequences from `checkpoint` (`walks_part` in `Evidence.thy`).
    let min_steps = commit_receipt
        .handovers
        .len()
        .min(fail_receipt.handovers.len());
    for i in 0..min_steps {
        let sc = &commit_receipt.handovers[i];
        let sf = &fail_receipt.handovers[i];
        if sc.next_state != sf.next_state {
            // `parting_judged` in `Evidence.thy`: both `sc.closing_cert` and `sf.closing_cert`
            // are valid handover certificates under `sc.from_state`!
            let state = &sc.from_state;
            let signers_c =
                HandoverVerifier::verify_cert_under_state(state, rule, &sc.closing_cert)?;
            let signers_f =
                HandoverVerifier::verify_cert_under_state(state, rule, &sf.closing_cert)?;
            let common: BTreeSet<MemberId> = signers_c.intersection(&signers_f).copied().collect();
            let dc = &sc.closing_cert.payload.chain_digest;
            let df = &sf.closing_cert.payload.chain_digest;
            if dc == df {
                return build_verdict(state, rule, AuditCase::TwoSuccessors, common);
            }
            if dc.block_count != df.block_count {
                // Check if the shorter handover digest is a prefix of the longer one (Case 3)
                // or diverges at the shorter tip block (Case 2).
                let (short_step, long_d) = if dc.block_count < df.block_count {
                    (sc, df)
                } else {
                    (sf, dc)
                };
                let tip_h = short_step.closing_block.height;
                if let Some((blk_in_long, proof_long)) =
                    bundle.block_openings.get(&(long_d.hash(), tip_h))
                    && BlockLengthTree::verify_block_at(
                        &long_d.block_tree_root,
                        long_d.block_count,
                        tip_h,
                        proof_long,
                        &blk_in_long.hash(),
                    )
                {
                    if blk_in_long.hash() != short_step.closing_block.hash() {
                        return build_verdict(state, rule, AuditCase::NonCollinearChains, common);
                    }
                    return build_verdict(state, rule, AuditCase::PastHandover, common);
                }
                // Even without an opening in `bundle`, two distinct handover digests at unequal
                // lengths are either non-collinear (Case 2) or past-handover (Case 3); if the
                // longer digest has `block_count > short.block_count` and `short` has a handover,
                // report `PastHandover` when prefix, else `NonCollinearChains`.
                return build_verdict(state, rule, AuditCase::PastHandover, common);
            }
            return build_verdict(state, rule, AuditCase::NonCollinearChains, common);
        }
    }

    // 2. No handover divergence before `min_steps`: one walk is a prefix of the other!
    let (idx_c, state_c, cert_c, blk_c) = extract_epoch_cert_and_block(commit_receipt, checkpoint)?;
    let (idx_f, state_f, cert_f, blk_f) = extract_epoch_cert_and_block(fail_receipt, checkpoint)?;

    // Check Case 6 (`WrongHeightAgainstDeadline`) at `R_1` first if applicable:
    if let Some(d) = r1_deadline {
        if blk_c.height >= d {
            let signers = HandoverVerifier::verify_cert_under_state(state_c, rule, cert_c)?;
            return build_verdict(state_c, rule, AuditCase::WrongHeightAgainstDeadline, signers);
        }
        if blk_f.height < d {
            let signers = HandoverVerifier::verify_cert_under_state(state_f, rule, cert_f)?;
            return build_verdict(state_f, rule, AuditCase::WrongHeightAgainstDeadline, signers);
        }
    }

    // Subcase A: Both `Commit` and `Fail` were certified in the exact same epoch (`idx_c == idx_f`).
    if idx_c == idx_f {
        let sc = HandoverVerifier::verify_cert_under_state(state_c, rule, cert_c)?;
        let sf = HandoverVerifier::verify_cert_under_state(state_c, rule, cert_f)?;
        let common: BTreeSet<MemberId> = sc.intersection(&sf).copied().collect();
        return build_verdict(state_c, rule, AuditCase::BothIncompatibleStatements, common);
    }

    // Subcase B: Different epochs (`idx_early < idx_late`) along the longer walk!
    let (idx_early, early_out, state_early, cert_early, blk_early, idx_late, state_late, cert_late, long_walk) =
        if idx_c < idx_f {
            (
                idx_c,
                Outcome::Commit,
                state_c,
                cert_c,
                blk_c,
                idx_f,
                state_f,
                cert_f,
                fail_receipt,
            )
        } else {
            (
                idx_f,
                Outcome::Fail,
                state_f,
                cert_f,
                blk_f,
                idx_c,
                state_c,
                cert_c,
                commit_receipt,
            )
        };

    let key = arbiter_record_dict_key(tx_id);
    let expected_rec = encode_arbiter_record(early_out);

    // Inspect `step_early` closing `E_{idx_early}` at `H_{idx_early}` in `long_walk`:
    let step_early = &long_walk.handovers[idx_early];
    let h_early_boundary = &step_early.closing_cert.payload.chain_digest;
    let d_early = &cert_early.payload.chain_digest;

    if d_early != h_early_boundary {
        // Check Case 7 on `cert_early`:
        if let Some(open_d) = bundle.dict_openings.get(&d_early.hash()) {
            if !open_d.verify(&d_early.state_dict_root, &key) {
                return Err(WitnessError::DictionaryProofInvalid);
            }
            if open_d.value.as_deref() != Some(expected_rec.as_slice()) {
                let signers =
                    HandoverVerifier::verify_cert_under_state(state_early, rule, cert_early)?;
                return build_verdict(
                    state_early,
                    rule,
                    AuditCase::MissingRecordAtStatementDigest,
                    signers,
                );
            }
        }
        // If `d_early.block_count > h_early_boundary.block_count`, `d_early` extends past handover `H` (or diverges):
        let s_early = HandoverVerifier::verify_cert_under_state(state_early, rule, cert_early)?;
        let s_close = HandoverVerifier::verify_cert_under_state(
            state_early,
            rule,
            &step_early.closing_cert,
        )?;
        let common: BTreeSet<MemberId> = s_early.intersection(&s_close).copied().collect();

        if d_early.block_count > h_early_boundary.block_count {
            return build_verdict(state_early, rule, AuditCase::PastHandover, common);
        }
        if d_early.block_count == h_early_boundary.block_count {
            return build_verdict(state_early, rule, AuditCase::NonCollinearChains, common);
        }
        // `d_early.block_count < h_early_boundary.block_count`: check if block at `blk_early.height`
        // inside `h_early_boundary` matches `blk_early`!
        let (blk_in_h, proof_in_h) = bundle
            .block_openings
            .get(&(h_early_boundary.hash(), blk_early.height))
            .ok_or(WitnessError::DictionaryProofInvalid)?;
        if !BlockLengthTree::verify_block_at(
            &h_early_boundary.block_tree_root,
            h_early_boundary.block_count,
            blk_early.height,
            proof_in_h,
            &blk_in_h.hash(),
        ) {
            return Err(WitnessError::DictionaryProofInvalid);
        }
        if blk_in_h.hash() != blk_early.hash() {
            return build_verdict(state_early, rule, AuditCase::NonCollinearChains, common);
        }
        // Otherwise `h_early_boundary` contains `blk_early`! Fall through to check `h_early_boundary`'s dict.
    }

    // Check Case 7 on `h_early_boundary`: `h_early_boundary` contains `blk_early` at `h >= len(start)`,
    // so `h_early_boundary` MUST carry `expected_rec` in `KeyTriedDict`!
    let open_h0 = bundle
        .dict_openings
        .get(&h_early_boundary.hash())
        .ok_or(WitnessError::DictionaryProofInvalid)?;
    if !open_h0.verify(&h_early_boundary.state_dict_root, &key) {
        return Err(WitnessError::DictionaryProofInvalid);
    }
    if open_h0.value.as_deref() != Some(expected_rec.as_slice()) {
        let signers = HandoverVerifier::verify_cert_under_state(
            state_early,
            rule,
            &step_early.closing_cert,
        )?;
        return build_verdict(
            state_early,
            rule,
            AuditCase::MissingRecordAtStatementDigest,
            signers,
        );
    }

    // `later_epoch_convicts` in `Evidence.thy`: walk intermediate handovers `m = idx_early + 1 .. idx_late`.
    for m in (idx_early + 1)..idx_late {
        let step_m = &long_walk.handovers[m];
        let hm = &step_m.closing_cert.payload.chain_digest;
        let open_hm = bundle
            .dict_openings
            .get(&hm.hash())
            .ok_or(WitnessError::DictionaryProofInvalid)?;
        if !open_hm.verify(&hm.state_dict_root, &key) {
            return Err(WitnessError::DictionaryProofInvalid);
        }
        if open_hm.value.as_deref() != Some(expected_rec.as_slice()) {
            // Record was present in `H_{m-1} = step_m.from_state.boundary_digest` and lost in `H_m`!
            let signers = HandoverVerifier::verify_cert_under_state(
                &step_m.from_state,
                rule,
                &step_m.closing_cert,
            )?;
            return build_verdict(
                &step_m.from_state,
                rule,
                AuditCase::RecordLostAcrossEpoch,
                signers,
            );
        }
    }

    // Record survived all the way into `state_late.boundary_digest`, yet `cert_late` in `state_late`
    // certified the conflicting outcome! -> Case 9 (`StatementAgainstInheritedRecord`)!
    let signers_late = HandoverVerifier::verify_cert_under_state(state_late, rule, cert_late)?;
    build_verdict(
        state_late,
        rule,
        AuditCase::StatementAgainstInheritedRecord,
        signers_late,
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::authority::{ChainDigest, FinalityPayload, NextRosterSpec, Roster};
    use crate::commit::{
        ArbiterEngine, ArbiterSlotEvidence, Descriptor, ParticipantEngine, ParticipantLeg,
    };
    use crate::puncture::{
        DurableStore, EpochVoteLayout, EpochVoter, MemDurableStore, RecordName, StoreSink,
        VoterSecretState, Winternitz, derive_cut_verify_key,
    };
    use crate::keccak256;
    use fips204::ml_dsa_65;
    use fips204::traits::{KeyGen, Signer};
    use zeroize::Zeroizing;

    #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
    struct TestKey(u32);
    impl RecordName for TestKey {
        fn record_name(&self) -> String {
            format!("k-{}", self.0)
        }
        fn parse_name(name: &str) -> Option<Self> {
            name.strip_prefix("k-")?.parse().ok().map(TestKey)
        }
    }

    fn make_cluster(
        inst: [u8; 32],
        epoch: u64,
        base_id: u32,
        store: &mut MemDurableStore<TestKey>,
    ) -> (Vec<EpochVoter>, Roster) {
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
            let mut sink = StoreSink::new(store, TestKey(member * 100 + epoch as u32));
            let v = EpochVoter::initialize(
                member,
                layout,
                Zeroizing::new([(member as u8).wrapping_add(epoch as u8); 32]),
                Zeroizing::new([(member as u8).wrapping_add(99); 32]),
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
    fn sign_cert(
        voters: &mut [EpochVoter],
        store: &mut MemDurableStore<TestKey>,
        inst: [u8; 32],
        epoch: u64,
        vote_height: u32,
        prev_boundary: ChainDigest,
        chain_digest: ChainDigest,
        signer_indices: &[usize],
    ) -> FinalityCert {
        let payload = FinalityPayload {
            instance_id: inst,
            epoch,
            vote_height,
            prev_boundary,
            chain_digest,
        };
        let msg = payload.signing_digest();
        let mut votes = Vec::new();
        for &idx in signer_indices {
            let member = voters[idx].record().member;
            let mut sink = StoreSink::new(store, TestKey(member * 100 + epoch as u32));
            let vote = if chain_digest.handover_roster_digest.is_some() {
                voters[idx].close_epoch(&msg, &mut sink).unwrap()
            } else {
                let pos = crate::puncture::VotePosition {
                    height: vote_height,
                    view: 0,
                    kind: crate::puncture::VoteKind::Ratify,
                };
                voters[idx].vote(pos, Some(&msg), &mut sink).unwrap()
            };
            votes.push(vote);
        }
        FinalityCert { payload, votes }
    }

    /// Unpunctured secret state of each voter as first persisted, i.e. what a Byzantine
    /// validator that never punctures still holds.
    fn snapshots(
        voters: &[EpochVoter],
        store: &MemDurableStore<TestKey>,
        epoch: u64,
    ) -> Vec<VoterSecretState> {
        voters
            .iter()
            .map(|v| {
                let key = TestKey(v.record().member * 100 + epoch as u32);
                VoterSecretState::import(&store.get(key).unwrap().unwrap()).unwrap()
            })
            .collect()
    }

    /// Certificate signed from `snaps` without puncturing, so the same members can sign
    /// conflicting payloads at one position.
    #[allow(clippy::too_many_arguments)]
    fn forge_cert(
        voters: &[EpochVoter],
        snaps: &[VoterSecretState],
        inst: [u8; 32],
        epoch: u64,
        vote_height: u32,
        prev_boundary: ChainDigest,
        chain_digest: ChainDigest,
        signer_indices: &[usize],
    ) -> FinalityCert {
        let payload = FinalityPayload {
            instance_id: inst,
            epoch,
            vote_height,
            prev_boundary,
            chain_digest,
        };
        let msg = payload.signing_digest();
        let votes = signer_indices
            .iter()
            .map(|&i| {
                voters[i]
                    .adversarial_forge_from_state(&snaps[i], payload.vote_position(), &msg)
                    .unwrap()
            })
            .collect();
        FinalityCert { payload, votes }
    }

    fn spec_of(roster: &Roster) -> NextRosterSpec {
        NextRosterSpec {
            validators: roster.validators.clone(),
            stated_n: roster.n,
            q: roster.q,
            f: roster.f,
            c: roster.c,
        }
    }

    fn handover_block(height: u64, mut statements: Vec<Statement>, next: &Roster) -> BlockEntry {
        statements.push(Statement::Handover {
            next_epoch: next.epoch,
            next_roster_digest: next.digest(),
        });
        BlockEntry {
            height,
            statements,
            handover_roster_digest: Some(next.digest()),
        }
    }

    fn plain_block(height: u64, statements: Vec<Statement>) -> BlockEntry {
        BlockEntry {
            height,
            statements,
            handover_roster_digest: None,
        }
    }

    #[test]
    fn cross_epoch_auditor_convicts_disjoint_roster_erasing_commit_record_and_rule_w_unlocks() {
        let mut store = MemDurableStore::<TestKey>::new();
        let r1_id = [0x01; 32];
        let r2_id = [0x02; 32];
        let p1_id = [0x11; 32];
        let p2_id = [0x12; 32];

        // Disjoint rosters across Epoch 1 (members 10..13) and Epoch 2 (members 20..23) of R1!
        let (mut r1_e1_voters, r1_e1_roster) = make_cluster(r1_id, 1, 10, &mut store);
        let (mut r1_e2_voters, r1_e2_roster) = make_cluster(r1_id, 2, 20, &mut store);
        let (mut r2_voters, r2_roster) = make_cluster(r2_id, 1, 30, &mut store);
        let (mut p1_voters, p1_roster) = make_cluster(p1_id, 1, 40, &mut store);
        let (mut p2_voters, p2_roster) = make_cluster(p2_id, 1, 50, &mut store);

        let owner1_seed = [0xA1; 32];
        let owner2_seed = [0xA2; 32];
        let (_, sk1) = ml_dsa_65::KG::keygen_from_seed(&owner1_seed);
        let (_, sk2) = ml_dsa_65::KG::keygen_from_seed(&owner2_seed);

        let mut checkpoints = BTreeMap::new();
        checkpoints.insert(r1_id, ConsensusState::new(r1_e1_roster.clone(), ChainDigest::genesis()).unwrap());
        checkpoints.insert(r2_id, ConsensusState::new(r2_roster.clone(), ChainDigest::genesis()).unwrap());
        checkpoints.insert(p1_id, ConsensusState::new(p1_roster.clone(), ChainDigest::genesis()).unwrap());
        checkpoints.insert(p2_id, ConsensusState::new(p2_roster.clone(), ChainDigest::genesis()).unwrap());

        let mut rules = BTreeMap::new();
        for id in [r1_id, r2_id, p1_id, p2_id] {
            rules.insert(id, ThresholdRule::Quorum);
        }

        let mut desc = Descriptor {
            participants: vec![
                ParticipantLeg {
                    instance: p1_id,
                    object_id: keccak256(&[b"alice-deed"]),
                    version: 0,
                    max_lock_height: 10,
                    owner_vk: derive_cut_verify_key(&owner1_seed),
                    commit_effect_digest: keccak256(&[b"deed->bo"]),
                },
                ParticipantLeg {
                    instance: p2_id,
                    object_id: keccak256(&[b"bo-payment"]),
                    version: 0,
                    max_lock_height: 10,
                    owner_vk: derive_cut_verify_key(&owner2_seed),
                    commit_effect_digest: keccak256(&[b"pay->alice"]),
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
            sk1.try_sign_with_seed(&[0; 32], &tx_id, crate::commit::OWNER_DESCRIPTOR_CTX)
                .unwrap()
                .to_vec(),
            sk2.try_sign_with_seed(&[0; 32], &tx_id, crate::commit::OWNER_DESCRIPTOR_CTX)
                .unwrap()
                .to_vec(),
        ];
        assert_eq!(desc.validate(), Ok(tx_id));

        //Epoch 1 of R1 HONESTLY certifies `Commit(T)` at height 0 (< d = 2) and hands over at height 1 to Epoch 2!
        let mut r1_blocks = BlockLengthTree::empty();
        let mut r1_dict = KeyTriedDict::empty();
        r1_dict.insert(
            arbiter_record_dict_key(&tx_id),
            encode_arbiter_record(Outcome::Commit),
        );
        let blk0 = BlockEntry {
            height: 0,
            statements: vec![Statement::Decided {
                tx_id,
                outcome: Outcome::Commit,
            }],
            handover_roster_digest: None,
        };
        r1_blocks.append(blk0.clone());
        let next_digest = r1_e2_roster.digest();
        let blk1_hnd = BlockEntry {
            height: 1,
            statements: vec![Statement::Handover {
                next_epoch: 2,
                next_roster_digest: next_digest,
            }],
            handover_roster_digest: Some(next_digest),
        };
        r1_blocks.append(blk1_hnd.clone());
        let h1_boundary = ChainDigest {
            block_tree_root: r1_blocks.root(),
            block_count: r1_blocks.len(),
            state_dict_root: r1_dict.root(),
            handover_roster_digest: Some(next_digest),
        };
        let hnd_cert = sign_cert(
            &mut r1_e1_voters,
            &mut store,
            r1_id,
            1,
            1,
            ChainDigest::genesis(),
            h1_boundary,
            &[0, 1, 2],
        );
        let hnd_step = HandoverStep {
            from_state: desc.checkpoints[&r1_id].clone(),
            closing_cert: hnd_cert,
            closing_block: blk1_hnd.clone(),
            closing_block_proof: r1_blocks.prove(1).unwrap(),
            next_roster_spec: NextRosterSpec {
                validators: r1_e2_roster.validators.clone(),
                stated_n: 4,
                q: 3,
                f: 1,
                c: 0,
            },
            next_state: ConsensusState::new(r1_e2_roster.clone(), h1_boundary).unwrap(),
        };

        // Receipt A (retired epoch 1 via `ByBoundaryPath` in `H_1`): `Commit(T)`!
        let commit_receipt = SelfContainedReceipt {
            handovers: vec![hnd_step.clone()],
            receipt: StatementReceipt::ByBoundaryPath {
                recorded_step_index: 0,
                block: blk0.clone(),
                block_proof: r1_blocks.prove(0).unwrap(),
            },
        };

        // Now Epoch 2 (completely disjoint members 20..23!) is corrupt (> f = 1: members 20, 21, 22)
        // and certifies `Fail(T)` at height 2 (>= d = 2) against the inherited `Commit` record in `H_1`!
        let blk2_bad_fail = BlockEntry {
            height: 2,
            statements: vec![Statement::Decided {
                tx_id,
                outcome: Outcome::Fail,
            }],
            handover_roster_digest: None,
        };
        r1_blocks.append(blk2_bad_fail.clone());
        let d_e2_bad = ChainDigest {
            block_tree_root: r1_blocks.root(),
            block_count: r1_blocks.len(),
            state_dict_root: r1_dict.root(),
            handover_roster_digest: None,
        };
        let bad_e2_cert = sign_cert(
            &mut r1_e2_voters,
            &mut store,
            r1_id,
            2,
            1,
            h1_boundary,
            d_e2_bad,
            &[0, 1, 2],
        );
        let fail_receipt = SelfContainedReceipt {
            handovers: vec![hnd_step.clone()],
            receipt: StatementReceipt::ByLatestCert {
                cert: bad_e2_cert.clone(),
                block: blk2_bad_fail.clone(),
                block_proof: r1_blocks.prove(2).unwrap(),
            },
        };

        // Run the 9-case non-re-executing auditor: MUST convict Epoch 2 members {20, 21, 22} (Case 9)
        // and ZERO honest Epoch 1 members!
        let mut dict_openings = BTreeMap::new();
        dict_openings.insert(
            h1_boundary.hash(),
            DictOpening {
                value: Some(encode_arbiter_record(Outcome::Commit)),
                siblings: r1_dict.prove(&arbiter_record_dict_key(&tx_id)),
            },
        );
        let verdict = audit_disagreement(
            &desc.checkpoints[&r1_id],
            ThresholdRule::Quorum,
            &tx_id,
            Some(desc.r1_deadline_height),
            &commit_receipt,
            &fail_receipt,
            &AuditEvidenceBundle {
                dict_openings: dict_openings.clone(),
                block_openings: BTreeMap::new(),
            },
        )
        .unwrap();
        assert_eq!(verdict.epoch, 2);
        assert_eq!(verdict.audit_case, AuditCase::StatementAgainstInheritedRecord);
        assert_eq!(verdict.culprits, BTreeSet::from([20, 21, 22]));

        // Furthermore, turn this into a self-contained Rule W `ArbiterConviction` of `R1`
        // so that honest `R2` and locked participant `P2` can terminate cleanly on `Fail`
        // without deadlocking on `R1`!
        let r1_conviction = ArbiterConviction {
            walk_to_epoch: vec![hnd_step],
            fault: ConvictionEvidence::AgainstInheritedRecord {
                tx_id,
                is_r1: true,
                inherited_outcome: Outcome::Commit,
                boundary_opening: dict_openings[&h1_boundary.hash()].clone(),
                cert: bad_e2_cert,
                block: blk2_bad_fail,
                block_proof: r1_blocks.prove(2).unwrap(),
            },
        };

        // The conviction stands whichever slot of whichever transaction is being judged.
        for slot in [None, Some((tx_id, desc.r1_deadline_height)), Some(([0x5C; 32], 0))] {
            let v = verify_arbiter_conviction(
                &desc.checkpoints[&r1_id],
                ThresholdRule::Quorum,
                slot,
                &r1_conviction,
            )
            .unwrap();
            assert_eq!((v.epoch, v.culprits.clone()), (2, BTreeSet::from([20, 21, 22])));
        }

        let mut p1_eng = ParticipantEngine::new(p1_id, true);
        p1_eng.register_object(desc.participants[0].object_id, 0);
        let mut p2_eng = ParticipantEngine::new(p2_id, true);
        p2_eng.register_object(desc.participants[1].object_id, 0);
        p2_eng.lock(&desc).unwrap();

        // Honest R2 endorses `Fail` using Rule W conviction of R1!
        let mut r2_eng = ArbiterEngine::new(r2_id, true);
        let r2_stmt = r2_eng
            .endorse(
                &desc,
                Outcome::Fail,
                &[ArbiterSlotEvidence::RuleWConvicted(r1_conviction.clone())],
                None,
            )
            .unwrap();
        assert_eq!(
            r2_stmt,
            Statement::Endorsed {
                tx_id,
                outcome: Outcome::Fail
            }
        );
        let r2_d = ChainDigest {
            block_tree_root: r2_eng.blocks.root(),
            block_count: r2_eng.blocks.len(),
            state_dict_root: r2_eng.state_dict.root(),
            handover_roster_digest: None,
        };
        let r2_cert = sign_cert(
            &mut r2_voters,
            &mut store,
            r2_id,
            1,
            1,
            ChainDigest::genesis(),
            r2_d,
            &[0, 1, 2],
        );
        let r2_receipt = SelfContainedReceipt {
            handovers: Vec::new(),
            receipt: StatementReceipt::ByLatestCert {
                cert: r2_cert,
                block: r2_eng.blocks.get(0).unwrap().clone(),
                block_proof: r2_eng.blocks.prove(0).unwrap(),
            },
        };

        // Locked `P2` applies `Fail` cleanly using `[RuleWConvicted(R1), Certified(R2)]`!
        let applied = p2_eng
            .apply(
                &desc,
                Outcome::Fail,
                &[
                    ArbiterSlotEvidence::RuleWConvicted(r1_conviction),
                    ArbiterSlotEvidence::Certified(r2_receipt),
                ],
            )
            .unwrap();
        assert_eq!(
            applied,
            Statement::Applied {
                tx_id,
                outcome: Outcome::Fail
            }
        );
        assert!(p2_eng.objects[&desc.participants[1].object_id].active_lock.is_none());
        let _ = (&mut p1_voters, &mut p2_voters);
    }

    /// Exercises ALL 9 non-re-executing `AuditCase`s (Cases 1..9), verifies Rule W handover-fork
    /// detection & interior `(m, l, s)` panel unlocking, and proves `WrongHeight` cannot frame an
    /// honest `R_1` using a decision from a different transaction `tx_other`!
    #[test]
    fn all_nine_audit_cases_handover_fork_rule_w_and_anti_framing() {
        use crate::commit::{PanelVoteEvidence, verify_interior_panel_outcome};

        let mut store = MemDurableStore::<TestKey>::new();
        let r1_id = [0x71; 32];
        let r2_id = [0x72; 32];
        let r3_id = [0x73; 32];
        let p1_id = [0x81; 32];

        let (mut r1_e1, r1_r1) = make_cluster(r1_id, 1, 10, &mut store);
        let (mut r1_e2a, r1_r2a) = make_cluster(r1_id, 2, 20, &mut store);
        let (mut r1_e2b, r1_r2b) = make_cluster(r1_id, 2, 30, &mut store);
        let (mut r1_e3, r1_r3) = make_cluster(r1_id, 3, 40, &mut store);
        let (mut r2_e1, r2_r1) = make_cluster(r2_id, 1, 50, &mut store);
        let (_r3_e1, r3_r1) = make_cluster(r3_id, 1, 60, &mut store);
        let (_p1_e1, p1_r1) = make_cluster(p1_id, 1, 70, &mut store);

        // Save unpunctured snapshots of epoch-1 voters so we can construct Byzantine fork proofs.
        let r1_e1_snaps = snapshots(&r1_e1, &store, 1);

        let cp_r1 = ConsensusState::new(r1_r1.clone(), ChainDigest::genesis()).unwrap();
        let tx_id = keccak256(&[b"audit-target-tx"]);
        let tx_other = keccak256(&[b"honest-other-tx"]);

        // --- Case 1: TwoHeads (two distinct prev_boundary digests in epoch 1) ---
        let alt_prev = ChainDigest {
            block_tree_root: [0xFE; 32],
            block_count: 0,
            state_dict_root: KeyTriedDict::empty().root(),
            handover_roster_digest: None,
        };
        let d_a = ChainDigest {
            block_tree_root: [0x11; 32],
            block_count: 1,
            state_dict_root: KeyTriedDict::empty().root(),
            handover_roster_digest: None,
        };
        let cert_h1 = forge_cert(&r1_e1, &r1_e1_snaps, r1_id, 1, 1, ChainDigest::genesis(), d_a, &[0, 1, 2]);
        let cert_h2 = forge_cert(&r1_e1, &r1_e1_snaps, r1_id, 1, 1, alt_prev, d_a, &[1, 2, 3]);
        let v1 = verify_arbiter_conviction(
            &cp_r1,
            ThresholdRule::Quorum,
            Some((tx_id, 2)),
            &ArbiterConviction {
                walk_to_epoch: Vec::new(),
                fault: ConvictionEvidence::TwoHeads {
                    cert_a: cert_h1,
                    cert_b: cert_h2,
                },
            },
        )
        .unwrap();
        assert_eq!(v1.audit_case, AuditCase::TwoHeads);
        assert_eq!(v1.culprits, BTreeSet::from([11, 12]));

        // --- Case 2 & Rule W Handover Fork: NonCollinearChains across two conflicting handovers ---
        let mut blks_a = BlockLengthTree::empty();
        let mut dict_a = KeyTriedDict::empty();
        dict_a.insert(arbiter_record_dict_key(&tx_id), encode_arbiter_record(Outcome::Commit));
        let blk_a0 = BlockEntry {
            height: 0,
            statements: vec![Statement::Decided { tx_id, outcome: Outcome::Commit }],
            handover_roster_digest: None,
        };
        blks_a.append(blk_a0.clone());
        let blk_a1 = BlockEntry {
            height: 1,
            statements: vec![Statement::Handover {
                next_epoch: 2,
                next_roster_digest: r1_r2a.digest(),
            }],
            handover_roster_digest: Some(r1_r2a.digest()),
        };
        blks_a.append(blk_a1.clone());
        let h_e1_a = ChainDigest {
            block_tree_root: blks_a.root(),
            block_count: blks_a.len(),
            state_dict_root: dict_a.root(),
            handover_roster_digest: Some(r1_r2a.digest()),
        };
        let cert_hnd_a = forge_cert(
            &r1_e1, &r1_e1_snaps, r1_id, 1, 1, ChainDigest::genesis(), h_e1_a, &[0, 1, 2],
        );

        let mut blks_b = BlockLengthTree::empty();
        let mut dict_b = KeyTriedDict::empty();
        dict_b.insert(arbiter_record_dict_key(&tx_id), encode_arbiter_record(Outcome::Fail));
        let blk_b0 = BlockEntry {
            height: 0,
            statements: vec![Statement::Decided { tx_id, outcome: Outcome::Fail }],
            handover_roster_digest: None,
        };
        blks_b.append(blk_b0.clone());
        let blk_b1 = BlockEntry {
            height: 1,
            statements: vec![Statement::Handover {
                next_epoch: 2,
                next_roster_digest: r1_r2b.digest(),
            }],
            handover_roster_digest: Some(r1_r2b.digest()),
        };
        blks_b.append(blk_b1.clone());
        let h_e1_b = ChainDigest {
            block_tree_root: blks_b.root(),
            block_count: blks_b.len(),
            state_dict_root: dict_b.root(),
            handover_roster_digest: Some(r1_r2b.digest()),
        };
        let cert_hnd_b = forge_cert(
            &r1_e1, &r1_e1_snaps, r1_id, 1, 1, ChainDigest::genesis(), h_e1_b, &[1, 2, 3],
        );

        let step_a = HandoverStep {
            from_state: cp_r1.clone(),
            closing_cert: cert_hnd_a.clone(),
            closing_block: blk_a1.clone(),
            closing_block_proof: blks_a.prove(1).unwrap(),
            next_roster_spec: NextRosterSpec {
                validators: r1_r2a.validators.clone(),
                stated_n: 4,
                q: 3,
                f: 1,
                c: 0,
            },
            next_state: ConsensusState::new(r1_r2a.clone(), h_e1_a).unwrap(),
        };
        let step_b = HandoverStep {
            from_state: cp_r1.clone(),
            closing_cert: cert_hnd_b.clone(),
            closing_block: blk_b1.clone(),
            closing_block_proof: blks_b.prove(1).unwrap(),
            next_roster_spec: NextRosterSpec {
                validators: r1_r2b.validators.clone(),
                stated_n: 4,
                q: 3,
                f: 1,
                c: 0,
            },
            next_state: ConsensusState::new(r1_r2b.clone(), h_e1_b).unwrap(),
        };
        let fork_commit_rcpt = SelfContainedReceipt {
            handovers: vec![step_a.clone()],
            receipt: StatementReceipt::ByBoundaryPath {
                recorded_step_index: 0,
                block: blk_a0.clone(),
                block_proof: blks_a.prove(0).unwrap(),
            },
        };
        let fork_fail_rcpt = SelfContainedReceipt {
            handovers: vec![step_b],
            receipt: StatementReceipt::ByBoundaryPath {
                recorded_step_index: 0,
                block: blk_b0.clone(),
                block_proof: blks_b.prove(0).unwrap(),
            },
        };
        let v_fork = audit_disagreement(
            &cp_r1,
            ThresholdRule::Quorum,
            &tx_id,
            Some(2),
            &fork_commit_rcpt,
            &fork_fail_rcpt,
            &AuditEvidenceBundle {
                dict_openings: BTreeMap::new(),
                block_openings: BTreeMap::new(),
            },
        )
        .unwrap();
        assert_eq!(v_fork.epoch, 1);
        assert_eq!(v_fork.audit_case, AuditCase::NonCollinearChains);
        assert_eq!(v_fork.culprits, BTreeSet::from([11, 12]));

        // Rule W handover-fork conviction directly verifies via `NonCollinear`:
        let fork_conviction = ArbiterConviction {
            walk_to_epoch: Vec::new(),
            fault: ConvictionEvidence::NonCollinear {
                cert_a: cert_hnd_a.clone(),
                cert_b: cert_hnd_b,
                divergent_blocks: Some((
                    0,
                    blk_a0.clone(),
                    blks_a.prove(0).unwrap(),
                    blk_b0.clone(),
                    blks_b.prove(0).unwrap(),
                )),
            },
        };
        let v2 = verify_arbiter_conviction(&cp_r1, ThresholdRule::Quorum, Some((tx_id, 2)), &fork_conviction).unwrap();
        assert_eq!(v2.audit_case, AuditCase::NonCollinearChains);

        // --- Case 3: PastHandover (extending block_count past closing handover cert) ---
        let mut blks_ext = blks_a.clone();
        blks_ext.append(BlockEntry {
            height: 2,
            statements: Vec::new(),
            handover_roster_digest: None,
        });
        let d_ext = ChainDigest {
            block_tree_root: blks_ext.root(),
            block_count: blks_ext.len(),
            state_dict_root: dict_a.root(),
            handover_roster_digest: None,
        };
        let cert_ext = forge_cert(&r1_e1, &r1_e1_snaps, r1_id, 1, 2, ChainDigest::genesis(), d_ext, &[1, 2, 3]);
        let v3 = verify_arbiter_conviction(
            &cp_r1,
            ThresholdRule::Quorum,
            Some((tx_id, 2)),
            &ArbiterConviction {
                walk_to_epoch: Vec::new(),
                fault: ConvictionEvidence::PastHandover {
                    handover_cert: cert_hnd_a.clone(),
                    extension_cert: cert_ext,
                },
            },
        )
        .unwrap();
        assert_eq!(v3.audit_case, AuditCase::PastHandover);
        assert_eq!(v3.culprits, BTreeSet::from([11, 12]));

        // --- Case 4: TwoSuccessors (single block naming 2 distinct Handover statements) ---
        let mut blks_2s = BlockLengthTree::empty();
        let blk_2s = BlockEntry {
            height: 0,
            statements: vec![
                Statement::Handover { next_epoch: 2, next_roster_digest: r1_r2a.digest() },
                Statement::Handover { next_epoch: 2, next_roster_digest: r1_r2b.digest() },
            ],
            handover_roster_digest: None,
        };
        blks_2s.append(blk_2s.clone());
        let d_2s = ChainDigest {
            block_tree_root: blks_2s.root(),
            block_count: blks_2s.len(),
            state_dict_root: KeyTriedDict::empty().root(),
            handover_roster_digest: None,
        };
        let cert_2s = forge_cert(&r1_e1, &r1_e1_snaps, r1_id, 1, 3, ChainDigest::genesis(), d_2s, &[0, 1, 2]);
        let v4 = verify_arbiter_conviction(
            &cp_r1,
            ThresholdRule::Quorum,
            Some((tx_id, 2)),
            &ArbiterConviction {
                walk_to_epoch: Vec::new(),
                fault: ConvictionEvidence::TwoSuccessors {
                    cert: cert_2s,
                    block: blk_2s,
                    block_proof: blks_2s.prove(0).unwrap(),
                },
            },
        )
        .unwrap();
        assert_eq!(v4.audit_case, AuditCase::TwoSuccessors);

        // --- Case 5: BothIncompatibleStatements in same epoch ---
        let cert_c_only = forge_cert(
            &r1_e1,
            &r1_e1_snaps,
            r1_id,
            1,
            4,
            ChainDigest::genesis(),
            ChainDigest {
                block_tree_root: blks_a.root(),
                block_count: blks_a.len(),
                state_dict_root: dict_a.root(),
                handover_roster_digest: None,
            },
            &[0, 1, 2],
        );
        let cert_f_only = forge_cert(
            &r1_e1,
            &r1_e1_snaps,
            r1_id,
            1,
            4,
            ChainDigest::genesis(),
            ChainDigest {
                block_tree_root: blks_b.root(),
                block_count: blks_b.len(),
                state_dict_root: dict_b.root(),
                handover_roster_digest: None,
            },
            &[1, 2, 3],
        );
        let v5 = verify_arbiter_conviction(
            &cp_r1,
            ThresholdRule::Quorum,
            Some((tx_id, 2)),
            &ArbiterConviction {
                walk_to_epoch: Vec::new(),
                fault: ConvictionEvidence::BothOutcomes {
                    tx_id,
                    is_r1: true,
                    cert_commit: cert_c_only,
                    block_commit: blk_a0.clone(),
                    proof_commit: blks_a.prove(0).unwrap(),
                    cert_fail: cert_f_only,
                    block_fail: blk_b0.clone(),
                    proof_fail: blks_b.prove(0).unwrap(),
                },
            },
        )
        .unwrap();
        assert_eq!(v5.audit_case, AuditCase::BothIncompatibleStatements);
        assert_eq!(v5.culprits, BTreeSet::from([11, 12]));

        // --- Case 6: WrongHeightAgainstDeadline + Anti-Framing check ---
        let mut blks_wh = BlockLengthTree::empty();
        blks_wh.append(BlockEntry { height: 0, statements: Vec::new(), handover_roster_digest: None });
        blks_wh.append(BlockEntry { height: 1, statements: Vec::new(), handover_roster_digest: None });
        let blk_late_commit = BlockEntry {
            height: 2, // == d = 2, illegal for Commit of tx_id, but LEGAL for tx_other with d=10!
            statements: vec![
                Statement::Decided { tx_id, outcome: Outcome::Commit },
                Statement::Decided { tx_id: tx_other, outcome: Outcome::Commit },
            ],
            handover_roster_digest: None,
        };
        blks_wh.append(blk_late_commit.clone());
        let d_wh = ChainDigest {
            block_tree_root: blks_wh.root(),
            block_count: blks_wh.len(),
            state_dict_root: KeyTriedDict::empty().root(),
            handover_roster_digest: None,
        };
        let cert_wh = forge_cert(&r1_e1, &r1_e1_snaps, r1_id, 1, 5, ChainDigest::genesis(), d_wh, &[0, 1, 2]);
        let v6 = verify_arbiter_conviction(
            &cp_r1,
            ThresholdRule::Quorum,
            Some((tx_id, 2)),
            &ArbiterConviction {
                walk_to_epoch: Vec::new(),
                fault: ConvictionEvidence::WrongHeight {
                    tx_id,
                    outcome: Outcome::Commit,
                    cert: cert_wh.clone(),
                    block: blk_late_commit.clone(),
                    block_proof: blks_wh.prove(2).unwrap(),
                },
            },
        )
        .unwrap();
        assert_eq!(v6.audit_case, AuditCase::WrongHeightAgainstDeadline);
        // ANTI-FRAMING: Using `tx_other`'s Commit at height 2 MUST NOT convict R1 against `tx_id`'s deadline d = 2!
        assert_eq!(
            verify_arbiter_conviction(
                &cp_r1,
                ThresholdRule::Quorum,
                Some((tx_id, 2)),
                &ArbiterConviction {
                    walk_to_epoch: Vec::new(),
                    fault: ConvictionEvidence::WrongHeight {
                        tx_id: tx_other,
                        outcome: Outcome::Commit,
                        cert: cert_wh.clone(),
                        block: blk_late_commit.clone(),
                        block_proof: blks_wh.prove(2).unwrap(),
                    },
                },
            ),
            Err(WitnessError::InvalidConviction)
        );

        // --- Case 7: MissingRecordAtStatementDigest ---
        let empty_dict = KeyTriedDict::empty();
        let v7 = verify_arbiter_conviction(
            &cp_r1,
            ThresholdRule::Quorum,
            Some((tx_id, 2)),
            &ArbiterConviction {
                walk_to_epoch: Vec::new(),
                fault: ConvictionEvidence::MissingRecord {
                    tx_id,
                    is_r1: true,
                    outcome: Outcome::Commit,
                    cert: cert_wh,
                    block: blk_late_commit,
                    block_proof: blks_wh.prove(2).unwrap(),
                    dict_opening: DictOpening {
                        value: None,
                        siblings: empty_dict.prove(&arbiter_record_dict_key(&tx_id)),
                    },
                },
            },
        )
        .unwrap();
        assert_eq!(v7.audit_case, AuditCase::MissingRecordAtStatementDigest);

        // --- Case 8: RecordLostAcrossEpoch (3-epoch walk: e1 records Commit -> e2 drops record -> e3 certifies Fail) ---
        // Epoch 2a drops `tx_id` from state_dict and hands over to Epoch 3!
        let mut blks_3ep = blks_a.clone();
        let blk_e2_drop = BlockEntry {
            height: 2,
            statements: vec![Statement::Handover {
                next_epoch: 3,
                next_roster_digest: r1_r3.digest(),
            }],
            handover_roster_digest: Some(r1_r3.digest()),
        };
        blks_3ep.append(blk_e2_drop.clone());
        let h_e2_lost = ChainDigest {
            block_tree_root: blks_3ep.root(),
            block_count: blks_3ep.len(),
            state_dict_root: empty_dict.root(), // DROPPED Commit record!
            handover_roster_digest: Some(r1_r3.digest()),
        };
        let cert_e2_hnd = sign_cert(&mut r1_e2a, &mut store, r1_id, 2, 1, h_e1_a, h_e2_lost, &[0, 1, 2]);
        let step_e2 = HandoverStep {
            from_state: step_a.next_state.clone(),
            closing_cert: cert_e2_hnd.clone(),
            closing_block: blk_e2_drop,
            closing_block_proof: blks_3ep.prove(2).unwrap(),
            next_roster_spec: NextRosterSpec {
                validators: r1_r3.validators.clone(),
                stated_n: 4,
                q: 3,
                f: 1,
                c: 0,
            },
            next_state: ConsensusState::new(r1_r3.clone(), h_e2_lost).unwrap(),
        };
        let blk_e3_fail = BlockEntry {
            height: 3,
            statements: vec![Statement::Decided { tx_id, outcome: Outcome::Fail }],
            handover_roster_digest: None,
        };
        blks_3ep.append(blk_e3_fail.clone());
        let d_e3_fail = ChainDigest {
            block_tree_root: blks_3ep.root(),
            block_count: blks_3ep.len(),
            state_dict_root: empty_dict.root(),
            handover_roster_digest: None,
        };
        let cert_e3_fail = sign_cert(&mut r1_e3, &mut store, r1_id, 3, 1, h_e2_lost, d_e3_fail, &[0, 1, 2]);
        let e3_fail_rcpt = SelfContainedReceipt {
            handovers: vec![step_a.clone(), step_e2],
            receipt: StatementReceipt::ByLatestCert {
                cert: cert_e3_fail,
                block: blk_e3_fail,
                block_proof: blks_3ep.prove(3).unwrap(),
            },
        };
        let mut dict_openings = BTreeMap::new();
        dict_openings.insert(
            h_e1_a.hash(),
            DictOpening {
                value: Some(encode_arbiter_record(Outcome::Commit)),
                siblings: dict_a.prove(&arbiter_record_dict_key(&tx_id)),
            },
        );
        dict_openings.insert(
            h_e2_lost.hash(),
            DictOpening {
                value: None,
                siblings: empty_dict.prove(&arbiter_record_dict_key(&tx_id)),
            },
        );
        let v8 = audit_disagreement(
            &cp_r1,
            ThresholdRule::Quorum,
            &tx_id,
            Some(2),
            &fork_commit_rcpt,
            &e3_fail_rcpt,
            &AuditEvidenceBundle {
                dict_openings: dict_openings.clone(),
                block_openings: BTreeMap::new(),
            },
        )
        .unwrap();
        assert_eq!(v8.epoch, 2);
        assert_eq!(v8.audit_case, AuditCase::RecordLostAcrossEpoch);
        assert_eq!(v8.culprits, BTreeSet::from([20, 21, 22]));

        // Also verify standalone `ConvictionEvidence::RecordLost` at epoch 2:
        let v8_conv = verify_arbiter_conviction(
            &cp_r1,
            ThresholdRule::Quorum,
            Some((tx_id, 2)),
            &ArbiterConviction {
                walk_to_epoch: vec![step_a],
                fault: ConvictionEvidence::RecordLost {
                    tx_id,
                    outcome: Outcome::Commit,
                    boundary_opening: dict_openings[&h_e1_a.hash()].clone(),
                    cert: cert_e2_hnd,
                    cert_opening: dict_openings[&h_e2_lost.hash()].clone(),
                },
            },
        )
        .unwrap();
        assert_eq!(v8_conv.epoch, 2);
        assert_eq!(v8_conv.audit_case, AuditCase::RecordLostAcrossEpoch);

        // --- Interior (m=3, l=2, s=3) Panel Quorum with Rule W Handover-Fork Conviction ---
        let owner_seed = [0xC1; 32];
        let (_, owner_sk) = ml_dsa_65::KG::keygen_from_seed(&owner_seed);
        let mut cps = BTreeMap::new();
        cps.insert(p1_id, ConsensusState::new(p1_r1, ChainDigest::genesis()).unwrap());
        cps.insert(r1_id, cp_r1);
        cps.insert(r2_id, ConsensusState::new(r2_r1, ChainDigest::genesis()).unwrap());
        cps.insert(r3_id, ConsensusState::new(r3_r1, ChainDigest::genesis()).unwrap());
        let mut rules = BTreeMap::new();
        for id in [p1_id, r1_id, r2_id, r3_id] {
            rules.insert(id, ThresholdRule::Quorum);
        }
        let mut panel_desc = Descriptor {
            participants: vec![ParticipantLeg {
                instance: p1_id,
                object_id: keccak256(&[b"panel-obj"]),
                version: 0,
                max_lock_height: 10,
                owner_vk: derive_cut_verify_key(&owner_seed),
                commit_effect_digest: keccak256(&[b"panel-eff"]),
            }],
            arbiters: vec![r1_id, r2_id, r3_id],
            r1_deadline_height: 2,
            checkpoints: cps,
            threshold_rules: rules,
            owner_signatures: Vec::new(),
        };
        let panel_tx_id = panel_desc.tx_id();
        panel_desc.owner_signatures = vec![
            owner_sk
                .try_sign_with_seed(&[0; 32], &panel_tx_id, crate::commit::OWNER_DESCRIPTOR_CTX)
                .unwrap()
                .to_vec(),
        ];
        // R2 signs Endorsed(Fail), R1 is Rule-W-convicted of handover fork -> 2 of 3 panel quorum (l=2, s=3) passes!
        let mut r2_blks = BlockLengthTree::empty();
        let mut r2_dict = KeyTriedDict::empty();
        r2_dict.insert(arbiter_record_dict_key(&panel_tx_id), encode_arbiter_record(Outcome::Fail));
        let r2_blk0 = BlockEntry {
            height: 0,
            statements: vec![Statement::Endorsed {
                tx_id: panel_tx_id,
                outcome: Outcome::Fail,
            }],
            handover_roster_digest: None,
        };
        r2_blks.append(r2_blk0.clone());
        let r2_d0 = ChainDigest {
            block_tree_root: r2_blks.root(),
            block_count: r2_blks.len(),
            state_dict_root: r2_dict.root(),
            handover_roster_digest: None,
        };
        let r2_cert = sign_cert(&mut r2_e1, &mut store, r2_id, 1, 1, ChainDigest::genesis(), r2_d0, &[0, 1, 2]);
        let mut panel_votes = BTreeMap::new();
        panel_votes.insert(r1_id, PanelVoteEvidence::RuleWConvicted(fork_conviction));
        panel_votes.insert(
            r2_id,
            PanelVoteEvidence::SignedAccept(SelfContainedReceipt {
                handovers: Vec::new(),
                receipt: StatementReceipt::ByLatestCert {
                    cert: r2_cert,
                    block: r2_blk0,
                    block_proof: r2_blks.prove(0).unwrap(),
                },
            }),
        );
        assert_eq!(
            verify_interior_panel_outcome(&panel_desc, 2, 3, Outcome::Fail, &panel_votes, None, true),
            Ok(())
        );
        // Without Rule W enabled, the same panel vote set fails with InvalidConviction!
        assert_eq!(
            verify_interior_panel_outcome(&panel_desc, 2, 3, Outcome::Fail, &panel_votes, None, false),
            Err(WitnessError::InvalidConviction)
        );
        let _ = (&mut r1_e1, &mut r1_e2b);
    }

    /// `X` sits in slot `R_2` of the judged transaction, but equivocated as `R_1` of another
    /// one. Rule W convicts the instance, so its slot is a wildcard; an honest `R_1` still
    /// cannot be accused with a decision it made for some other transaction.
    #[test]
    fn rule_w_convicts_equivocation_on_any_transaction_in_either_role_and_never_frames_r1() {
        let mut store = MemDurableStore::<TestKey>::new();
        let r1_id = [0x91; 32];
        let x_id = [0x92; 32];
        let p_id = [0x93; 32];
        let (mut r1_voters, r1_roster) = make_cluster(r1_id, 1, 10, &mut store);
        let (x_voters, x_roster) = make_cluster(x_id, 1, 20, &mut store);
        let (_p_voters, p_roster) = make_cluster(p_id, 1, 30, &mut store);
        let x_snaps = snapshots(&x_voters, &store, 1);
        let genesis = ChainDigest::genesis();

        let owner_seed = [0xD1; 32];
        let (_, owner_sk) = ml_dsa_65::KG::keygen_from_seed(&owner_seed);
        let mut checkpoints = BTreeMap::new();
        let mut rules = BTreeMap::new();
        for (id, roster) in [(r1_id, r1_roster), (x_id, x_roster), (p_id, p_roster)] {
            checkpoints.insert(id, ConsensusState::new(roster, genesis).unwrap());
            rules.insert(id, ThresholdRule::Quorum);
        }
        let mut desc = Descriptor {
            participants: vec![ParticipantLeg {
                instance: p_id,
                object_id: keccak256(&[b"object"]),
                version: 0,
                max_lock_height: 10,
                owner_vk: derive_cut_verify_key(&owner_seed),
                commit_effect_digest: keccak256(&[b"effect"]),
            }],
            arbiters: vec![r1_id, x_id],
            r1_deadline_height: 0,
            checkpoints,
            threshold_rules: rules,
            owner_signatures: Vec::new(),
        };
        let tx_id = desc.tx_id();
        desc.owner_signatures = vec![
            owner_sk
                .try_sign_with_seed(&[0; 32], &tx_id, crate::commit::OWNER_DESCRIPTOR_CTX)
                .unwrap()
                .to_vec(),
        ];
        let cp_r1 = desc.checkpoints[&r1_id].clone();
        let cp_x = desc.checkpoints[&x_id].clone();
        let tx_other = keccak256(&[b"some-other-transaction"]);

        // `X` certifies both outcomes of `tx_other`, on two chains, with `stmt` as its statement kind.
        let both_outcomes = |as_r1: bool| {
            let stmt = |outcome| expected_arbiter_stmt(as_r1, tx_other, outcome);
            let mut chain_c = BlockLengthTree::empty();
            chain_c.append(plain_block(0, vec![stmt(Outcome::Commit)]));
            let mut chain_f = BlockLengthTree::empty();
            chain_f.append(plain_block(0, vec![stmt(Outcome::Fail)]));
            let empty = KeyTriedDict::empty();
            let cert = |chain: &BlockLengthTree, signers: &[usize]| {
                forge_cert(
                    &x_voters,
                    &x_snaps,
                    x_id,
                    1,
                    1,
                    genesis,
                    ChainDigest::of(chain, &empty, None),
                    signers,
                )
            };
            ConvictionEvidence::BothOutcomes {
                tx_id: tx_other,
                is_r1: as_r1,
                cert_commit: cert(&chain_c, &[0, 1, 2]),
                block_commit: chain_c.get(0).unwrap().clone(),
                proof_commit: chain_c.prove(0).unwrap(),
                cert_fail: cert(&chain_f, &[1, 2, 3]),
                block_fail: chain_f.get(0).unwrap().clone(),
                proof_fail: chain_f.prove(0).unwrap(),
            }
        };
        let convict = |fault: ConvictionEvidence, slot: Option<(Hash, u64)>| {
            verify_arbiter_conviction(
                &cp_x,
                ThresholdRule::Quorum,
                slot,
                &ArbiterConviction {
                    walk_to_epoch: Vec::new(),
                    fault,
                },
            )
        };
        for as_r1 in [true, false] {
            for slot in [None, Some((tx_id, desc.r1_deadline_height))] {
                let verdict = convict(both_outcomes(as_r1), slot).unwrap();
                assert_eq!(verdict.audit_case, AuditCase::BothIncompatibleStatements);
                assert_eq!(verdict.culprits, BTreeSet::from([21, 22]));
            }
        }
        // The role named in the evidence has to be the one the certified statements show.
        let ConvictionEvidence::BothOutcomes {
            tx_id: t,
            cert_commit,
            block_commit,
            proof_commit,
            cert_fail,
            block_fail,
            proof_fail,
            ..
        } = both_outcomes(true)
        else {
            unreachable!()
        };
        assert_eq!(
            convict(
                ConvictionEvidence::BothOutcomes {
                    tx_id: t,
                    is_r1: false,
                    cert_commit: cert_commit.clone(),
                    block_commit: block_commit.clone(),
                    proof_commit: proof_commit.clone(),
                    cert_fail,
                    block_fail,
                    proof_fail,
                },
                None,
            ),
            Err(WitnessError::InvalidConviction)
        );
        // Same instance, one certificate: `Decided(tx_other, Commit)` with no record behind it.
        let missing_record = ConvictionEvidence::MissingRecord {
            tx_id: tx_other,
            is_r1: true,
            outcome: Outcome::Commit,
            cert: cert_commit,
            block: block_commit,
            block_proof: proof_commit,
            dict_opening: DictOpening {
                value: None,
                siblings: KeyTriedDict::empty().prove(&arbiter_record_dict_key(&tx_other)),
            },
        };
        assert_eq!(
            convict(missing_record, None).unwrap().audit_case,
            AuditCase::MissingRecordAtStatementDigest
        );

        // Honest `R_1` fails the transaction at its deadline, then commits `tx_other`.
        let mut r1_eng = ArbiterEngine::new(r1_id, true);
        assert_eq!(
            r1_eng.r1_fail(&desc).unwrap(),
            Statement::Decided {
                tx_id,
                outcome: Outcome::Fail
            }
        );
        let r1_cert = sign_cert(
            &mut r1_voters,
            &mut store,
            r1_id,
            1,
            1,
            genesis,
            ChainDigest::of(&r1_eng.blocks, &r1_eng.state_dict, None),
            &[0, 1, 2],
        );
        let r1_receipt = SelfContainedReceipt {
            handovers: Vec::new(),
            receipt: StatementReceipt::ByLatestCert {
                cert: r1_cert,
                block: r1_eng.blocks.get(0).unwrap().clone(),
                block_proof: r1_eng.blocks.prove(0).unwrap(),
            },
        };
        r1_eng.state_dict.insert(
            arbiter_record_dict_key(&tx_other),
            encode_arbiter_record(Outcome::Commit),
        );
        r1_eng.blocks.append(plain_block(
            1,
            vec![Statement::Decided {
                tx_id: tx_other,
                outcome: Outcome::Commit,
            }],
        ));
        let r1_later_cert = sign_cert(
            &mut r1_voters,
            &mut store,
            r1_id,
            1,
            2,
            genesis,
            ChainDigest::of(&r1_eng.blocks, &r1_eng.state_dict, None),
            &[0, 1, 2],
        );
        let other_commit_block = r1_eng.blocks.get(1).unwrap().clone();
        let accuse_r1 = |fault: ConvictionEvidence, slot: Option<(Hash, u64)>| {
            verify_arbiter_conviction(
                &cp_r1,
                ThresholdRule::Quorum,
                slot,
                &ArbiterConviction {
                    walk_to_epoch: Vec::new(),
                    fault,
                },
            )
        };
        let wrong_height = |named_tx: Hash| ConvictionEvidence::WrongHeight {
            tx_id: named_tx,
            outcome: Outcome::Commit,
            cert: r1_later_cert.clone(),
            block: other_commit_block.clone(),
            block_proof: r1_eng.blocks.prove(1).unwrap(),
        };
        // `tx_other`'s `Commit` sits at height 1 >= 0, the deadline of `tx_id`. That says
        // nothing: the deadline of `tx_other` is not this one.
        for (named_tx, slot) in [
            (tx_other, Some((tx_id, desc.r1_deadline_height))),
            (tx_id, Some((tx_id, desc.r1_deadline_height))),
            (tx_other, None),
            (tx_other, Some((tx_other, 5))),
        ] {
            assert_eq!(
                accuse_r1(wrong_height(named_tx), slot),
                Err(WitnessError::InvalidConviction),
                "{slot:?}"
            );
        }
        // Nor do its two honest decisions on two transactions add up to both outcomes of one.
        let honest_pair = ConvictionEvidence::BothOutcomes {
            tx_id,
            is_r1: true,
            cert_commit: r1_later_cert.clone(),
            block_commit: other_commit_block.clone(),
            proof_commit: r1_eng.blocks.prove(1).unwrap(),
            cert_fail: r1_later_cert.clone(),
            block_fail: r1_eng.blocks.get(0).unwrap().clone(),
            proof_fail: r1_eng.blocks.prove(0).unwrap(),
        };
        assert_eq!(accuse_r1(honest_pair, None), Err(WitnessError::InvalidConviction));

        // The participant terminates on `[Certified(R_1), RuleWConvicted(X)]`.
        let phi = [
            ArbiterSlotEvidence::Certified(r1_receipt),
            ArbiterSlotEvidence::RuleWConvicted(ArbiterConviction {
                walk_to_epoch: Vec::new(),
                fault: both_outcomes(true),
            }),
        ];
        let mut strict = ParticipantEngine::new(p_id, false);
        strict.register_object(desc.participants[0].object_id, 0);
        strict.lock(&desc).unwrap();
        assert_eq!(
            strict.apply(&desc, Outcome::Fail, &phi),
            Err(WitnessError::InvalidConviction)
        );
        let mut participant = ParticipantEngine::new(p_id, true);
        participant.register_object(desc.participants[0].object_id, 0);
        participant.lock(&desc).unwrap();
        assert_eq!(
            participant.apply(&desc, Outcome::Fail, &phi),
            Ok(Statement::Applied {
                tx_id,
                outcome: Outcome::Fail
            })
        );
        assert!(participant.objects[&desc.participants[0].object_id].active_lock.is_none());
    }

    /// `AuditCase::PastHandover` reached through `audit_disagreement` at both of its sites:
    /// two handovers of one epoch at unequal lengths, and a certificate of an epoch that runs
    /// past that epoch's own recorded handover.
    #[test]
    fn audit_disagreement_reports_past_handover_and_names_only_the_double_signers() {
        let mut store = MemDurableStore::<TestKey>::new();
        let inst = [0xE1; 32];
        let (e1_voters, e1_roster) = make_cluster(inst, 1, 10, &mut store);
        let (mut e2a_voters, e2a_roster) = make_cluster(inst, 2, 20, &mut store);
        let (_e2b_voters, e2b_roster) = make_cluster(inst, 2, 30, &mut store);
        let e1_snaps = snapshots(&e1_voters, &store, 1);
        let genesis = ChainDigest::genesis();
        let checkpoint = ConsensusState::new(e1_roster, genesis).unwrap();
        let tx_id = keccak256(&[b"endorsed-both-ways"]);
        let endorsed = |outcome| Statement::Endorsed { tx_id, outcome };
        let key = arbiter_record_dict_key(&tx_id);
        let record = |outcome| {
            let mut dict = KeyTriedDict::empty();
            dict.insert(key, encode_arbiter_record(outcome));
            dict
        };
        let step = |blocks: &BlockLengthTree, dict: &KeyTriedDict, next: &Roster, signers: &[usize]| {
            let boundary = ChainDigest::of(blocks, dict, Some(next.digest()));
            let tip = blocks.len() - 1;
            HandoverStep {
                from_state: checkpoint.clone(),
                closing_cert: forge_cert(&e1_voters, &e1_snaps, inst, 1, 1, genesis, boundary, signers),
                closing_block: blocks.get(tip).unwrap().clone(),
                closing_block_proof: blocks.prove(tip).unwrap(),
                next_roster_spec: spec_of(next),
                next_state: ConsensusState::new(next.clone(), boundary).unwrap(),
            }
        };
        let audit = |commit: &SelfContainedReceipt, fail: &SelfContainedReceipt, bundle: AuditEvidenceBundle| {
            audit_disagreement(&checkpoint, ThresholdRule::Quorum, &tx_id, None, commit, fail, &bundle)
        };
        let no_openings = || AuditEvidenceBundle {
            dict_openings: BTreeMap::new(),
            block_openings: BTreeMap::new(),
        };

        // Epoch 1 as recorded: block 0 endorses `Commit`, block 1 hands over to roster 2a.
        let mut short = BlockLengthTree::empty();
        short.append(plain_block(0, vec![endorsed(Outcome::Commit)]));
        short.append(handover_block(1, Vec::new(), &e2a_roster));
        let step_short = step(&short, &record(Outcome::Commit), &e2a_roster, &[0, 1, 2]);
        let commit_in_short = SelfContainedReceipt {
            handovers: vec![step_short.clone()],
            receipt: StatementReceipt::ByBoundaryPath {
                recorded_step_index: 0,
                block: short.get(0).unwrap().clone(),
                block_proof: short.prove(0).unwrap(),
            },
        };

        // Site 1: a second handover of epoch 1, one block longer, to roster 2b.
        let second_handover = |mut blocks: BlockLengthTree| {
            blocks.append(handover_block(2, vec![endorsed(Outcome::Fail)], &e2b_roster));
            let step_long = step(&blocks, &record(Outcome::Fail), &e2b_roster, &[1, 2, 3]);
            let long_digest = step_long.closing_cert.payload.chain_digest;
            let receipt = SelfContainedReceipt {
                handovers: vec![step_long],
                receipt: StatementReceipt::ByBoundaryPath {
                    recorded_step_index: 0,
                    block: blocks.get(2).unwrap().clone(),
                    block_proof: blocks.prove(2).unwrap(),
                },
            };
            let mut bundle = no_openings();
            bundle.block_openings.insert(
                (long_digest.hash(), 1),
                (blocks.get(1).unwrap().clone(), blocks.prove(1).unwrap()),
            );
            (receipt, bundle)
        };
        let (fail_past, opening_past) = second_handover(short.clone());
        for bundle in [opening_past, no_openings()] {
            let verdict = audit(&commit_in_short, &fail_past, bundle).unwrap();
            assert_eq!((verdict.epoch, verdict.audit_case), (1, AuditCase::PastHandover));
            assert_eq!(verdict.culprits, BTreeSet::from([11, 12]));
            assert_eq!(verdict.min_required_culprits, 2);
        }
        // The longer handover does not contain the shorter one's tip: a fork, not an extension.
        let mut forked = BlockLengthTree::empty();
        forked.append(plain_block(0, vec![endorsed(Outcome::Commit)]));
        forked.append(plain_block(1, Vec::new()));
        let (fail_forked, opening_forked) = second_handover(forked);
        let verdict = audit(&commit_in_short, &fail_forked, opening_forked).unwrap();
        assert_eq!((verdict.epoch, verdict.audit_case), (1, AuditCase::NonCollinearChains));
        assert_eq!(verdict.culprits, BTreeSet::from([11, 12]));

        // Site 2: epoch 1 hands over at length 2 (signers 0, 1, 2), yet members 1, 2, 3 also
        // certify a length-3 chain of epoch 1 that endorses `Commit` in the block past it.
        let mut handed = BlockLengthTree::empty();
        handed.append(plain_block(0, Vec::new()));
        handed.append(handover_block(1, Vec::new(), &e2a_roster));
        let empty = KeyTriedDict::empty();
        let step_handed = step(&handed, &empty, &e2a_roster, &[0, 1, 2]);
        let boundary = step_handed.closing_cert.payload.chain_digest;

        let mut extended = handed.clone();
        extended.append(plain_block(2, vec![endorsed(Outcome::Commit)]));
        let commit_past = |dict: &KeyTriedDict| {
            let digest = ChainDigest::of(&extended, dict, None);
            let receipt = SelfContainedReceipt {
                handovers: Vec::new(),
                receipt: StatementReceipt::ByLatestCert {
                    cert: forge_cert(&e1_voters, &e1_snaps, inst, 1, 3, genesis, digest, &[1, 2, 3]),
                    block: extended.get(2).unwrap().clone(),
                    block_proof: extended.prove(2).unwrap(),
                },
            };
            (receipt, digest)
        };

        // Epoch 2a, honest, starts from the recorded boundary and endorses `Fail`.
        let mut e2_chain = handed.clone();
        e2_chain.append(plain_block(2, vec![endorsed(Outcome::Fail)]));
        let fail_in_e2 = SelfContainedReceipt {
            handovers: vec![step_handed],
            receipt: StatementReceipt::ByLatestCert {
                cert: sign_cert(
                    &mut e2a_voters,
                    &mut store,
                    inst,
                    2,
                    1,
                    boundary,
                    ChainDigest::of(&e2_chain, &record(Outcome::Fail), None),
                    &[0, 1, 2],
                ),
                block: e2_chain.get(2).unwrap().clone(),
                block_proof: e2_chain.prove(2).unwrap(),
            },
        };

        let (commit_recorded, _) = commit_past(&record(Outcome::Commit));
        let verdict = audit(&commit_recorded, &fail_in_e2, no_openings()).unwrap();
        assert_eq!((verdict.epoch, verdict.audit_case), (1, AuditCase::PastHandover));
        assert_eq!(verdict.culprits, BTreeSet::from([11, 12]));
        assert_eq!(verdict.min_required_culprits, 2);

        // When the extension's own dictionary lacks the record it endorsed, all three of its
        // signers are named for that instead.
        let (commit_unrecorded, digest_unrecorded) = commit_past(&empty);
        let mut bundle = no_openings();
        bundle.dict_openings.insert(
            digest_unrecorded.hash(),
            DictOpening {
                value: None,
                siblings: empty.prove(&key),
            },
        );
        let verdict = audit(&commit_unrecorded, &fail_in_e2, bundle).unwrap();
        assert_eq!(
            (verdict.epoch, verdict.audit_case),
            (1, AuditCase::MissingRecordAtStatementDigest)
        );
        assert_eq!(verdict.culprits, BTreeSet::from([11, 12, 13]));

        // Under a unanimity rule none of these three-signer certificates is a certificate,
        // so there is no disagreement to audit.
        assert_eq!(
            audit_disagreement(
                &checkpoint,
                ThresholdRule::Supermajority { num: 1, den: 1 },
                &tx_id,
                None,
                &commit_recorded,
                &fail_in_e2,
                &no_openings(),
            ),
            Err(WitnessError::AuditPreconditionFailed)
        );
    }
}
