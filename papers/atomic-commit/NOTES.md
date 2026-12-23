# Notes for the rewrite of "Who Must Be Safe for an Atomic Step?"

Working notes, not part of the paper. "Old draft" is `old/main-2026-12-22.tex`. "Theories" are in `proofs/atomic-commit/`.

Section 5 supersedes section 1 and item 3 of section 2. What is open is listed once, in `OUTLINE-NOTES.md`.

## 1. Sentences that depended on work in flight

When the rewrite was made, two pieces of work were present in the tree and not committed: the repairs and status table in `old/main-2026-12-22.tex`, and the theories `Tradeoff.thy` and `Outcomes.thy`.

| If this lands | Change |
|---|---|
| `theorem_11_tradeoff` (Theorem A.22 here). Its statement in the tree matches A.22, with s, l <= m | Table 5 row 8; Table 6 row A.22; PLAN row 8; Section 8, "Relays, time and liveness are not in the development"; the abstract may then say that the bound is machine-checked |
| Theorem 12 of the old draft (A.23) | the same places, and the sentence before Result 1 if nothing is left on paper |
| `Outcomes.thy` or other propositions | Table 6: A.8, A.11, A.13(i)(ii), A.14 to A.16, A.18 to A.21, B.1 to B.5; Table 5 rows 6 and 7 |
| `theorem_3_agreement` restated with a true anchor and (S2) only | A.9 and Result 3 may weaken "safe for the lane" for the arbiter; the sentence after the proof of A.9 says today that steadiness is not used, by the paper proof |
| the link from Theorem 6 to Theorem 13(b) | Table 6 row B.1 and the paragraph after the proof of B.1 |
| run G9 (stated size not counted), whose output was not yet in the saved run record | Tables 4, 6 and 10. The three numbers 3,276, 448 and 252 were recomputed for this rewrite and agree |

## 2. Where the rewrite and the old draft differ

1. **IA-CCF** (arXiv 2105.13116) is cited and the old draft does not know it. It assigns blame to at least f + 1 replicas also across a change of configuration (its Section 5.3 and Lemmas 7 to 11), by obtaining the ledger and
   executing it again. So "evidence across rosters" is not new as such. What the paper claims is evidence without execution, from one record. The entry is in `refs.bib`.
   Read for this: abstract, Section 5, Appendix B.2 in part.
2. **Casper's validator change** (its Section 3, stitching) is mentioned for the same reason. The old draft cites Casper for a fixed set only.
3. **Novelty.** "We have not seen elsewhere" covers three things: evidence without execution, the rules with a proof that they suffice, the count of double sales. The first was looked for in the local library only, because the web search refused requests. A search is owed before
   deposit, above all among accountable light clients and reconfiguration.
4. **Lemma 24** is stated as `evidence_across_rosters` has it: any contradictory pair that leaves records or is separated by a height, with the nine tests of `judged`. The participant's pairs, open in the draft of round 4, are covered.
5. **Proposition 21** (retired roster) is part (c) of A.7, after the two countermodels `S2_needed` and `S1_needed`.
6. **Proof of the price.** The case l <= m/2 is folded into the main case (Q empty) and not repeated. The two sides are then disjoint with union A.
7. **Theorem 25(b)** carries the repair that the mechanization asked for: safe for the lane, with the citation of the fence for p and for p'.
8. **Names.** D for a certify time is now C, since D is a digest. The view v of the view protocol is w, since v is a version. "Corrupt" is used throughout for "Byzantine" members. S1, S2 are conditions, and S1 to S6 are also rows of the model; rows are always called runs.
   NT, V, AG, IT name the properties of the price. The run V1 and the rule (V1) share a name too.
9. **A1 to A5** are named in words in the body. Only the tables of runs use A1 to A3, which B.7 defines.
10. **Numbers in the example.** R grows from 31 to 100 with threshold 21, as in the old draft. That an arbiter shrinks from 100 to 31 under threshold 67 is the same arithmetic as run H14 (10 to 4 under 7).

## 3. How statements were checked

- Machine-checked statements: read as statements in the theory files (`Instances`, `Fence`, `Evidence`, `Lane_Machine`, `Agreement`, `Exit`, `Thresholds`, `Countermodels`). The session was not rebuilt.
- Paper proofs: written out again from the old proofs and the reader reports. **The shortened proofs of A.8, A.11, A.14, A.22, A.23, B.1, B.3, B.4(c), (d) and B.5 have had no second reader.** First to read: A.22, because its two cases were merged.
- Runs: Tables 8 to 11 are the tables of the old draft with cross-references changed, "corrupt" for "Byzantine" and w for v in the view protocol. Entries in Tables 2 and 4 were compared with the saved output of the model.
- Re-read at the source: Lamport's note; Theorems 1 and 2 of Tas, Tse and Wang; Chainspace, Security Theorem 3; SpiralShard on endorsement groups; the Tendermint survey on amnesia; Dovetail's abstract; Casper, Section 3; IA-CCF as above. The rest of the related work rests on
  `old/OUTLINE-NOTES-2026-12-22.md`, whose item 3 lists what was read only as an abstract.

## 4. True, in the old draft, and not in the new paper

- The remark that a digest's proof position is compared "in Section 11 as well": said once now.
- The history of which rule was missing in which round: in the four reports.
- For s = m and m = 3, 5 the example points (3, 3, 2) and (5, 3, 4): Figure 2 shows the points for m = 5.
- "Versions that are hashes of the object's history would put a fork into the receipts" (old Section 13): not worked out; belongs in the open-problems file. Run D3 and its reason are in B.1.
- The count of victims over later versions of an object (old Section 13): stated there without a proof; same place.
- Arbiters that form one body with a quorum system of their own, such as the members of all participants: open; same place.
- Zhao's account of earlier commit protocols; the finality of what a judge should do with evidence (economics).

## 5. Language pass and later facts (22 December 2026)

This section supersedes section 1 and item 3 of section 2. The sections above use the old vocabulary; `TERMS.md` maps it to the paper's.

- **Folded in:** the round-5 repairs (`CHANGES-ROUND-5.md`), the mechanization as of commit 14d9675 (`MECHANIZED.md`), and the prior-art corrections (`PRIOR-ART.md`). The added references are merged into `refs.bib`.
- **Defect 5 of `MECHANIZED.md` (commit d4b5bd8) is repaired in B.2.** Part (d) of the theorem on cooperative termination now assumes a canonical checkpoint and (S2) for every arbiter, and the text after it gives the countermodel. The old draft still has the false statement.
- **Defect 6 (commit 14d9675) is repaired.** The termination of a commit now assumes a canonical checkpoint and (S2) for every other participant: abstract, problem statement, Section 5 with Table 3, Section 6.5, Result 7, Limitations, Theorem A.14 with the countermodel after it, A.21(b), and the third cost in B.2. The old draft still has the false statement.
  The bound in A.14 counts the handovers that an instance has to record (g), with a proof. The old bound did not mention them.
- The three smaller points at the end of the defects in `MECHANIZED.md` were already in the text: only the boundary digests between the two statements (A.4), the pairs of a participant (A.4), and only a correct participant in the first sentence of A.9.
- **Double spending is now Section 8 and Result 9.** Theorem A.24 is the old B.1; the countermeasures stay in B.1. The count is attributed to Zeno and ZLB. `theorem_13b_lanes` joins it to validity.
- **Attainment for commit by the overlay ledger of Tas, Tse and Wang** (related work) is an inference recorded in `PRIOR-ART.md`, not a statement of their paper.
- **Figures** with the new terms are in `figures/`; those in `old/figures/` belong to the old draft.
- **Read at the source for this pass:** the count in Zeno and in ZLB, Gasper Section 8.6, Theorems 1 and 2 of Tas, Tse and Wang, Definition 19 and the same-epoch condition of ePrint 2022/1205, Heterogeneous Paxos 9.1, Charlotte 6.3, abstracts of the other new entries. The IBC specification was not reopened; its
  three client parameters are as `PRIOR-ART.md` reports them.
- **Open:** the title still asks a question and says "atomic step", which the text no longer does.

## 6. The confirmation step (22 December 2026, later)

This section supersedes the two items on defects 5 and 6 in section 5. `TERMINATION.md` shows that a change of the rules keeps the promise of termination: a participant verifies all lock receipts before the arbiters decide and certifies `Confirmed(T)`; the first arbiter commits on the confirmations;
the later arbiters do not verify them; an outcome certificate contains statements of arbiters only; the exit takes self-contained proofs of the arbiters' statements. Its section 6 was applied to the whole paper: abstract, Sections 1, 3 (Table 1, Table 2, Figure 1, a paragraph on verification before the decision), 4, 5 (Table 3), 6.5, 9, 11, A.9 to A.17, A.22, B.1 to B.7,
and Table 11. Changes beyond that list: Table 3 now says "is unsafe or has crashed" for the arbiters, as runs M1 and M2 have it; the remark after A.14 on unsafe arbiters says what an unsafe first arbiter that commits without confirmations does. Statements from the old A.15 on have moved by one.

## 7. The Rust implementation of the witness authority (23 December 2026)

Section 8 of the paper ("Executable artifacts and model bindings"), one clause of the abstract and one of the reproducibility paragraph now name `crates/pqois-witness`. The crate is tested and is not verified against the theories; the paper says so in each of the three places. Its size was measured in the working tree on 23 December 2026 (8,456 lines in `crates/pqois-witness/src/`, 22 tests); the paper says "about 8,500 lines" and gives no count of tests. Names of the Lean development in Section 2 are set with `\lean`, names of the theories with `\isa`.

| Claim in Section 8 | Evidence |
|---|---|
| The four operations: one digest per tag (seal), cut signed under the per-epoch ML-DSA-65 key with custody and the check that a turn consumed the cut, absence certified from the deadline on (lane), release only after the seat's own Ratify and a finality certificate over its own roster | `crates/pqois-witness/src/authority.rs`: `WitnessSeat`, `seal_admit`, `sign_cut_and_custody`, `verify_turn_consumed_cut`, `certify_lane_closed`, `release_share`; test `four_operations_seal_cut_lane_release_end_to_end` |
| Release implements the gate and no threshold cryptosystem | `crates/pqois-witness/src/authority.rs`: `derive_raw_release_share` is a hash of a seed, committed in a Merkle tree (`SeatReleaseCommitment`) |
| Rule P: a vote is returned only after the punctured tree is durable (P1); per-height puncture (P2); the tree emptied and the Cut key erased before the handover is signed (P3) | `crates/pqois-witness/src/puncture.rs`: `EpochVoter`, `decide_height`, `close_epoch`; tests `rule_p_crash_recovery_and_closed_epoch_erasure`, `ggm_height_puncture_erases_all_views_and_preserves_handover` |
| A handover certificate counts only votes at the closing position | `crates/pqois-witness/src/authority.rs`: `FinalityCert`; tests `roster_thresholds_handover_rule_p3_and_aggregator_double_sign`, `aggregator_refuses_votes_cast_at_a_position_the_certificate_cannot_use` |
| The file store replaces a record in six steps, and a stop after each step leaves a voter that signs no position twice | `crates/pqois-witness/src/puncture.rs`: `FileDurableStore`, `WriteStep`, `every_crash_point`; tests `file_durable_store_crash_recovery_across_all_write_steps`, `file_durable_store_put_recovers_in_place_after_every_interrupted_step` |
| The closed-epoch bound b <= kappa + q - n - 1 is evaluated by the code | `closed_epoch_max_corrupt` in `crates/pqois-witness/src/puncture.rs`; the theorem is `closed_epoch` |
| Rosters count distinct keys and are refused unless n >= 3f + 2c + 1, q <= n - f - c and 2q - n >= f + 1; a double vote yields a two-signature conviction | `crates/pqois-witness/src/authority.rs`: `Roster`, `thresholds_hold`, `SealAggregator`; `DoubleSignEvidence` in `crates/pqois-witness/src/puncture.rs`; test `double_sign_evidence_catches_equivocator_and_rejects_same_digest` |
| (V1)-(V2): start at the full checkpoint, record the first valid handover, accept by a certificate under the latest state or a path into a recorded boundary digest; a direct certificate of a retired epoch is refused; the descriptor hash covers checkpoints and threshold rules | `crates/pqois-witness/src/commit.rs`: `HandoverVerifier`, `record_handover`, `verify_statement`, `StatementReceipt`, `Descriptor`; test `descriptor_binds_threshold_rules_and_v2_rejects_retired_direct_cert`. The two receipts are the constructors of `receipt` in `Lane_Machine.thy` |
| Key-path dictionary and block index checked against the block count | `crates/pqois-witness/src/commit.rs`: `KeyTriedDict`, `BlockLengthTree`, `verify_block_at`; test `key_tried_dict_pins_unique_leaf_and_block_tree_rejects_planted_out_of_range`; theorems `dictionary_is_a_function`, `position_must_be_checked` |
| The requests of the rules table with their guards, Rule W in each arbiter slot, panel certificates at interior (m, l, s) points and no view protocol | `crates/pqois-witness/src/commit.rs`: `ParticipantEngine`, `ArbiterEngine`, `ArbiterSlotEvidence`, `verify_interior_panel_outcome`, and the constant function that evaluates the two inequalities of the trade-off; tests `full_atomic_commit_lock_confirm_endorse_apply_and_unconfirmed_guard`, `mls_tradeoff_matches_isabelle_theorem_11_bounds` (eight points at m = 5 and m = 2, not all triples) |
| The auditor returns the epoch, one of nine cases and the members, and executes no block; each case is constructed in a test; an honest first arbiter is not judged by another transaction's deadline | `crates/pqois-witness/src/audit.rs`: `AuditCase`, `audit_disagreement`, `verify_arbiter_conviction`; tests `all_nine_audit_cases_handover_fork_rule_w_and_anti_framing`, `cross_epoch_auditor_convicts_disjoint_roster_erasing_commit_record_and_rule_w_unlocks`, `rule_w_convicts_equivocation_on_any_transaction_in_either_role_and_never_frames_r1`; theorem `lemma_24` |
| No network layer, no multi-round consensus, no proof verifier | `crates/pqois-witness/Cargo.toml` (dependencies: SHA-3, ML-DSA-65, constant-time comparison, zeroisation) |

Not checked for this section: the tests were read, not run.
