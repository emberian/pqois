# Handoff: `pqois-witness`, `pqois-clearing`, and `PanZk.Bushel.UnimodularClearing`

Status: **100% green** across Rust (`-D warnings` + `clippy -D warnings`, offline build) and Lean 4 (`0 sorry`, `0 custom axioms`, `0 native_decide`, `0 warnings` via `#assert_std_axioms`).

> Sections 1–6 record the build-and-prove stage as it was handed over. **Section 7 supersedes them** wherever they differ: test counts, line counts, the inventory (two new clearing modules), and every §6 review target, each of which is now closed or dispositioned there.

---

## 1. Crate & Proof Inventory

| Artifact | Location (workspace-relative) | Lines | Status |
|---|---|---:|---|
| `pqois-witness` | `crates/pqois-witness/src/{lib,puncture,authority,commit,audit}.rs` | 7,194 | 13/13 tests pass (`-D warnings`, `clippy -D warnings`) |
| `pqois-clearing` | `crates/pqois-clearing/src/{lib,unimodular,settle}.rs` | 3,590 | 7/7 tests pass (`-D warnings`, `clippy -D warnings`) |
| `PanZk.Bushel.UnimodularClearing` | `panzk/lean/PanZk/Bushel/UnimodularClearing.lean` | 2,656 | `lake build` exit 0 (`0 warnings`, `17/17` `#assert_std_axioms`) |

Scope guards preserved: `papers/`, `proofs/`, and `panzk/lean/PanZk.lean` were left untouched; no commits were created.

---

## 2. Test Coverage & Verification Summary

### `pqois-clearing` (7/7 tests)
1. `unimodular::tests::baldwin_klemperer_ann_bo_det2_counterexample_vs_maximal_interval_baskets` — Verifies Bareiss exact integer determinant catches Ann/Bo `det = ±2` (`unreachable_interior_points = 1`) and certifies all `210` `4 × 4` bases drawn from the `10` maximal consecutive-interval baskets on `K = 4`.
2. `unimodular::tests::legendre_fenchel_certificate_accepts_equilibrium_and_rejects_corrupt_solver_tampering` — Accepts `K = 3` multi-good equilibrium coupled with a `VenueSetFacility` (`R_s = 100`, `y* = +3`), and rejects under-filled ITM orders (`SuboptimalOrderFill`), forged dual witnesses (`DualWitnessMismatch`), and positive-price free disposal (`ComplementarySlacknessViolation`).
3. `unimodular::tests::concave_multitier_least_clearing_price_and_venue_arbitrage_checks` — Rejects non-concave tiers (`NonConcaveValuation`), enforces canonical least clearing price `D_>(p* - 1) > S` (`NotLeastClearingPrice`), and rejects venue facility arbitrage (`VenueFacilityViolation`) on `CompleteSet` clearing.
4. `unimodular::tests::large_scale_certificate_verification_linear_time` — Verifies an `M = 4,000`-order, `K = 32`-good `WalrasianCertificate` mixing `SingleGood`, `CompleteSet`, and `IntervalBasket` in linear `O(M + K)` time.
5. `settle::tests::refute_cs1_dust_deposit_refund_and_corrupt_settle_minting` — Refutes **CS-1**: dust/zero-amount deposit claiming `80,000` money in `DepositTerms` is rejected by `SETTLE` (`CollateralMismatch`, even under a `> f` corrupt committee listing it in `M_b`) and refunded strictly its true committed `(asset, amount)` under `REFUND`.
6. `settle::tests::refute_cs2_deposit_squatting_and_verify_netted_batch_conservation` — Refutes **CS-2**: front-running squatter reserving slot `0` for Alice's `cm_D` fails `BIND` (`SlotHolderMismatch`), remains blank in `decide_live_slots`, and Alice + Bob clear and settle with Theorem S2 vault conservation intact.
7. `settle::tests::refute_cs3_malformed_or_empty_result_never_freezes_deposits` — Refutes **CS-3**: unopenable `RES_b` chain hash or unsorted `POST` entries fail `FINAL` and unlock `REFUND` via `DEAD(b)` at `T_res + T_post`; empty resolved `M_b = []` unlocks immediate `REFUND`; replay of a spent deposit nullifier fails with `NullifierConflict`; `DepositTerms::decode_184` rejects invalid side encodings.

### `pqois-witness` (13/13 tests)
1. `puncture::tests::wots_fixed_sum_enforces_checksum_across_w32_and_w256` — Fixed-sum WOTS+C (`w = 32`: 968 B, sum 604; `w = 256`: 608 B, sum 3,060) rejects off-sum salts (`InvalidChecksum`) and single-step chain walks.
2. `puncture::tests::rule_p_crash_recovery_and_closed_epoch_erasure` — Exhaustive crash-point replay (`every_crash_point`) across `Ratify` votes and `close_epoch`, verifying zero duplicate positions, `ggm_frontier_len == 0`, Cut key erasure, and `closed_epoch_max_corrupt` bounds.
3. `puncture::tests::double_sign_evidence_catches_equivocator_and_rejects_same_digest` — Verifies self-contained `DoubleSignEvidence` extraction and same-digest rejection (`NotEquivocation`).
4. `puncture::tests::ggm_height_puncture_erases_all_views_and_preserves_handover` — Rule P2 `decide_height` erases all views/kinds at `h` while preserving later heights and `VotePosition::HANDOVER`; verifies `EpochVote` wire codec roundtrip and trailing-byte rejection.
5. `puncture::tests::file_durable_store_crash_recovery_across_all_write_steps` — Tests POSIX atomic `FileDurableStore` recovery across all 6 injected crash points (`Written`, `Linked`, `Renamed`, `DirSynced`, `Scrubbed`, `Removed`), verifying `.tmp` cleanup, `.old` zero-scrubbing, and monotonic recovery.
6. `authority::tests::four_operations_seal_cut_lane_release_end_to_end` — Exercises `Seal`, `Cut` + `TurnSys` consumption check, `Lane` post-deadline absence certificate, and ratification-gated `Release` threshold key shares.
7. `authority::tests::roster_thresholds_handover_rule_p3_and_aggregator_double_sign` — Enforces counted distinct validator keys, crash-on-top `n >= 3f + 2c + 1` and `2q - n >= f + 1` bounds, strict Rule P3 `VotePosition::HANDOVER` requirement on handover certs (rejecting `VoteKind::Ratify`), and `SealAggregator` double-sign extraction.
8. `commit::tests::key_tried_dict_pins_unique_leaf_and_block_tree_rejects_planted_out_of_range` — Verifies 256-bit `KeyTriedDict` single-leaf uniqueness + `verified_put` and 64-bit `BlockLengthTree` out-of-range block rejection (`position_must_be_checked`).
9. `commit::tests::mls_tradeoff_matches_isabelle_theorem_11_bounds` — Verifies `(m, l, s)` safety-liveness boundary (`2l > m`, `s >= 2(m - l) + 1`) and view-entry threshold `m - l + 1`.
10. `commit::tests::descriptor_binds_threshold_rules_and_v2_rejects_retired_direct_cert` — Verifies `Descriptor::tx_id()` commits to `threshold_rules`, rejects duplicate participant instances, and enforces `(V2)` (`RetiredEpochDirectCertRejected` vs. accepted `ByBoundaryPath`).
11. `commit::tests::full_atomic_commit_lock_confirm_endorse_apply_and_unconfirmed_guard` — End-to-end `Lock -> Confirm -> R1 Commit -> R2 Endorse -> Apply(Commit)`, plus `UnconfirmedCommit` guard and `R1` pre-deadline `Fail` rejection.
12. `audit::tests::cross_epoch_auditor_convicts_disjoint_roster_erasing_commit_record_and_rule_w_unlocks` — Cross-epoch Case 9 (`StatementAgainstInheritedRecord`) over disjoint epoch-1 and epoch-2 rosters using `close_epoch` handovers + Rule W unlock of `R2` and locked `P2`.
13. `audit::tests::all_nine_audit_cases_handover_fork_rule_w_and_anti_framing` — Exercises all 9 `AuditCase` variants (`TwoHeads`, `NonCollinearChains`, `PastHandover`, `TwoSuccessors`, `BothIncompatibleStatements`, `WrongHeightAgainstDeadline`, `MissingRecordAtStatementDigest`, `RecordLostAcrossEpoch`, `StatementAgainstInheritedRecord`), Rule W handover-fork detection & interior `(m = 3, l = 2, s = 3)` panel unlocking, and anti-framing proof that `WrongHeight` rejects accusing an honest `R_1` using another transaction's decision.

---

## 3. Hardening Fixes Landed During Build-and-Prove Audit

1. **Rule P3 Handover Erasure Enforcement (`crates/pqois-witness/src/authority.rs`)**: Tightened `FinalityCert::verify` so payloads carrying `handover_roster_digest: Some(_)` accept **only** `VotePosition::HANDOVER` (requiring `EpochVoter::close_epoch` GGM + Cut-key erasure), closing a loophole where `VoteKind::Ratify` could assemble a closing handover certificate without executing Rule P3.
2. **Threshold-Rule Binding in `Descriptor::tx_id` (`crates/pqois-witness/src/commit.rs`)**: Added length-prefixed `checkpoints` count and full `threshold_rules` serialization into `Descriptor::tx_id()`, closing an owner-signature downgrade attack where an attacker could weaken `ThresholdRule::Supermajority` to `ThresholdRule::Quorum` without invalidating owner ML-DSA-65 signatures. Also enforced distinct `participants` instance IDs in `Descriptor::validate()` and idempotent `AlreadyDecided` check in `ArbiterEngine::r1_fail`.
3. **`WrongHeight` Honest-Arbiter Anti-Framing (`crates/pqois-witness/src/audit.rs`, `commit.rs`)**: Changed `verify_arbiter_conviction`'s deadline parameter from `Option<u64>` to `Option<(Hash, u64)>` (`(expected_tx_id, r1_deadline_height)`) and checked `*tx_id == expected_tx_id` inside `ConvictionEvidence::WrongHeight`, preventing a framing attack where an honest `R_1`'s valid `Commit` for some unrelated `tx_other` (with a higher deadline) was judged against `F.r1_deadline_height`.
4. **Atomic `POST` Validation & Out-of-Field CS-3 Guard (`crates/pqois-clearing/src/settle.rs`)**: Made `SettlementLedger::post_live_entries` pre-validate every entry atomically before mutating `Posting` state, and added `opened_z < field.p && kappa_hat < field.p` checks at `POST` time so a `> f` corrupt committee can never freeze a deposit in `Resolved` with an unsettleable out-of-field `LiveSlotEntry`.
5. **Workspace Hygiene & Clippy Gate**: Resolved unused imports, borrow scoping in `puncture.rs` tests, doc-list formatting, and clippy type-complexity / enum-variant lints; verified `cargo test` and `cargo clippy --workspace --all-targets -- -D warnings` pass with zero warnings.

---

## 4. Performance Metrics

Measured locally on Apple Silicon (release profile `--release --offline`):

| Benchmark / Suite | Observed Runtime | Notes |
|---|---:|---|
| `pqois-clearing` full suite (7 tests) | `0.00 s` | `< 5 ms` total including `M = 4,000, K = 32` certificate check & 210 Bareiss `4 × 4` dets |
| `pqois-witness` full suite (13 tests, release) | `0.62 s` – `1.13 s` | Includes 6-step `FileDurableStore` fsync/scrub crash tests + 7-cluster 9-case audit |
| `pqois-witness` full suite (13 tests, debug) | `20.07 s` – `22.28 s` | Unoptimized debug SHAKE256 + ML-DSA-65 across all 13 tests |
| `wots_fixed_sum` (`w = 32` & `w = 256`, release) | `0.01 s` | `968 B` (`w=32`) and `608 B` (`w=256`) fixed-sum signatures |
| `file_durable_store_crash_recovery` (6 `WriteStep`s, release) | `0.73 s` | Real directory `fsync`, atomic rename, and `.old` zero-scrub on disk |
| `all_nine_audit_cases` (release) | `1.22 s` | 7 epoch clusters, 3-epoch handover walks, all 9 fault cases, Rule W panel |
| `lake build PanZk.Bushel.UnimodularClearing` | `25 s` | Pure Lean 4.37.0-rc2 Core (`0 warnings`, `0 sorry`, `0 custom axioms`) |

---

## 5. Lean 4 Mechanization (`PanZk.Bushel.UnimodularClearing`)

Standalone module at `panzk/lean/PanZk/Bushel/UnimodularClearing.lean` (built cleanly via `lake build PanZk.Bushel.UnimodularClearing`, verified by `#assert_std_axioms` on all 17 theorems/witnesses):

- **Equilibrium Certificate Soundness**:
  - `fenchel_young_le` — Universal weak Fenchel–Young inequality `u_o(z) - z * bp <= f_o(bp)` for all `z <= totalLots`.
  - `fenchel_young_tight` — Exact attainability on `ConcaveTiers` via `greedyOptAlloc`.
  - `basketPrice_eq_prefix_diff` — Equivalence of `<p, v_b>` and the `O(1)` prefix-sum difference used in `unimodular.rs`.
  - `venue_maximizes_profit` — Venue complete-set mint/merge arbitrage check implies global profit maximization on `[-maxSets, +maxSets]`.
  - `walrasian_certificate_sound` — `CertValid` implies individual utility-minus-payment maximization over all feasible integer lot allocations for `SingleGood` / `CompleteSet` / `IntervalBasket`, venue profit maximization, per-good market clearing with complementary slackness `p*_k * d_k = 0`, and exact Lyapunov strong duality `sum u_o(z_o) = <p*, S_eff> + sum f_o(p*)`.
  - `walrasian_welfare_optimal` — First Welfare Theorem: certified allocations maximize total primal welfare over **all** feasible integer allocation profiles clearing `effectiveSupply`.
- **Total Unimodularity (`det in {-1, 0, 1}`)**:
  - `network_incidence_det_tu` — Poincaré's Total Unimodularity theorem proved for all `n : Nat` over exact cofactor determinants (without Mathlib).
  - `interval_complete_set_tu` — For all `K, m : Nat`, strictly increasing good subsets `rows : Fin m -> Nat`, and baskets drawn from `{SingleGood, CompleteSet, IntervalBasket}`, the `m x m` demand submatrix has `det in {-1, 0, 1}` (via `det_rowDiff` + `rowDiff_consecutive_ones_is_network`).
  - `ann_bo_not_tu` — Concrete Baldwin–Klemperer Ann/Bo `2 x 2` separation witness (`det = 2`).
- **Shielded Multi-Asset Conservation & `CS-1..3` Refutations**:
  - `payout_accounting_identity` — Exact buyer/seller multi-asset payout identity without underflow.
  - `settle_refund_conserves_value` — Multi-step invariant across `Shield -> Deposit -> Post -> Resolve | Dead -> Settle | Refund`: `totalExercisableClaims M s a = s.vault a` for every asset `a`.
  - `cs1_no_refund_or_settle_minting` — Proves `refundDeposit` returns strictly `(asset, amt)` from the deposit's own opening and `settleDeposit` is impossible when `(asset, amt) != worstCaseCollateral`.
  - `cs2_squatter_cannot_block_honest_holder` — Proves arbitrarily many front-running squatter reservations with `holderPk != terms.slotHolderPk` cannot confirm or displace the honest holder's slot in `decideLiveSlots`.
  - `cs3_no_dead_batch_lockup` — Proves every valid unspent deposit at `now >= resultDeadline + postWindow` has an immediately enabled exit (`settleDeposit`, `refundDeposit`, or `markDead` followed by `refundDeposit`).
- **Concrete Non-Vacuous Witnesses**:
  - `witness_walrasian_k3_equilibrium`, `witness_interval_complete_set_4x4`, `witness_settle_refund_run`.

---

## 6. Adversarial Review Targets

*(All seven are dispositioned in §7.2.)*

1. **Multi-good `VenueSetFacility` + `enforce_least_single_good_price` interaction (`crates/pqois-clearing/src/unimodular.rs:647`)**: Currently `enforce_least_single_good_price` assumes `effective_supply_per_good[0]` is constant at `p* - 1`. If `k_goods == 1` AND `facility.is_some()` AND `p* == facility.set_price`, effective supply at `p* - 1` drops by up to `y* + max_sets`; verify whether coupled 1-good auctions should incorporate facility supply elasticity in the least-price check.
2. **Overflow / saturation edges in `unimodular.rs` difference arrays (`alloc_diff[l] += z_i128`) & `OrderShape::max_quantity` (`settle.rs:84`)**: `alloc_diff` uses unchecked `+=` in `i128` (safe for `< 2^63` orders, worth checking if adversarial `Vec` sizes or `qty_bits == 64` in `OrderShape` should be explicitly rejected in `OrderShape::validate`).
3. **`post_live_entries` deadline check (`crates/pqois-clearing/src/settle.rs:1383`)**: `post_live_entries` now atomically validates strict slot ordering, unique `cm_deposit`, and `opened_z < P && kappa_hat < P`, while `finalize_batch` enforces `now < T_res + T_post`. Verify whether `post_live_entries` should also take `now` to refuse late chunk appends after `T_res + T_post` (even though `FINAL` already rejects them).
4. **Epoch-voter in-memory vs. on-disk divergence on transient `DurableSink` failure (`crates/pqois-witness/src/puncture.rs:1505`)**: `EpochVoter::vote` punctures `self.secret` before `store.persist(...)`. On a transient I/O error before disk write, the process stays safe (cannot double-sign) but cannot retry without reloading via `EpochVoter::resume`. Confirm whether callers should clone-and-swap on `Ok(())` or preserve fail-closed behavior.
5. **Cross-epoch `audit_disagreement` when `d_early != h_early_boundary` and `d_early.block_count > h_early_boundary.block_count` (`crates/pqois-witness/src/audit.rs:596`)**: Verify that `step_early.closing_cert` and `cert_early` cannot have an empty intersection if `rule` is `Supermajority` vs. `Quorum`, and test `AuditCase::PastHandover` directly through `audit_disagreement` (not only `verify_arbiter_conviction`).
6. **`ConvictionEvidence::BothOutcomes` / `MissingRecord` / `AgainstInheritedRecord` `is_r1` binding (`crates/pqois-witness/src/audit.rs`)**: Currently `verify_arbiter_conviction` requires `*is_r1 == r1_tx_deadline.is_some()`. If an arbiter `R_2` (`r1_tx_deadline = None`) equivocated while serving as `R_1` on some other transaction `tx_other`, `is_r1 = true` would be rejected even though the arbiter genuinely equivocated. Decide whether Rule W should accept equivocation convictions regardless of role (`Decided` vs. `Endorsed`) while keeping `WrongHeight` strictly bound to `(F.tx_id(), F.r1_deadline_height)`.
7. **Lean-to-Rust correspondence gaps (`PanZk/Bushel/UnimodularClearing.lean`)**:
   - `UnimodularClearing.lean` models `DepositTerms` and `PoolNote` abstractly without Keccak/TurboSHAKE collision terms (unlike `PanZk.Pool.NoteLedger`); connecting `note5_commit` and `settle_nullifier` collision-resistance to `NoteLedger.Collide` is the natural next step.
   - `ValidNettedEntries` assumes `∑ δ_o = 0` as a precondition of `resolveBatch` (matching honest committee clearing); extending `LedgerSt` with a corrupt-committee `resolve` that omits the netting check would formalize the exact `> f` corrupt-committee trust boundary (`Theorem S2` vs. `CS-1`).

---

## 7. Elevation & Solver Verification

### 7.1 Gates (run once, on the final tree)

| Gate | Result |
|---|---|
| `RUSTFLAGS="-D warnings" cargo test --manifest-path Cargo.toml --workspace --all-targets --offline` | exit 0 — `pqois-clearing` 18 unit + 1 integration, `pqois-witness` 22 unit; 41 passed, 0 failed |
| `cargo clippy --offline -- -D warnings` and `cargo clippy --workspace --all-targets --offline -- -D warnings` | both exit 0 |
| `lake build PanZk.Bushel.UnimodularClearing` | exit 0, 0 warnings, 41 names under `#assert_std_axioms`, still imports only `Dsig.Tactics.StdAxioms` |

Inventory now: `pqois-clearing/src/{lib,unimodular,solver,bridge,settle}.rs` (5,767 lines) + `tests/witness_clearing_end_to_end.rs` (642); `pqois-witness/src/*` (8,456 lines); `UnimodularClearing.lean` (4,096 lines, was 2,658). `papers/`, `proofs/` and the Lean umbrella `PanZk.lean` were not touched; nothing was committed.

Correction to §3.5: `clippy -D warnings` was **not** clean on the handed-over tree (`manual_div_ceil` in `puncture.rs`); it is now.

### 7.2 Disposition of the seven §6 review targets

| # | Target | Outcome |
|---|---|---|
| 1 | Facility supply elasticity in the 1-good least-price check | **Fixed** (`unimodular.rs`, step 6 of `verify_walrasian_certificate`). The check is "`p* − 1` does not clear", i.e. strict demand at `p* − 1` exceeds the *largest* supply available there: `S + max_sets` if `p* − 1 ≥ R_s`, `S − max_sets` otherwise, independent of the certified `y*`. The old comparison against `S + y*` could only err by **rejecting a true least price** (when `p* = R_s` with `y* > −max_sets`). Cross-checked exhaustively against the definition for `K = 1` books with facilities (§7.6, test 1) and pinned by `single_good_least_price_accounts_for_elastic_facility_supply`. |
| 2 | Unchecked `i128` difference arrays; `qty_bits` | **Fixed.** `alloc_diff` / `sell_supply_diff` / running sums / Lyapunov potential use checked arithmetic. New `OrderShape::validate` (`qty_bits < 64`, `price_bits ≤ 32`, `1 ≤ digit_bits ≤ 31`, supported Mersenne field, order fits one field element) is called by every codec entry point and by `MarketParams::validate`. Found on the way: `digit_widths` **looped forever** for `digit_bits == 0` (reachable from `pack_fields`, `from_order`, `encode`, `decode`, `invert_with_mask`); `max_quantity` shift-overflowed for `qty_bits ≥ 64`; `compute_payout_amounts` multiplied unchecked; `result_deadline + post_window` could overflow. All fixed and tested (`order_shape_validation_refuses_shift_overflow_zero_digits_and_bad_fields`). |
| 3 | `post_live_entries` and the deadline | **Fixed.** It now takes `now` and refuses appends at or after `T_res + T_post` (signature change). |
| 4 | `EpochVoter::vote` on transient sink failure | **Fixed** (`puncture.rs`, `commit_durable`): `vote`, `decide_height` and `close_epoch` puncture a clone, persist it, then swap; on `Err` the voter is unchanged and the discarded clone zeroizes. Every state ever persisted is punctured at every released position, so "written, then `Err`" is safe too. Two things had to be fixed for a retry to actually work: `FileDurableStore::put` failed forever with `File exists` after an interrupted `put` (now reclaimed in place), and `WitnessSeat::seal_admit` / `certify_lane_closed` mutated seat state before voting (now adopt-after-vote). |
| 5 | `PastHandover` through `audit_disagreement`; signer intersection | **Answered + tested.** Both certificates are verified under the same state, roster, rule and κ, so `|A ∩ B| ≥ 2κ − n`; `ThresholdRule::evaluate` clamps κ into `[q, n]` and `Roster` enforces `2q ≥ n + f + 1`, hence `2κ − n ≥ f + 1 ≥ 1` for `Quorum` and every `Supermajority`. No code change was needed; the arithmetic is in a doc comment and checked exhaustively for `n ≤ 22` across 8 rules. `audit_disagreement` now has a direct `PastHandover` test at both sites, asserting the culprit set is exactly the `f + 1` double-signers. |
| 6 | Role-agnostic Rule W | **Fixed** (`audit.rs`, `verify_arbiter_conviction`): `BothOutcomes` / `MissingRecord` / `AgainstInheritedRecord` no longer couple `is_r1` to the transaction being decided; `WrongHeight` still requires `Some((tx_id, d))` with a matching `tx_id`. Tested both ways: an `R_2` that equivocated as `R_1` elsewhere is convicted; four `WrongHeight` framings of an honest `R_1` are refused. |
| 7a | Hash-collision terms (`NoteLedger.Collide`) | **Not done, deliberately.** `PanZk.Pool.NoteLedger` drags a 15-module import closure into a 3-module standalone file, and its `Collide` is over `hash32Lo` on 64-bit word blocks, not the TurboSHAKE `note5_commit` / `settle_nullifier` used here. The Lean ledger keys notes by index, so no theorem in the module would consume a binding lemma. The Rust side now enforces what that indexing assumes (commitments are unique pool-wide, §7.3). |
| 7b | Corrupt-committee `resolve` | **Done** — §7.5. |

### 7.3 Further defects found and fixed

**`pqois-clearing`**

- **Rust↔Lean sign / buy-back alignment — verified equal, one structural hole closed.** Line by line, `verify_walrasian_certificate` and Lean `CertValid` agree: every order's `z` enters aggregate allocation with a `+` regardless of side; a `Sell` adds its whole `total_lots` to supply on its basket; `z` is what the seller *retains*; net trade is `z − total_lots`; `f_o = Σ lots·max(0, limit − ⟨p, v⟩)`; the venue conditions are the same three cases. The hole: `UnimodularOrder::tiers` was a `pub` field next to a cached private `total_lots`, so a caller could mutate tiers after construction and desynchronise the capacity check and the concavity invariant from the tiers Lean reasons about. It is now private with a `tiers()` accessor.
- **A listed but unsettleable deposit had no exit.** If a committee that skips `BIND` lists a deposit whose note does not hold the worst-case collateral of its terms (or whose pad is out of field), `SETTLE` rejects it and `REFUND` rejected it too (listed), while `verify_conservation_invariant` kept counting it as an exercisable claim. Found by the Lean tightness theorem, then confirmed in Rust. `execute_refund` now also opens when the batch is `Resolved`, the deposit is listed, and `!deposit_is_settleable(..)`; it still returns exactly the note's own `(asset, amount)`. **This is a protocol delta against the settlement spec's REFUND statement and needs the paper to follow** (§7.8).
- **Order strings were replaceable after confirmation.** `post_order_string` could be called again on a slot, carrying earlier validator confirmations over to a string nobody checked. It is now write-once.
- **Duplicate commitments desynchronised the ledger from its tree.** A replayed shield (or a payout with reused salts) overwrote the `unspent_notes` entry while crediting the vault twice. Commitments are now unique pool-wide, checked before any mutation; `create_deposit_joinsplit` no longer marks its input spent before its outputs are known to be appendable.

**`pqois-witness`**

- `HandoverVerifier::from_checkpoint` validated the checkpoint tuple's `(n, q, f)` but counted certificates against `checkpoint.roster.q`: a checkpoint stating `q = 3` over a roster with `q = 1` accepted a one-signature receipt. It now requires the re-counted roster to equal the checkpoint's.
- `SealAggregator::ingest` accepted a vote cast at a position the certificate cannot use (e.g. a `Notarize` leaf), poisoning every certificate built from that bucket.
- `WitnessSeat` released against whatever roster the caller passed. The seat now owns its roster (**breaking**: `WitnessSeat::new` takes it; `release_share` no longer does), must appear in it, and requires the certificate to start at its own boundary.
- `EpochVoter::resume` accepted any well-formed secret blob; it now checks the `Cut` seed and `Handover` leaf against the record.
- `ThresholdRule::evaluate` cast the supermajority product to `usize` before clamping (wrong κ on 32-bit); the Ratify branch of `vote` punctured `first_height..=h` every time (quadratic per epoch).
- `verify_turn_consumed_cut` never looked at `disposition`, so an all-`Refused` turn passed silently. It now returns the refusals `(request_id, reason_code)` for the cell to judge (**breaking** return type). `sign_cut_and_custody` signed cuts whose payloads the seat did not hold; it now requires custody of every named payload and refuses blobs no request names (`WitnessError::CustodyMismatch`).

### 7.4 `solve_unimodular_equilibrium` (`pqois-clearing/src/solver.rs`)

```rust
pub fn solve_unimodular_equilibrium(
    k_goods: usize, orders: &[UnimodularOrder], external_supply: &[i64], facility: Option<VenueSetFacility>,
) -> Result<SolvedEquilibrium, ClearingError>;   // { certificate, least_prefix_witness, verified }
```

**Reduction.** Every basket is a run of consecutive ones, so differencing the per-good clearing equations gives a min-cost flow on prefix nodes `0..=K`: an order tier on `l..=r` is an arc `l → r+1` (capacity `lots`, cost `−limit`); free disposal of good `k` is `k → k+1` (unbounded, cost 0); minting is `K → 0` and merging `0 → K` (capacity `max_sets`, cost `±R_s`); node supplies are `S_j − S_{j−1}` for `S` = external + seller-brought supply. Sellers are ordinary arcs under the buy-back reading (flow = lots retained). Total unimodularity (`interval_complete_set_tu`) is why an integral optimum and integral prices exist.

**Algorithm.** Capacity-scaling successive shortest paths: for `Δ = 2^⌊log U⌋ … 1`, saturate residual arcs of capacity `≥ Δ` with negative reduced cost, then repeatedly Dijkstra from a node with excess `≥ Δ` and push the path bottleneck. `O(m log U)` shortest-path computations for `m` arcs and largest lot count `U` — polynomial even at `u64`-scale lots. Parallel arcs are grouped per ordered node pair and indexed by cost, so each shortest path inspects the `O(K²)` pairs, not the `m` tiers. Costs are exact lexicographic triples `(penalty, −welfare, tie)`:
- `penalty` counts artificial "goods from nowhere" arcs — an exact big-M; an optimum uses one iff the book is infeasible, reported as `ClearingError::InfeasibleSupply { good }`;
- `tie` orders welfare-equal allocations: matched volume (buyer fills, seller sales) over inaction, inaction over free disposal. In particular a seller that cannot sell keeps its lots, so a book with no external supply always nets exactly.

**Canonical prices.** Multi-good equilibrium prices are not unique and, because baskets are complements, have no componentwise-least vector (two complete-set bids at 10 and 6 for one set: every `p_0 + p_1 ∈ [6, 10]` clears). In prefix coordinates `Φ_j = p_0 + … + p_{j−1}` the equilibrium set is cut out by difference constraints, hence a lattice with a least element. The solver returns it — `Φ_v = −dist(0 → v)` in the final residual graph — so **every prefix sum is simultaneously minimal**; for `K = 1` this is the least clearing price.

**Certifying.** Before returning, the solver runs `verify_walrasian_certificate` and `verify_least_prefix_witness` on its own output. Callers rely on the verifier (whose soundness is mechanised), not on the flow code.

**Least-prefix witness** (`unimodular.rs`: `TightArc`, `verify_least_prefix_witness`). The solver also emits `K` tight residual arcs forming a tree from node 0 (`ZeroPrice`, `Disposal`, `OrderExpand`, `OrderRelease`, `VenueMerge`). The check is `O(K)` arc inspections and generalises the 1-good least-price check to every `K`, with or without a facility: a committee has no freedom left in which equilibrium price to publish. Its soundness is `least_prefix_witness_sound` (§7.5).

### 7.5 Lean (`PanZk.Bushel.UnimodularClearing`, 17 → 41 gated names)

**Corrupt committee (new Section 5).** `CorruptStep` is the ledger with a `resolve` that accepts *any* price and *any* entry list (no netting, no distinctness, no fill bounds) and a `settle` that computes the fill by `totalOrderFill`, the transcription of Rust `compute_total_order_fill`.

- **`corrupt_committee_individual_trader_safe`** — for an arbitrary state `s` (no reachability or honesty assumption), any unspent deposit, and *every* corrupt step: the deposit is untouched; or the step is a refund appending exactly `.ordinary asset amt payoutOwner`; or it is a settle at a published `pStar` with a `fill` satisfying `LimitSafeSettle`: `fill ≤ q`; `0 < fill → pStar ≤ L`; `fill < q → L ≤ pStar`; strictly in/out of the money gets all/none; the fill is in the trader's own arg max at the published price; the two payout notes are exactly `payoutAmounts` to the payout owner; the signed accounting identity holds with no `Nat` truncation; and it is individually rational (`priceTable L * q ≤ moneyOut + priceTable L * fill`).
- **`corrupt_committee_exit_always_enabled`** and the strengthened **`cs3_no_dead_batch_lockup`** — after the repaired refund exit, *every* unspent deposit (the `hcoll` hypothesis is gone) has an enabled exit once `now ≥ resultDeadline + postWindow`. `mismatched_deposit_cannot_settle_but_refunds` states the boundary case exactly.
- **Tightness.** `witness_corrupt_committee_breaks_conservation`: a concrete corrupt run with goods claims 20 against a goods vault of 0 — conservation genuinely needs honest netting; individual safety does not. `netted_corrupt_run_conserves_value`, `canonical_honest_run_is_corrupt_run`, `netted_corrupt_run_is_honest_run`: honest runs with fill-rule-canonical entries are corrupt runs to the same states, and conservation lifts to corrupt runs whose resolves net.

**Equilibrium structure (end of Section 3).**

- **`equilibrium_exchange`** — if `cert` and `cert'` are both `CertValid` for the same book, then `cert.prices` with `cert'`'s allocation, venue flow and disposal (duals recomputed) is `CertValid`. Equilibrium prices × equilibrium allocations is a product set, for any facility.
- **`tight_demand_interval`** — Fenchel–Young tightness forces `zMin ≤ z ≤ zMax`, for arbitrary tier lists (concavity turned out not to be needed).
- **`least_prefix_witness_sound`** — `CertValid cert`, a tight-arc witness reaching every prefix node, and *any other* `CertValid cert'` give `∀ j ≤ K, sumGoods j cert.prices ≤ sumGoods j cert'.prices`. The Lean predicate accepts a superset of what Rust accepts (it omits Rust's redundancy checks), so the theorem covers the Rust check.

**Rust↔Lean cross-check on one book.** The mixed buy/sell multi-tier book of `solver::tests::mixed_buy_sell_multitier_interval_book_pins_seller_buy_back_semantics` is `mixedOrders` in Lean with the same numbers: prices `(27, 5, 12)`, allocation `[2, 2, 0, 1, 2, 1, 0]`, duals `[36, 16, 0, 0, 36, 0, 0]`, effective supply `(4, 7, 3)`, welfare `267 = 179 + 88`, tight-arc witness `[orderExpand 6, orderRelease 5, orderRelease 3]`. Lean proves `CertValid` for it by `decide`, proves the witness passes, derives `27 ≤ Φ'_1 ∧ 32 ≤ Φ'_2 ∧ 44 ≤ Φ'_3` for every other equilibrium, and proves the second equilibrium `(35, 5, 12)` of the same book admits **no** witness at all.

### 7.6 Tests added, and what would falsify each

`pqois-clearing` (7 → 18 unit + 1 integration):

1. `solver_matches_exhaustive_welfare_optimum_and_least_prefix_equilibrium` — 260 random books (`K ≤ 3`, buys/sells, multi-tier, all three basket shapes, facilities). By exhaustion over all allocations and all prices in a box: solver welfare equals the maximum; solver prices are an equilibrium; their prefix sums equal the componentwise minimum over the whole equilibrium price set; every equilibrium price supports every optimal allocation (the exchange property, tested independently of the Lean proof); and for `K ≤ 2`, over **all** arc sequences, a witness exists **iff** the prices are the least ones — both directions, for every equilibrium allocation. For `K = 1` the legacy least-price check must agree with that too.
2. `verifier_agrees_with_mechanised_cert_valid_on_mutated_certificates` — a naive indicator-vector transcription of Lean `CertValid` and the prefix-sum verifier must agree on accept *and* reject across 4,800 single-field mutations of solver output (asserts > 50 accepts and > 1,000 rejects so neither side is vacuous).
3. `mixed_buy_sell_multitier_interval_book_pins_seller_buy_back_semantics` — the cross-check book above.
4. `single_good_least_price_accounts_for_elastic_facility_supply`, `facility_mints_and_merges_and_negative_supply_is_reported_infeasible`, `capacity_scaling_handles_lot_sizes_near_the_u64_range`, `large_book_solves_and_verifies`.
5. `bridge::solver_clears_admitted_book_and_ledger_settles_every_trader_with_conservation` and `bridge::audit_rejects_non_least_non_netting_and_mismatched_results` — see §7.7.
6. `settle::order_shape_validation_…`, `settle::slot_string_is_write_once_and_commitments_are_unique`; the CS-1 test now also exits the listed dust deposit for exactly 1 atom; the CS-3 test also refuses a late `POST`.
7. `tests/witness_clearing_end_to_end.rs::sealed_cut_is_released_cleared_and_settled_with_conservation` — §7.7.

`pqois-witness` (13 → 22): `transient_sink_failure_leaves_voter_retryable_and_releases_nothing_unpersisted`, `file_durable_store_put_recovers_in_place_after_every_interrupted_step`, `resume_rejects_durable_state_of_a_different_voter`, `seat_operations_retry_after_sink_failure_and_release_counts_only_the_seat_roster`, `aggregator_refuses_votes_cast_at_a_position_the_certificate_cannot_use`, `every_admissible_threshold_keeps_two_certificates_overlapping_in_more_than_f`, `checkpoint_whose_roster_disagrees_with_its_stated_thresholds_is_refused`, `rule_w_convicts_equivocation_on_any_transaction_in_either_role_and_never_frames_r1`, `audit_disagreement_reports_past_handover_and_names_only_the_double_signers`. Seven of these were mutation-checked (code reverted, test observed to fail). The `PastHandover` test also passes on the old code: it is coverage plus the culprit-set check, not a regression test.

### 7.7 The weld

- **`bridge.rs`** — `clear_single_good_batch(market, batch, revealed)` maps a revealed single-good book (limit = price-level index) to a `K = 1` unimodular book, solves it, and emits `CertifiedBatchResult` + the live list in the form `SETTLE` consumes. `audit_cleared_batch(market, revealed, result, entries)` recomputes the fills `SETTLE` will apply and accepts only the least-level Walrasian equilibrium with zero disposal — which is exactly the netting `Σ δ_o = 0` that vault conservation needs from the committee. Verified against: a non-least equilibrium level, an unbalanced marginal fill, a short in-the-money fill, a list not matching its hash.
- **End-to-end** — four seats on one roster; six traders plus a squatter; deposits → `BIND` ×3 → one `Seal` over all orders → `FinalityCert` → `SignedCut` with custody → the book is rebuilt **from custody blobs in cut order**, each order opened only with ≥ κ verified `Release` shares → solver → `RESULT` / `POST` / `FINAL` → `SETTLE` for every trader, conservation asserted at each stage, payouts hand-checked. Negatives: re-pointing a sealed tag (`ConflictingSealAdmission`); substituted custody bytes; dropped / reordered / shrunk / under-signed cut; release with another order's digest, a two-vote certificate, a seat that never sealed, a never-sealed tag; forged share; and a censored book, whose result passes its own audit but fails against the cut-derived book.
- The order-opening gate in that test is a boolean on verified share count: these crates have no threshold-decryption primitive, and the test does not invent one.

### 7.8 Open items for the owner

1. **Spec delta — REFUND for listed-but-unsettleable deposits.** Rust and Lean now agree and no deposit can be frozen; the settlement spec's REFUND statement (under `papers/`, not touched) still has two exit conditions, not three. Under a committee that lists a mismatched deposit by collusion, that depositor gains the option to take its own deposit back — no minting, but it is a behaviour change.
2. **`post_result` takes no certificate.** The doc says `RES_b` carries `≥ 2f + 1` signatures; the reference ledger never checks one, and `MarketParams::committee_id` is never compared to a roster. Today a censored result is caught only off-ledger by `audit_cleared_batch` against the cut-derived book. Wiring `FinalityCert` into `post_result` means a real `pqois-clearing → pqois-witness` dependency; that is a design decision.
3. **Cut ↔ Seal binding is by convention.** Nothing ties a `CutRequest` to a `SealTag` or the cut to the certificate's chain digest (the end-to-end test uses `request_id = tag.dict_key()`). Refusal reasons returned by `verify_turn_consumed_cut` are not judged by any code yet.
4. **`Release` shares are per-seat SHAKE outputs** with no threshold structure; "threshold key share" is a name until a real scheme lands.
5. **`certify_lane_closed`** certifies any caller-supplied `deadline_height ≤ current height`, and `LaneClosedCert::verify` takes no expected deadline; the consumer must compare it to the contracted one.
6. **`scrub_file`** overwrites in place, which does not erase on copy-on-write filesystems or wear-levelled flash; the real fix is an encrypted-at-rest record with key erasure.
7. **Solver allocations are canonical in price, not in who gets rationed.** Among welfare- and volume-equal allocations the choice between identical marginal orders is whatever the flow finds; a pro-rata or time-priority rule would be a further tie component.
8. **Breaking API changes:** `post_live_entries(now, …)`; `UnimodularOrder::tiers()` accessor; `WitnessSeat::new(voter, roster, …)` / `release_share` without a roster; `verify_turn_consumed_cut` returns the refusals.

### 7.9 Benchmarks (Apple Silicon, this session)

| Measurement | Result |
|---|---:|
| `solve_unimodular_equilibrium`, `M = 4,000` two-tier orders, `K = 32`, facility, release | **48–52 ms** (first version, rescanning all arcs per augmentation: 507 ms – 1.2 s) |
| same, debug profile | 0.92 s (first version: 19.2 s) |
| `verify_walrasian_certificate` + `verify_least_prefix_witness` on that book, release | 90–98 µs |
| `pqois-clearing` unit suite (18 tests), debug | 2.3 s (dominated by the exhaustive cross-check) |
| solver + bridge tests (9), release | 0.07 s |
| end-to-end witness↔clearing test | 1.7 s debug, 0.06 s release |
| `pqois-witness` unit suite (22 tests), debug | 13.3 s on a quiet build; 31 s was observed while another build held cores |
| `lake build PanZk.Bushel.UnimodularClearing` | 17 s |

Not measured: the witness suite in release after the hardening, and the solver beyond `M = 4,000` or `K = 32`.
