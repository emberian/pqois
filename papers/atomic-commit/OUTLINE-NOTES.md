# Who Must Be Safe for an Atomic Step?: claims, evidence, pending

The paper is `main.tex` with `appendix-a.tex`, `appendix-b.tex`, `runs.tex`, `refs.bib` and `figures/`, preprint v0.1.0. It was written from a blank page on 22 December 2026 (`PLAN.md`, `COMPARE.md`, `NOTES.md`, `TERMS.md`).
The draft before it is `old/main-2026-12-22.tex`, with its notes in `old/OUTLINE-NOTES-2026-12-22.md`. **Two theorems of that draft are false as stated** (its Theorem 7, termination, and its Theorem 25(d), the exit; `MECHANIZED.md`, defects 5 and 6; the paper repairs both by a change of the rules, `TERMINATION.md`);
it is kept for the record of sources only. This file is a working note, not part of the paper.

`M/` = `docs/design/scripts/atomic-commit/` in this repository. `D` = `docs/design/atomic-commit.md`.

Tags: **MECH** a theorem in `proofs/atomic-commit/`, built once at the tree named in `proofs/atomic-commit/BUILD-RECORD.txt`: session `Atomic_Commit_Confirmed` for the protocol, `Atomic_Commit_Rosters` for the rest and for the variant without confirmations. A name in both is cited for the first. `MECHANIZED.md` compares each with the statement in the old draft's numbering. **PAPER** proved in the appendices. **RAN** a row of Tables 8 to 12.

## Pending before deposit

1. **The confirmation step is new on 22 December** (`TERMINATION.md`). Nobody but its writers has read: the time bound of A.14 with the count of handovers, Lemma A.20 (time for the confirmations), the paper argument after A.17 on when two participants can avoid the step, and the text of Sections 3 and 6.5 and of B.2.
   All runs of the model are of the rules with confirmations, except M1, M4 to M6, M8 and M9, which are about the variant without them.
1b. **Negative results, stated in the paper.** (i) An arbiter that forks at a handover can block, in every protocol for which one safe arbiter suffices (A.16, run M14). (ii) A participant whose own confirmation is forged after its handover can stay locked if R_1 and another participant are unsafe (after A.15, run M15); whether this is unavoidable is argued in `TERMINATION.md`, Section 7e, and not claimed. (iii) Joint custody with cooperative termination fails with every instance safe (B.1, Limitations; run J2).
1a. **Paper proofs with one reader or none.** The proofs of A.8, A.11, A.14, B.1, B.2 and B.4 were shortened for this text, and nobody but their writers has read the new wording. The reports `REFEREE.md`, `SECOND-READER.md`, `READER-3.md` and `READER-4.md` are about earlier drafts.
2. **The model of the protocol has no clock**, so the time bound of A.14 rests on its paper proof.
3. **Reading gaps.** Only the abstract was read of Guerraoui 1995, Sheng et al. (forensics), Al-Bataineh, Shapiro, Lewis-Pye and Shapiro, Chung and Liu-Zhang, Xue and Herlihy, Herlihy 2018. Read in part: Guerraoui and Wang (Sections 1, 2), Skeen (assumptions, the
   nonblocking theorem), Tas, Tse and Wang (Sections 1 to 6.1, F.1, F.4), UpRight, Flexible BFT, XCLAIM. The paper cites them for what was read.
4. **Novelty.** "We have not found the following elsewhere" (Section 10) rests on the search in `PRIOR-ART.md`, which says what it did not cover: citation lists were not walked, and conference papers without a preprint were not opened.
5. **References known by metadata only:** Dwork, Lynch and Stockmeyer 1988; FIPS 204 (no local copy); Dovetail is a preprint with no number. IBC is cited by repository URL with an access date.
6. **What the paper itself leaves open:** evidence when a boundary state is withheld; double spending across several validator sets or versions; evidence, latency and validator-set changes for the protocol of A.27; the link between the dictionaries' theorems and the protocol's.
7. **Where the model is thinner than the protocol.** The main model has no heights: a deadline and a last height are events. Lock receipts are in a global pool. False checkpoints and late corruption are combined for validator sets of four with one corrupt member. The runs on evidence (G7) are for the
   first arbiter. The auditor is not run on the pairs of a participant. Whole runs of the view protocol are enumerated for l = 2 only. B.7 states the omissions that a reader needs.
8. **The finality message of Section 2 and the rule that a digest adds a block** have no implementation. `core-v3.md` specifies them.
9. **For ember:** the title asks a question and says "atomic step", which the text does not. Not placed: whether versions could be hashes of an object's history; the count of victims over later versions; a quorum system over the members of all participants (`NOTES.md`, section 4).

## Numbers and the scripts that print them

| Numbers | Script, saved output |
|---|---|
| Tables 8 to 12, every number | `M/run.py`, `M/run.out` (one run); `M/tables.py` fills `M/tables.in.tex` from it and writes `runs.tex`; `M/tables.out` names, for each number, the lines of `M/run.out` that it comes from |
| 10, 11, 21, 67 and the other counts of the running example; two and three victims; the list of seven keys; 69 and 222 kB; the points of Figure 2 | `M/figures.py`, `M/figures.out` |
| 114 kB and one kilobyte per doubling (B.5) | the abstract of the cited paper |
| "Signers" in B.7 | `M/signers.py`, section 9 of `M/run.out` |

To rebuild: `python3 -I run.py > run.out`, then `python3 -I tables.py ../../../../papers/atomic-commit/runs.tex > tables.out` and `python3 -I figures.py > figures.out`, all in `M/`. `run.py` takes 20 to 45 minutes and 1 GB of memory, and exits non-zero if a result differs from its prediction.

## Claims

| Paper | Claim | Evidence |
|---|---|---|
| Result 1; A.1 to A.5 | Accountability of one validator set; thresholds; incompatible pairs | MECH `lemma_1_one_chain`, `lemma_2_contradiction_convicts`, `lemma_20_forks_and_closings_convict`, `lemma_20_two_closings_convict`, `proper_rule_meets_both`, `agreement_threshold`, `conviction_threshold`, `sound_numbers_needed`, `stated_size_must_be_counted`, `hand_offs_contradictory`; RAN G1 to G6, G8, G9 |
| Result 2; A.6 | One chain across validator-set changes | MECH `proposition_22a`, `proposition_22b_accepted`, `proposition_22b_own`, `sufficient_condition`, `fence_general` |
| A.7, A.8 | Both conditions are needed; insufficient verification rules | MECH `S1_needed`, `S2_needed`, `proposition_23a`, `proposition_23b_grows`, `proposition_23b_shrinks`, `numbers_in_the_entry_needed`; PAPER in a transaction; RAN H1, H2, H10 to H20 |
| Result 3; A.9, A.10 | Agreement | MECH `theorem_3_one_outcome`, `theorem_3_agreement`, `corollary_4`; RAN B, O, X |
| A.11 | All arbiters unsafe | PAPER; RAN B |
| Result 4; A.12 | Validity | MECH `theorem_6_validity`; RAN V1 |
| Result 5; A.21 | Evidence for every disagreement | MECH `theorem_10_iii`, `lemma_24`, `evidence_across_rosters`, `participant_pairs_across_rosters`; RAN G7 |
| Result 6; A.13 | Containment of losses | MECH `theorem_10_i`, `theorem_10_ii_one_object`, `theorem_10_ii_given_up`, `theorem_10_ii_signed` |
| Result 7; A.14, A.18 to A.20 | Termination, blocking, non-triviality | MECH for termination without its time bound: `termination_whatever_others_do`, with its premises met in `Fork_Before_Confirm`, `Fork_After_Confirm` and `All_Safe_Commit` (`Q_applies_fail`, `Q_applies_commit`); MECH for non-triviality from the commit of R_1 on: `non_triviality`, `confirm_enabled`, `commit_enabled`; PAPER for the time bounds (A.14, A.20) and A.18; `never_applies` for the variant without confirmations; RAN M1 to M3, B, N |
| Result 7; A.15 | Termination with unsafe arbiters that answer | MECH `termination_if_arbiters_answer`, `safe_first_answers`, `safe_later_answers`; RAN B, M12, M13, M15 |
| Result 7; A.16 | An arbiter that forks at a handover blocks in every such protocol | MECH `fork_blocks`, in the model of the lower bound with handovers; not joined to the chain protocol; RAN M14 |
| Result 7; A.17 | A certified step before the decision is necessary for k >= 2 | MECH `unaware_no_commit`, `step_needed`, `step_needed_three`, `step_needed_two`, in the model of the lower bound with handovers; `never_has_all`: the hypotheses are consistent, by a trivial protocol only; not joined to the chain protocol. PAPER for the rule by which two participants avoid it; RAN M4 to M6, M8, M9 |
| A.22 to A.25 | Necessity of the protocol rules | PAPER; MECH `proposition_8b_stale`, `fail_on_free`, `no_effect`; RAN L1, I1 to I3, P1, P2, Q1 to Q3, F1 to F3 |
| Result 8; A.26, A.27 | Lower bound on liveness, tightness | MECH `theorem_11_tradeoff`, `theorem_12_every_point`, `view_succeeds`; RAN T1 to T8 |
| Result 9; A.28 | Double spending | MECH `theorem_13b_lanes`; PAPER for (a) and (c); RAN D1 |
| B.1, B.2 (statements) | Shared first arbiter, joint custody | PAPER; MECH for one outcome and termination of the custodians: `one_outcome_for_all_custodians`, `termination_whatever_others_do`; RAN D2 to D9, J0 to J6 |
| B.3 | Cooperative termination | MECH `theorem_25a`, `theorem_25b_safe`, `theorem_25b_convicts`, `freeze_enabled`, `cooperative_termination_enabled`, `refusal_invariant`; `never_leaves` for the variant without confirmations; RAN E0 to E10, X, M10, M11 |
| B.4 | Encrypted payloads | PAPER; RAN S1 to S6 |
| Section 7 | Inherited state | MECH `dictionary_is_a_function`, `sorted_list_fails`, `position_must_be_checked`, `planted_block`; RAN K1 to K5 |
| Section 9 | The hypotheses hold together | MECH `All_Safe_Commit`: `everybody_safe`, `both_apply_commit`. For the variant without confirmations also across handovers and with a retired validator set corrupted afterwards: `Handoff_Witness`: `all_safe`, `attacked` |
| Section 10, B.4 | Related work, replay attacks | `PRIOR-ART.md`; item 3 above |
