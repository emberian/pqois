# Termination when another participant forks at a handover

**Answer: (A).** A change of the rules restores termination for a correct participant whatever the other participants do, and keeps the statements on agreement,
validity, evidence and containment. The sentence of Section 6.5 "We know no change of the rules that removes this condition" is false. The change costs one more
certified step before the commit. For three or more participants no protocol can avoid such a step (Section 3, proved on paper).

The mistake in the old rules is a matter of time. A participant verified the lock receipts of the others when it *applied* the commit, after the arbiters had decided. If it could not accept
one then, nothing could release it. Under the new rules it verifies them *before* the arbiters decide, and says so.

## 1. The rules

New statement `Confirmed(T)` and new request `Confirm`. Γ is a set of receipts for `Confirmed(T)`, one from each participant. An outcome certificate Φ for
(T, o) contains a receipt for o from every arbiter, *and nothing else*. All receipts are verified by (V1) and (V2) as before.

| At | Request | Guard | Effect and statement |
|---|---|---|---|
| I_j | Lock(F) | unchanged | x_j is locked for T, not confirmed; Locked(T, x_j, v_j) |
| I_j | **Confirm(F, Λ)** | x_j is locked for T, at version v_j; Λ is valid | the lock is marked confirmed; **Confirmed(T)** |
| I_j | Apply(F, o, Φ) | Φ is an outcome certificate for (T, o); x_j is locked for T, at version v_j; **if o = commit, the lock is confirmed** | unchanged |
| I_j | Apply(F, fail, Φ) on a free object | unchanged | unchanged |
| R_1 | Commit(F, **Γ**) | **Γ** is valid; commit is not recorded for T; the height is below d | unchanged |
| R_1 | Fail(F) | unchanged | unchanged |
| R_i, i ≥ 2 | Endorse(F, o, Ψ) | Ψ has a receipt for o from each of R_1, …, R_{i-1}; nothing is recorded for T. **No lock or confirmation is checked** | unchanged |

`Confirm` has no height bound. A confirmation is never withdrawn: it ends with the application.

**Cooperative termination (Appendix B.2)** changes in one place. `Exit(F, o, Ω, Δ)` with an `In(T, o)` in Ω needs, for o = commit, that the lock is confirmed (`Confirm` is allowed on a frozen lock). The outcome
certificate is replaced by Δ, one *self-contained proof* per arbiter: the handover receipts from the checkpoint in F on, each valid under the consensus state before it, and a certificate under the last consensus state that covers
the arbiter's statement for o. This proof is checked against F alone, and not against the handovers that I_j has recorded. That is sound because I_j takes the outcome from the participant that certified `In(T, o)`. Δ is there for the auditor.

## 2. What holds

**Theorem (termination).** Let the transaction not allow cooperative termination. Let every arbiter be safe for T and live, let R_1 reach height d, and let I_j be a live participant that is safe for T and has locked. Then all arbiters certify one outcome and I_j applies
it. *Nothing is assumed about any other participant: it may have crashed, be unsafe, have a checkpoint in F that is not canonical, or certify conflicting chains at a handover.*

*Why.* R_1 is safe. If it commits, it accepted `Confirmed(T)` of I_j, and I_j is safe for T, so the confirmation is on I_j's own chain. To apply, I_j needs only that and the receipts of the arbiters, and it can accept those after recording handovers *of the arbiters*.
If some I_i forks so that I_j cannot accept its lock, I_j never confirms, R_1 cannot commit, and certifies fail at height d. If R_1 cannot accept a confirmation of I_i, it certifies fail too.

**Theorem (cooperative termination, (d)).** Let every participant be safe for T and live, and let a correct relayer serve the transaction. If one participant freezes, every participant that has locked applies an outcome. *Nothing is assumed about the arbiters:* they
may have crashed, be unsafe, or fork at a handover. The condition on the arbiters that the paper has now can go.

| Property | Status under the new rules |
|---|---|
| Agreement, participants as arbiters | same statements and hypotheses |
| Validity, no assumption on the arbiters | same statement and hypotheses. The lock receipts are in the block with `Confirm`, not in the one with `Apply` |
| Evidence for every disagreement; the pairs of a participant | same statements |
| Containment of losses; stale descriptors; double spending bound | same statements |
| One chain across validator-set changes | untouched, (V1) and (V2) are the same |
| Cooperative termination (a), (b), (c) | same as in the paper. The Isabelle version of (a) for k ≥ 3 now asks that every participant is safe for T, as the paper does. Before, a canonical checkpoint and (S2) were enough |
| Non-triviality | same conclusion. The hypothesis is now that the *confirmations* reach R_1 below height d |
| Termination with unsafe arbiters | not promised, as before |

**Costs.**
- One more certified step and one more relayer delay before the commit: with one arbiter 4C + 3δ instead of 3C + 2δ. The deadline has to leave room for it.
- The time bound after the deadline is unchanged, C + m(g+1)(C+δ), where g now counts handovers of arbiters only.
- Verification: k − 1 foreign lock receipts at `Confirm` and m receipts at `Apply`; k confirmations at R_1; no participant's receipt at the later arbiters.
- A later arbiter no longer notices that R_1 committed without the locks. If R_1 is unsafe and does this, a later safe arbiter endorses the commit, and a participant that cannot confirm stays locked even if R_1 would also have certified fail. It does not apply a wrong commit.
  Termination with an unsafe R_1 was not promised by the old rules either.
- Any participant can still cause a fail, now by not confirming as well as by not locking. The free option of Appendix B.3 belongs to the party that confirms last.

## 3. The additional step is necessary (three or more participants)

**Proposition. Proved on paper only, not machine-checked.** Consider protocols of deterministic instances that interact only by certified statements, with k ≥ 3 participants, such that
1. (termination) a live safe participant that has locked applies an outcome if all arbiters are safe and live, whatever the other participants do;
2. (agreement) correct participants do not apply different outcomes if an arbiter is safe;
3. (validity) with no assumption on the arbiters, no correct participant applies commit unless A has locked, for every participant A that is correct and whose retired validator sets stay safe until every correct instance of the transaction has recorded the
   handover.

Let A, B, C be distinct participants. Then in every execution without faults in which B locks before it consumes a statement that A locked, and C applies commit, C's application is causally preceded by a statement that B certified *after* it consumed a statement that A locked.

*Proof.* Suppose not, and call that execution E0.
**E1.** The validator set of A is corrupt; the arbiters, B and C are safe, and the arbiters and B are live. A behaves as in E0 toward everybody except B. Before B consumes a statement that A locked, B is given a handover receipt of A for the chain that A had just before its lock. The events before C's application that causally precede it contain, by assumption, nothing that B did
after learning of A's lock, so they can all happen as in E0, and C applies commit. By (1) B applies an outcome, and by (2) it is commit. Let β be B's inputs up to then.
**E2.** A is correct. It behaves as in E0 up to just before its lock, and hands over instead of locking. B records this handover. A and B are the only correct instances of the transaction; the arbiters and C are unsafe. After B has recorded the handover, the retired validator set of A is corrupted. It certifies the
lock and whatever else A certified in E1, and the unsafe instances certify what they certified in E1. B can thus be given exactly β. It is deterministic, so it applies commit, although A never locked. This contradicts (3). ∎

- `Confirmed(T)` is such a statement. The old rules had none, so no change of the guards of `Apply` alone could have worked for k ≥ 3.
- For k = 2 there is no C and the argument does not apply. See candidate 5 below.

## 4. The candidates

| | Candidate | Fate |
|---|---|---|
| 1 | Accept the lock on the word of the arbiters | Breaks validity: one unsafe R_1 commits without a lock (runs V1, C18.2) |
| 2 | The arbiters certify the lock receipts that they accepted, and participants accept those | The same as 1: the arbiter's certificate is the only ground for the lock |
| 3 | A participant that holds two conflicting certificates of A accepts A's lock after a commit | Terminates, but breaks validity: A is safe, everybody records its handover, only then its retired validator set is corrupted and signs a lock; with unsafe arbiters B applies commit (run C18.4; this is E2 above). Evidence against a *retired* validator set does not show that A is unsafe |
| 4 | Accept a self-contained proof of the lock, whatever was recorded | The same as 3. It does work for the *arbiters'* statements in a cooperative termination, where a safe participant vouches for the outcome |
| 5 | The participant that sees the conflict applies fail on its own | k ≥ 3: breaks agreement with a safe arbiter, since a third participant that had not received the handover applied commit (run C18.6). k = 2: agreement still fails between participants that are only correct, when A's retired validator set is corrupted early and gives B a false handover |
| 6 | Outcome "commit except for the forked participant" | The same as 5: R_1 has already certified commit when the conflict is found. A second statement of R_1 for T is incompatible with the first (run P1) |
| 7 | The descriptor pins each participant's validator set, and no handover of a participant is followed | Terminates, since all verifiers use one consensus state. But the retired validator set must then stay safe until the last verifier is done and not only until it has recorded the handover, and a participant that hands over before it locks cannot take part. (S2) gets stronger, so safety gets weaker |
| 8 | The descriptor pins a commitment to later handovers | Not possible: they are not known when F is signed |
| 9 | Participants confirm, and the later arbiters check the confirmations too | Blocks again: R_2 has recorded the handover of A, R_1 has not (run C18.1). So the later arbiters must *not* check them |
| 10 | Participants confirm, and only R_1 checks | **Works** |

Candidates 2, 4, 6, 7, 8 and the case k = 2 of 5 are decided by argument. The others have a run.

## 5. What is machine-checked

Session `Atomic_Commit_Confirmed` in `proofs/atomic-commit/confirmed/`, on top of `Atomic_Commit_Rosters`, which is unchanged.

| Statement | Theorem |
|---|---|
| Termination | `termination_whatever_others_do` |
| Cooperative termination (d), the guards | `cooperative_termination_enabled` |
| One outcome; agreement; participants as arbiters | `theorem_3_one_outcome`, `theorem_3_agreement`, `corollary_4` |
| Validity | `theorem_6_validity` |
| Evidence | `lemma_24`, `theorem_10_iii`, `participant_pairs_across_rosters` |
| Containment | `theorem_10_i`, `theorem_10_ii_one_object`, `theorem_10_ii_given_up`, `theorem_10_ii_signed` |
| Cooperative termination (a), (b) | `theorem_25a`, `theorem_25b`, `theorem_25b_safe`, `theorem_25b_convicts` |
| Stale descriptors, refusals | `proposition_8b_stale`, `fail_on_free`, `no_effect`, `refusal_invariant`, `refusal_kept_while_needed`, `refusal_dropped_early` |
| Double spending bound | `theorem_13b_lanes` |

`termination_whatever_others_do` covers the whole induction over the arbiters. Under the old rules only the last step was machine-checked. Its hypotheses, exactly:
- *Live* (`live_for`): the instance has a certified chain, and it certifies a statement of T if from some point on, in every later state of its chain, a request for the statement would be valid after recording some handovers, on certificates that exist. This is eventual, without a clock, and includes the relayer.
  The bound in C, δ and g stays on paper.
- *Fresh* (`fresh`): no block under the boundary digest of a checkpoint in F contains a statement about T. F contains that digest, so with collision-free hashes nobody can name T there. The model does not order the making of digests, so this is a hypothesis.
- The arbiters and I_j are safe for T, that is (S1) and (S2).

**The old countermodels under the new rules.** In the first two all premises of the theorem are shown to hold (`others_safe`, `live_R`, `live_Q`, `fresh_here`).
- `Fork_Before_Confirm`: the order of events of `Commit_Blocked`. Q records P's handover before it can confirm. The arbiter certifies fail and Q applies it (`Q_applies_fail`).
- `Fork_After_Confirm`: Q confirms, then records the handover. No lock receipt of P can be shown to it any more (`no_lock_receipt_any_more`), and it applies the commit (`Q_applies_commit`).
- `Fork_At_Arbiter`: the execution of `Exit_Blocked`. Q leaves with commit (`both_apply_commit`).
- `All_Safe_Commit`: everybody is safe and both participants apply commit, so the hypotheses of the safety theorems are met together.

**Model** (`confirm.py`, section 18 of `run.py`; C18.n is the n-th single run printed there). An unsafe instance, participant or arbiter, may show each verifier a different handover. For (k, m) = (2,1), (2,2), (3,1), 93 assignments of unsafe and crashed instances per rule set (all for (2,1), at most two faults for the others). Under the old rules a live safe participant
stays locked iff an arbiter is unsafe or crashed *or another participant is unsafe*. Under the new rules, iff an arbiter is unsafe or crashed. Agreement fails under both iff every arbiter is unsafe and two participants are safe, validity never.

**Not done.**
- The proposition of Section 3 and the time bound are on paper.
- Non-triviality is on paper, with one execution machine-checked.
- `model.py`, `cross.py`, `roster.py` and the runs that rest on them (rows B, O, N, E*, X, V1 to Y3, J*, D*, H*) still have the old rules. None of them contradicts the new ones, but the paper may not cite them as runs of the new protocol until they are ported.
- Cooperative termination with confirmations has no model run. Joint custody with confirmations is not examined beyond this: a confirmation about a jointly held object needs a receipt from each custodian, like every other statement.

## 6. Changes to the paper

File names are those after the promotion of `rewrite/` (6a357a3).

**Abstract, liveness sentence.** "*Liveness:* a correct participant that has locked its object terminates if all $m$ arbiters are safe and live, whatever the other participants do." The next sentence then reads "We prove that a requirement of this kind is inherent: …". Last sentence:
"Safety, validity, accountability, termination without its time bound, the lower bound and its tightness are machine-checked in Isabelle/HOL."

**Section 1.** Example: each participant locks its object, *verifies the lock of the other and confirms*, and the confirmations are submitted to R. Termination bullet: "… even if the other participants have crashed *or are unsafe*." Delete "Termination cannot be promised for every behavior of an unsafe participant: …".

**Section 3.**
- Table 1: as in Section 1 above. The caption defines Γ, and an outcome certificate no longer contains Λ.
- *Protocol rules*: "The participants lock. Each verifies the lock receipts of all and certifies that it did. R_1 receives the confirmations and certifies commit below height d …"
- *Verification by every participant*: a participant verifies every lock receipt before it confirms, and every arbiter's receipt before it applies. Add a paragraph "Verification before the decision" with the execution of `Commit_Blocked` as the reason.
- Table 2, new rows: "the locks are verified before the decision, not at the application | an unsafe participant that forks at a handover blocks a commit forever | 18"; "the later arbiters do not verify confirmations | the same | 18".
- Figure 1: the confirm step, and grey bars longer by C + δ.

**Section 4.** *Validity*: "A participant that applies commit has verified every lock receipt *before it confirmed*." *Evidence*: unchanged.

**Section 6.5.** Replace the paragraph *Termination* from "Without this condition …" on, and all of "We know no change of the rules …", by: "Without this condition a receipt may be acceptable to one instance and not to another. Suppose that Alice's instance certifies the lock on one chain and a handover on a conflicting
chain without it. If Bo's instance receives the handover first, it cannot accept the lock and does not confirm, and the arbiter certifies fail at the deadline. If it has confirmed before, it needs no further receipt of Alice's instance. In both cases the payment is released. If participants verified the locks only when they apply an outcome, the arbiter could commit and Bo's instance would stay locked forever."

**Result 7 and its row in the status table.** "Let every arbiter be safe and live, and let a correct relayer serve the transaction. A live safe participant that has locked applies an outcome at most C + m(g+1)(C+δ) after …, whatever the other participants do." g counts handovers of arbiters. *Does not cover*: delete the first sentence. Status: "termination machine-checked, its time bound
and non-triviality proved on paper"; theorem `termination_whatever_others_do`. In *Models and code*, the item on relayers, time bounds and the induction over the arbiters shrinks to "Relayers and time bounds".

**Limitations.** Delete "An unsafe participant can block a commit". What remains true, and is stated in Appendix B.3, is that any participant can cause a fail.

**Appendix A.**
- *Validity*, proof: the receipts in Λ were verified at `Confirm`, which every application of commit presupposes.
- *Termination*: drop the condition for o = commit and the sentence on fail. Proof: for a commit, R_1 accepted the confirmation of I_j, which is on I_j's chain by (S2); the later arbiters and I_j need receipts of arbiters only. Delete the paragraph "The condition on the other participants is necessary for a commit"; its execution becomes the reason for the rule.
- After it, the proposition of Section 3 above, marked as proved on paper.
- *Non-triviality*: after the locks every participant orders `Confirm(F, Λ)`, and R_1 orders `Commit(F, Γ)` below height d.
- *Old descriptors* (b): delete the last two sentences.
- *Status table*: theorem names from Section 5 above. All names of statements that mention the state machine now refer to the session `Atomic_Commit_Confirmed`.

**Appendix B.**
- B.2: the rule for Exit as in Section 1 above; in (d) delete the condition on the arbiters; the paragraph "The assumption on the arbiters in (d) is necessary …" becomes the reason for the self-contained proofs. In the third cost, delete "provided that the unsafe participant does not fork at a handover or the outcome is fail". Proof of (c): the exit with commit needs a confirmed lock.
- B.3 *Lock-up*: the party that confirms last holds the option.
- Cost: 4C + 3δ, and who verifies what, as in Section 2 above.
- Implementation: the lock table has a confirmed flag.

**DEPOSIT.md.** The abstract, and the first two known limitations.
