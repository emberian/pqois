# Termination when another participant forks at a handover

**Answer: (A).** A change of the rules restores termination for a correct participant whatever the other participants do, and keeps the statements on agreement,
validity, evidence and containment. The sentence of Section 6.5 "We know no change of the rules that removes this condition" is false. The change costs one more
certified step before the commit. No protocol can avoid such a step and keep the paper's agreement and validity, with two participants or more (Section 3, machine-checked).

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
| R_i, i ≥ 2 | Endorse(F, o, Ψ, **Θ**) | Ψ has a receipt for o from each of R_1, …, R_{i-1}; nothing is recorded for T; **if o = commit, Θ has a self-contained proof of `Confirmed(T)` for every participant** (added in Section 7; the first version of this rule checked nothing here) | unchanged |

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
| Non-triviality | same conclusion, now machine-checked. The hypothesis is now that the *confirmations* reach R_1 below height d |
| Termination with unsafe arbiters | not promised, as before |

**Costs.**
- One more certified step and one more relayer delay before the commit: with one arbiter 4C + 3δ instead of 3C + 2δ. The deadline has to leave room for it.
- The time bound after the deadline is unchanged, C + m(g+1)(C+δ), where g now counts handovers of arbiters only.
- Verification: k − 1 foreign lock receipts at `Confirm` and m receipts at `Apply`; k confirmations at R_1; at the later arbiters k self-contained proofs for a commit (Section 7).
- *Repaired in Section 7; this item is about the first version of the rule.* A later arbiter no longer notices that R_1 committed without the locks. If R_1 is unsafe and does this, a later safe arbiter endorses the commit, and a participant that cannot confirm stays locked even if R_1 would also have certified fail. It does not apply a wrong commit.
  The model shows the difference without any handover: with two or more arbiters, termination now fails also if the *first* arbiter is unsafe and answers. Under the old rules it failed only for a crashed arbiter, since a later safe arbiter refused a commit without locks. With one arbiter nothing changes: it owes a
  justified answer, and its fail releases the lock. The theorem on termination assumed safe arbiters under both rules. The remark after it, that unsafe arbiters which answer are enough, needs the exception for R_1.
  Letting the later arbiters check the confirmations would bring back the blocking by a fork (run M3).
- Any participant can still cause a fail, now by not confirming as well as by not locking. The free option of Appendix B.3 belongs to the party that confirms last.

## 3. The additional step is necessary

**Machine-checked**, theory `Confirm_Needed`. It replaces the earlier paper proof, which nobody had reviewed. The theorem is stronger than that proof: it covers two participants.

**The class of protocols** is that of the lower bound on liveness (locale `commit_protocol`): deterministic instances, each a function of its history of requests, clock ticks and certified statements consumed. Statements may contain statements. A participant has *voted* from a point on that the protocol fixes,
for us its lock. Added (`commit_protocol_with_handover`): an instance can be asked at any time to hand over. It then certifies a handover, and this is not a vote. A *corrupted validator set* of A, active or retired, can certify any statement in A's name.

The three properties, for all participants A and B ≠ A:
- `TERMINATES`: all arbiters are safe and live, and a validator set of A is corrupt from the start. Every other live participant that has voted applies an outcome.
- `AGREE X`: all instances are correct, and after A has handed over its retired validator set may be corrupted at any time. Two participants in X(A) do not apply different outcomes.
- `VALID`: A and B are correct, everybody else is unsafe, the arbiters included. A's retired validator set stays safe until B has recorded a handover of A. If B applies commit, A has voted.

B is *unaware* of a vote of A in an execution if there is a moment at which A had not voted, such that A had by then certified everything that B ever consumes from A, directly or inside statements of others.

**Theorem** (`unaware_no_commit`). *Let a protocol have the three properties, let D ≠ B be a participant such that agreement covers B and D, and let B be unaware of a vote of A in an execution in which every instance is safe. Then D has not applied commit in it.*

In causal form (`step_needed`): take an execution without faults and remove the steps of B from the moment at which it learns of A's vote. If the rest is still an execution, that is, if nobody has used a statement that B certified after this moment, then D has not applied commit.

- **Three or more participants** (`step_needed_three`): take D different from A and B. Agreement among the participants other than A is enough.
- **Two participants** (`step_needed_two`): take D = A. Agreement has to cover A, a correct participant of which only a *retired* validator set is corrupted. The paper's agreement does: it holds for correct participants, and (S2) is not asked of them. So *the step is necessary with two participants as well*, and each of the two waits for the
  other's confirmation.
- **When two participants can avoid it.** If agreement is promised only to participants that are safe for T, (S2) included, the step is not needed for k = 2. Rule: keep the old guards, and let a participant apply fail when all arbiters certified commit and it holds a lock receipt of the other that conflicts with the handover it recorded. If the other
  participant is safe for T and an arbiter is safe, all its accepted statements are on one chain, so there is no such conflict and nobody gives up. In the model (27 assignments, k = 2, m = 1) this rule has the same failures as the protocol. The argument is on paper, the run is without late corruption.
- **Our protocol does not take this shortcut.** It has one rule for every k, and agreement for correct participants, which does not depend on how long the *participants* protect retired keys.

*Proof idea.* Let D apply commit in E while B is unaware. (1) After E, A hands over. Its retired validator set is corrupted and gives B another handover, for A's chain just before the vote. B and the arbiters run on. By `TERMINATES` B applies an outcome, and by `AGREE` it is commit. (2) Let A instead hand over before it votes, and let B record this
handover. Now A's retired validator set may be corrupted, and arbiters and other participants are unsafe, so B can be given exactly the inputs of (1). It applies commit, and A never voted. This contradicts `VALID`.

*What the theorem does not say.* The three properties are shown to be consistent only by a trivial protocol that never commits (`never_has_all`). That the protocol of Section 1 has them is proved in the development of the chain protocol, and the two models are not joined. The theorem is about the order of statements and says nothing about time.

## 4. The candidates

| | Candidate | Fate |
|---|---|---|
| 1 | Accept the lock on the word of the arbiters | Breaks validity: one unsafe R_1 commits without a lock (runs V1, C18.2) |
| 2 | The arbiters certify the lock receipts that they accepted, and participants accept those | The same as 1: the arbiter's certificate is the only ground for the lock |
| 3 | A participant that holds two conflicting certificates of A accepts A's lock after a commit | Terminates, but breaks validity: A is safe, everybody records its handover, only then its retired validator set is corrupted and signs a lock; with unsafe arbiters B applies commit (run C18.4; this is E2 above). Evidence against a *retired* validator set does not show that A is unsafe |
| 4 | Accept a self-contained proof of the lock, whatever was recorded | The same as 3. It does work for the *arbiters'* statements in a cooperative termination, where a safe participant vouches for the outcome |
| 5 | The participant that sees the conflict applies fail on its own | k ≥ 3: breaks agreement with a safe arbiter, since a third participant that had not received the handover applied commit (run C18.6). k = 2: works if agreement is promised only to participants safe for T. Fails for correct ones (`step_needed_two`): A's retired validator set is corrupted early and gives B a false handover |
| 6 | Outcome "commit except for the forked participant" | The same as 5: R_1 has already certified commit when the conflict is found. A second statement of R_1 for T is incompatible with the first (run P1) |
| 7 | The descriptor pins each participant's validator set, and no handover of a participant is followed | Terminates, since all verifiers use one consensus state. But the retired validator set must then stay safe until the last verifier is done and not only until it has recorded the handover, and a participant that hands over before it locks cannot take part. (S2) gets stronger, so safety gets weaker |
| 8 | The descriptor pins a commitment to later handovers | Not possible: they are not known when F is signed |
| 9 | Participants confirm, and the later arbiters check the confirmations too | Blocks again: R_2 has recorded the handover of A, R_1 has not (run C18.1). So the later arbiters must not check them *against their recorded handovers*. Against F alone they can (Section 7) |
| 10 | Participants confirm, and only R_1 checks by (V2) | **Works** if the arbiters are safe. Section 7 adds the check of self-contained proofs, for unsafe arbiters that answer |

Candidates 2, 4, 6, 7 and 8 are decided by argument. The others have a run. Runs C18.1 to C18.6 are rows M3 to M8 of the paper.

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
| Non-triviality | `non_triviality`; that the requests are possible: `confirm_enabled`, `commit_enabled` |
| Joint custody | `one_outcome_for_all_custodians`; one custodian whatever the other does: `termination_whatever_others_do` |
| The step is necessary | `unaware_no_commit`, `step_needed`, `step_needed_three`, `step_needed_two` |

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

**Model.** `model.py`, `cross.py`, `roster.py`, `follow.py` and `combined.py` now have the rules of Section 1. There is no second copy of the old rules: they remain as the option `receipts` of `confirm.py`, for the rows that show the blocking.

*Forks at a handover* (`confirm.py`, section 18 of `run.out`; C18.n is the n-th single run there). An unsafe instance may show each verifier a different handover. For (k, m) = (2,1), (2,2), (3,1), 93 assignments per rule set. With `receipts` a live safe participant stays locked iff an arbiter is unsafe or crashed *or another participant is unsafe*. With `confirm`,
iff an arbiter is unsafe or crashed. Agreement fails under both iff every arbiter is unsafe and two participants are safe, validity never.

*Cooperative termination with confirmations.* In section 18, with forks at a handover of an arbiter, all participants safe and live, every assignment of the arbiters for (2,1), (3,1), (2,2): once one participant has frozen, all that have locked terminate in every case if the arbiters' certificates are checked by their own proof. If they are checked against the
recorded handovers, this fails iff an arbiter is unsafe. Agreement fails in both iff every arbiter is unsafe. Without handovers, sections 3 and 10 have it for every unsafe and crashed set, with the failures that the theorem predicts.

*Joint custody.* See Section 5a.

## 5a. Joint custody with confirmations

Every statement about a jointly held object counts only with a receipt of each custodian. So `Confirmed(T)` of the pair needs both, and a custodian confirms only when it has verified the locks of *both* custodians and of every other participant. For locks, confirmations and applications the two custodians are thus two participants of the descriptor, and the theorems hold for them
with k counted by instances.
- *One outcome.* With all arbiters safe and live, all custodians that are safe and live and have locked apply the same outcome (`one_outcome_for_all_custodians`).
- *Termination no longer needs both custodians.* A safe and live custodian terminates also if the other one is unsafe, crashed, or forks at a handover. In that case the pair may not confirm, and the outcome is fail. The old rules did not give this for a fork.
- *Validity.* If anybody correct applies commit, every custodian with a canonical checkpoint and (S2) has locked.
- *What confirmations do not repair.* The copies of the two custodians still diverge if one of them crashes, and one that has not locked must still be able to apply fail (runs J0, J3 to J5: same violations as before). Joint custody with cooperative termination still fails with everybody safe (run J2): one custodian freezes and the other applies, and neither statement has both receipts.

*Run* (section 10, "jointly held object, every unsafe and dead set"): custodians I and E, one other participant, one arbiter, 256 assignments. Agreement fails iff the arbiter is unsafe and two of the three holders are safe. A live safe holder stays locked iff the arbiter has crashed. The copies end apart iff both custodians are safe and one has crashed.
Fail on a free object at any height with the other custodian's receipt is in the model and not in Isabelle.

## 5b. The time bound (on paper)

The clock of the lower-bound model (`live`, with ticks and β) belongs to instances without validator sets, and the chain protocol in Isabelle has times only for signatures and corruption. A timed form needs, for each accepted certificate, the time from which all handover certificates before it exist. The model does not give this, since it allows a certificate of epoch e + 1 to exist
before the one that closes epoch e. So the bound is proved here. The proof of the theorem in Appendix A (bound t + C + m(g+1)(C+δ)) is complete as it stands in 932ef37. What was missing is how much time the confirmations need.

**Lemma (time for the confirmations).** *Let every instance of T be safe for T and live, let a correct relayer serve the transaction, and let s be the latest of the time of stabilization and the times at which the participants certify their locks. Let g' bound the number of handovers of instances of the transaction that one instance records while one request of T waits at it. Then every
participant has certified `Confirmed(T)` by s + (g'+1)(C+δ), unless it has applied an outcome before. If R_1 is still below height d at s' = s + 2(g'+1)(C+δ), it has certified `Commit(T)` by s', and every participant applies commit by s' + m(g'+1)(C+δ).*

*Proof.* Every instance is safe for T, so whatever one certified on its chain can be accepted by every other after recording handovers that exist (`all_can_be_shown`). As in the proof of the theorem, a request of T that is possible after such recordings is certified within (g'+1)(C+δ): in every period of length C + δ the instance records a handover or certifies the request, and a
submission stays valid until the next recording. At s all lock receipts exist. x_j stays locked for T, at version v_j, until an application, so `Confirm(F, Λ)` is possible at I_j from s until then (`confirm_enabled`), which gives the first claim. While R_1 is below d it certifies no fail, and no participant applies fail, since an outcome certificate contains a receipt of R_1. So at
s + (g'+1)(C+δ) all confirmations exist. `Commit(F, Γ)` is possible at R_1 from then on, as long as the height is below d and commit is not recorded (`commit_enabled`). So R_1 certifies commit by s'. Then the induction of the theorem applies with R_1's receipt given: m − 1 endorsements and one application, each within (g'+1)(C+δ). ∎

So a deadline that R_1 reaches no earlier than 2(g'+1)(C+δ) after the last lock is enough, against (g'+1)(C+δ) without confirmations.

**Not done.**
- No theorem has a clock except in the lower-bound model.
- Fails on a free object with a second custodian's receipt, and the divergence of copies, are not in Isabelle.
- The Isabelle theorem of Section 3 and the development of the chain protocol are not joined.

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
- After it, the theorem of Section 3 above in place of the proposition, marked M (`unaware_no_commit`, `step_needed_three`, `step_needed_two`), with its class of protocols. "For k = 2 the argument does not apply" is no longer right. Section 6.5 and the abstract of results may say "two or more".
- The remark on unsafe arbiters that answer: "termination fails exactly when an arbiter has crashed (run B)" becomes "or, with two or more arbiters, when the first one is unsafe".
- *Non-triviality*: status M (`non_triviality`, from the commit of R_1 on); the time for the confirmations is the lemma of Section 5b, on paper. After the locks every participant orders `Confirm(F, Λ)`, and R_1 orders `Commit(F, Γ)` below height d.
- *Old descriptors* (b): delete the last two sentences.
- *Status table*: theorem names from Section 5 above. All names of statements that mention the state machine now refer to the session `Atomic_Commit_Confirmed`.

**Appendix B.**
- B.2: the rule for Exit as in Section 1 above; in (d) delete the condition on the arbiters; the paragraph "The assumption on the arbiters in (d) is necessary …" becomes the reason for the self-contained proofs. In the third cost, delete "provided that the unsafe participant does not fork at a handover or the outcome is fail". Proof of (c): the exit with commit needs a confirmed lock.
- B.1 *Joint custody*: the sentence that its runs are without confirmations goes. The pair is live for termination of a safe custodian even if the other is not; "live only if both are" remains true for reaching a commit.
- B.3 *Lock-up*: the party that confirms last holds the option.
- Cost: 4C + 3δ, and who verifies what, as in Section 2 above.
- Implementation: the lock table has a confirmed flag.

**DEPOSIT.md.** The abstract, and the first two known limitations.

## 7. Unsafe arbiters that answer, and arbiters that fork

**Answer: (C).** The confirm rule of Section 1 lost something that is not forced: with it, an unsafe R_1 that answers can block. A small change of the guard of `Endorse` gives it back. What is forced is that every arbiter *answers*: it is live, and it does not fork at a handover. This is sufficient for the
new rule and necessary for every protocol in which one safe arbiter is enough for agreement. The arbiters need not be safe.

### 7a. The target

Agreement with one safe arbiter forces every arbiter to be live (Theorem 11 with s = 1). About their safety nothing should have to be assumed beyond what an answer needs.
- An outcome *stands* at R if every correct instance can accept R's statement for it, and, for a commit, self-contained proofs of all confirmations exist.
- R *answers* if, whenever some outcome stands at all arbiters before it, one such outcome stands at R too. It may certify anything else besides: both outcomes, or a commit without confirmations.

Target: a correct live participant that has locked terminates if every arbiter answers, whatever the other participants do.

### 7b. The rule

`Endorse(F, o, Ψ, Θ)`: as before, and for o = commit Θ has a *self-contained proof* of `Confirmed(T)` for every participant. It is checked from the checkpoint in F, not against the handovers that R_i has recorded. Everything else in Section 1 is unchanged.

Why it does not block as in M3: what R_1 accepted from an unsafe participant by (V2) gives a self-contained proof (`backed_cited`), and such a proof is valid at every verifier. Why it is not a loss of safety: the guards of the arbiters only got stronger, and a participant relies on its own verification of the locks and not on Θ.

### 7c. The candidates

| Candidate | Fate |
|---|---|
| Later arbiters check nothing (Section 1) | An unsafe R_1 certifies commit without confirmations, R_2 endorses, a participant that has not confirmed is locked (M12) |
| Later arbiters check the confirmations against their recorded handovers, always or only after a commit of the previous arbiter | The same thing: the check matters only for a commit. Blocks if a participant forks (M3) |
| Later arbiters certify before the decision that they have verified the confirmations, and endorse a commit only if they have | Works for two arbiters. For three it moves the problem: unsafe R_1 commits although R_3 has not verified, safe R_2 cannot tell and endorses, safe R_3 refuses. A further round has the same gap |
| A participant applies fail when R_1 certified commit without its confirmation, which it knows | Breaks agreement for correct participants: a retired validator set of the participant, corrupted late, forges the confirmation, so a safe R_1 is accused. Also, the safe R_2 has already endorsed commit, and another participant may have applied it |
| Arbiters certify the set of confirmations that they saw, and a commit without it is void | **Works**, if the set consists of self-contained proofs. This is 7b |

### 7d. Machine-checked

Theory `Confirm_Termination`, for the changed guard. All statements of Section 5 still hold with the same hypotheses.
- `termination_if_arbiters_answer`: every arbiter answers (`answers`, `stands`), I_j is safe for T, live and has locked, and every self-contained proof of a confirmation of I_j is true. Then I_j applies an outcome.
- `safe_first_answers`, `safe_later_answers`: a safe live arbiter answers. For a later one the earlier ones must have *one face*: what one correct instance accepted from them, every other can accept. This follows from a true anchor and (S2) (`anchored_one_face`), and is what an unsafe arbiter must do besides being live.

Theory `Fork_Blocks`, in the model of `Tradeoff` with handovers and corrupted validator sets:
- `fork_blocks`: let a protocol with two or more arbiters have NT, V for safe instances, and agreement whenever one arbiter is safe (its retired validator set is corrupted only after every participant has recorded its handover; a participant's at any time after its own). Let a handover contain no statement of another instance. Then for *every* arbiter R termination
  fails in an execution in which R has two branches, each obeying the rules and live, and every other instance is safe.
- Idea: Q sees one branch of R and the other arbiters, who followed the other branch. The same inputs arise when R is safe, its other branch is the work of a retired validator set, and all other arbiters are unsafe. In one world a participant has applied fail, in the other commit.

*Without late corruption.* `fork_blocks` and the theorem of Section 3 need a retired validator set that is corrupted. If validators erase their keys at a handover, an arbiter that forks can be convicted and is no longer waited for: `ERASURE.md`.

*Limits.* Liveness has no clock, as before. The two models are not joined. For one arbiter the theorem says nothing. "Answers" is a hypothesis about an unsafe arbiter and cannot be derived from anything.

### 7e. The condition on the participant's own keys

If a retired validator set of I_j forges its confirmation, R_1 is unsafe and another participant forks, I_j can stay locked (M15). (S2) allows this late corruption. This also seems to be forced, by an argument on paper that nobody has checked: a safe R_2 cannot tell this from the case that R_1 is safe and I_j unsafe, where it must endorse. So it endorses. Then I_j would have to apply a commit whose locks it
cannot verify, against validity, or fail, against agreement. The paper states the condition and does not claim that it is necessary. With keys erased at the handover the condition holds (`own_confirmation_true`).

### 7f. Joint custody with cooperative termination

Run J2 fails because `Out` and `In` of a jointly held object count only with both receipts, and the custodians order the freeze and the application independently.
- *Counting the custodians one by one* in Ω, as separate participants, removes the failure with every instance safe. This is Theorem 25 for one more participant. But with k ≥ 3 agreement then needs every participant to be safe, so one unsafe custodian can break it, and joint custody exists to tolerate one.
- *A candidate that would keep both* (paper sketch, not run, not proved): after a freeze the participants themselves, with every custodian counted, act as a second sequence of arbiters. The first certifies the outcome that Ω justifies, each later one endorses it once and only if it has not applied the other outcome, and a frozen participant leaves with the receipts of all. Two safe participants cannot then disagree, since
  both are in the sequence. It gives up termination in one case that Theorem 25(d) covers: all arbiters are unsafe and two participants have already applied different outcomes. It needs one more step per participant.

The paper keeps the restriction: a descriptor with a jointly held object and cooperative termination is not well formed.
