# What is machine-checked, and what the proofs found

Isabelle2026 development in `proofs/atomic-commit/` (session `Atomic_Commit_Rosters`, plain HOL), first against `main.tex` at commit 2461f1f and
`CHANGES-ROUND-4.md`, now against bce22f3 and `CHANGES-ROUND-5.md`. The numbers of the statements are the same in both. Everything listed as proved builds without `sorry`, axioms or oracles.

**Result.** The rules as repaired in round 4 are right: Lemma 20, Proposition 22 (both parts), Theorem 3, Corollary 4, Theorem 6 and Lemma 24 go through, with rosters
corrupted at any time after they retire, strangers' records with any anchor, numbers and rule, members misled by old anchors, and unsafe rosters that sign any digest with any
claimed state. Several hold under less than the paper asks. No rule had to be changed for a proof. **Theorems 7 (termination) and 25(d) are false as stated** when an instance forks at a hand-off (defects 5 and 6: countermodels and repaired versions). Four other sentences needed repair or precision (below; the paper has the repairs since bce22f3), of which the
first was a real gap for an implementer.

**Both have since been repaired by a change of the rules, not of the promise.** A participant verifies the lock receipts before the arbiters decide and certifies `Confirmed`. Then Theorem 7 holds whatever the other participants do, and 25(d) whatever the arbiters do.
`TERMINATION.md` has the rules, the alternatives and the changes that the paper needs. The table below is about the old rules (session `Atomic_Commit_Rosters`); the table after it is about the new ones.

## Statements

"Stronger", "weaker" and "wider" compare with the paper.

| Paper | Status | Theorem | Remark |
|---|---|---|---|
| Lemma 1 (one chain) | proved as stated | `lemma_1_one_chain` | |
| Lemma 2 (contradiction convicts) | proved as stated | `lemma_2_contradiction_convicts`, `guilty_is_corrupt` | any number of corrupt members; the two certificates may carry different closing digests; contradiction is needed only for the valid blocks of one epoch |
| The pairs called contradictory (3.2, 8.1) | proved, each from every state | `decided_`, `endorsed_`, `applied_`, `out_in_`, `locked_contradictory`; `hand_offs_contradictory` | with the version check of `Apply` and `Exit`, the overwritten consumer entry, and the refusal always recorded |
| "At least f + 1" | proved | `overlap_bound`, `proper_rule_meets_both` | needs sound numbers; for the quorum rule soundness is also necessary (`sound_numbers_needed`) |
| Agreement needs b ≤ 2κ − n − 1 | proved, both directions | `agreement_threshold` | b, κ ≤ n |
| Conviction of j needs 2κ − n ≥ j | proved, both directions | `conviction_threshold` | with j = f + 1 it is the same condition as agreement at b = f |
| Lemma 20 (forks and closings) | proved as stated | `lemma_20_forks_and_closings_convict`, `lemma_20_two_closings_convict` | one digest with two hand-offs is Lemma 2, `hand_offs_contradictory` |
| Proposition 22(a) | proved as stated | `proposition_22a`, `one_true_entry`, `one_valid_chain` | |
| Proposition 22(b) | proved as stated | `proposition_22_fence`, `own_and_accepted`; for a lane `proposition_22b_accepted`, `proposition_22b_own` | the first half needs only a true anchor and (S2), the second only steadiness |
| — its weakest form | proved under a weaker hypothesis | `fence_general`, `no_contradiction_from_any_anchor` | see "The fence" |
| The condition after it (safe until every steady verifier has recorded) | proved | `sufficient_condition` | |
| (S1) and (S2) are both needed | countermodels | `S1_needed`, `S2_needed` | one roster of four in each epoch |
| Entries need the numbers (1a, Proposition 23(c)) | countermodel | `numbers_in_the_entry_needed` | the step that breaks agreement: one corrupt member closes a true and safe entry in favour of a stranger's roster |
| A digest adds a block (3a) | countermodel | `proper_extension_needed` | |
| Proposition 23(a) | countermodel | `proposition_23a` | no member of any roster is ever corrupt. Both ways to choose the start (the newest entry recorded; the end of any sequence with an entry of the anchor's epoch) let two verifiers accept contradictory outcomes, which (V2) forbids. At the level of what verifiers accept, not of a whole lane with the old rule |
| Proposition 23(b), a roster that grows | countermodel | `proposition_23b_grows` | rosters of 4 and 10 with f = 1 and 3, never more than f corrupt, safe at their own quorum; F asks for three signers. (V1) and (V2) are kept |
| Proposition 23(b), a roster that shrinks | proved | `proposition_23b_shrinks` | no certificate counts, so Proposition 8 applies (on paper) |
| Theorem 3, no two outcomes at one participant | proved under a weaker hypothesis | `theorem_3_one_outcome` | the participant is steady; nothing about (S2) |
| Theorem 3, agreement | proved as stated since bce22f3 | `theorem_3_agreement` | two steady participants; of one arbiter only a true anchor and (S2) (`anchored_for`). That it need not be steady is now part of the theorem |
| Corollary 4 | proved as stated | `corollary_4` | uses one anchor and one rule for both roles |
| Theorem 6 (validity) | proved under a weaker hypothesis | `theorem_6_validity` | the applying participant only steady; a receipt from every participant; one with a true anchor and (S2) has the lock on its chain and holds it until an application, also if it is not steady |
| Theorem 7 (termination) | **false as stated**; its last step proved under a repaired hypothesis | `committed_and_locked`, `others_safe`, `never_applies` (countermodel), `theorem_7_apply_enabled` | see defect 6. The time bound and the induction over the arbiters are not mechanized |
| Theorem 10(i) | proved under a weaker hypothesis | `theorem_10_i` | both participants steady; no arbiter with a true anchor and (S2). For lanes without the exit |
| Theorem 10(ii) | proved as stated | `theorem_10_ii_one_object`, `theorem_10_ii_given_up`, `theorem_10_ii_signed` | from every state; that the owner has signed F needs a chain that starts without locks |
| Theorem 10(iii) | proved, wider | `theorem_10_iii`; with the exit `theorem_25b_convicts` | for each arbiter some roster loses at least f + 1 members, whether one roster made both statements or two did. In a lane with the exit: every arbiter, or a third participant |
| Lemma 24 (evidence across rosters) | **proved**, wider | `lemma_24`, `evidence_across_rosters`, `judged_guilty` | the judge's nine tests are listed in `judged`; none executes a block. See "Evidence" |
| Theorem 13(b) | proved, wider | `theorem_13b_lanes` (the count alone: `theorem_13b`) | joined to the lane by Theorem 6. The participants that apply are only steady, the lanes may allow the exit, and b counts the members of that roster that are ever corrupted |
| Theorem 11 (liveness trade-off) | proved as stated | `theorem_11_tradeoff` in the locale `commit_protocol` | see "The trade-off" |
| Theorem 12 (every point is attained) | proved as stated | `theorem_12_every_point`; its parts `theorem_12_agreement`, `theorem_12_validity`, `theorem_12_nontriviality`, `theorem_12_termination` | for all finite sets of k ≥ 2 participants and m arbiters and all l, s with m/2 < l ≤ m and s ≥ 2(m − l) + 1, not only small sizes |
| Theorem 12, last sentence (the others may be unsafe) | proved as stated | `theorem_12_termination_unsafe` | |
| Theorem 12, the condition vτ > 4β | proved | `view_succeeds` | a view v > 1 with a live coordinator that no live arbiter has reached at stabilization ends with one outcome accepted by all live arbiters. That the condition cannot be weakened (row T4) stays a search |
| Theorem 25(a) | proved under a weaker hypothesis | `theorem_25a` | the two that apply are safe; of the arbiter and of the other participants only a true anchor and (S2) are used |
| Theorem 25(b), the two cases | proved as stated | `theorem_25b_safe`, `theorem_25b` | with participants that are only steady there is one more case, see defect 4 |
| Theorem 25(c) | proved | `theorem_6_validity` | it covers both ways of applying |
| Theorem 25(d) | **false as stated**; the guards' part proved under a repaired hypothesis | `never_leaves` (countermodel), `freeze_enabled`, `theorem_25d_exit_enabled` | see defect 5. That requests are ordered and receipts delivered in bounded time is not modelled |
| A statement that one steady instance accepted can be shown to every other one | proved | `all_can_be_shown`, `backed_evident`, `own_evident` | used in the proofs of Theorems 7 and 25(d) without being said. For an instance with a true anchor and (S2): the verifier first records the hand-offs it lacks, then accepts on the certificate or on a path |
| Theorem 25(b), the conviction, one roster or two | proved as stated | `theorem_25b_convicts` | at least f + 1 members of one roster of every arbiter, or of one roster of a third participant; nothing assumed about either |
| Refusals may be dropped when the object has passed v_j or the height has reached a_j | proved | `out_in_contradictory` (request `Forget`) | from every inherited state |
| Fail on a free object (3.2) | proved | `fail_on_free`, `no_effect` | only a fail, signed by the present owner, below a_j, at version v_j; it moves the version and nothing else. A record that has not locked the object has no effect on it if the present owner has not signed it, or from a_j on, or at another version |
| Proposition 8(b), first claim | proved as stated | `proposition_8b_stale` | for any sequence of requests at heights from a_j on |
| A refusal is kept until the object has passed v_j or the height has reached a_j (8.1) | proved | `refusal_invariant`, `refusal_kept_while_needed` | in every later state the refused record neither locks nor applies |
| It must not be dropped when the version changes (row E7) | countermodel | `refusal_dropped_early` | from any state with a free object one version below v_j |
| The key alone places an entry (7.3, row K2) | proved | `one_leaf`, `dictionary_is_a_function`, `updates_look`, `written_entry_stays` | under any root, also one that nobody made or can open. A root is a partial function of the key and an update changes it at one key only |
| What this does not give: an unopenable place | proved | `unopenable_stays` | no update elsewhere ever opens it |
| A sorted list of leaves is not enough (row K1) | countermodel | `sorted_list_fails`, `sorted_list_honest` | the paper's example; without overlapping leaves the list is right |
| A position beyond the number of blocks proves nothing (row K5) | proved, with a countermodel to the rule without the check | `blocks_shown`, `position_must_be_checked`, `planted_block` | from the inherited length on, only the roster's own blocks can be shown |
| Theorems 9, 13(a), (c), 15; Propositions 5, 8(a), 14, 16 to 19, 21, 26 | not reached | | `S2_needed` is the execution inside Proposition 21 |

### Under the rules with confirmations

Session `Atomic_Commit_Confirmed`, in `proofs/atomic-commit/confirmed/`. Theorems keep their names. Lemmas 1, 2, 20 and the fence do not mention the state machine and are used from the first session.

| Paper | Status | Theorem | Remark |
|---|---|---|---|
| Lemma 24, the pairs of a participant | proved | `lemma_24`, `participant_pairs_across_rosters` | also for the self-contained proofs of a cooperative termination (`proven`, `cited_proven`) |
| Theorem 3, Corollary 4 | proved, same hypotheses | `theorem_3_one_outcome`, `theorem_3_agreement`, `corollary_4` | |
| Theorem 6 (validity) | proved, same hypotheses | `theorem_6_validity` | the receipts are those of `Confirm` |
| **Theorem 7 (termination)** | **proved for all behaviours of the other participants** | `termination_whatever_others_do` | with the induction over the arbiters; eventual, the time bound is on paper. Hypotheses `live_for` and `fresh` are explained in `TERMINATION.md` |
| **Non-triviality** | proved from the commit of the first arbiter on | `non_triviality`, `confirm_enabled`, `commit_enabled` | that the confirmations are in time is on paper (`TERMINATION.md`, 5b) |
| **A step before the decision is necessary** | proved, for two participants or more | `unaware_no_commit`, `step_needed`, `step_needed_three`, `step_needed_two` | in the model of Theorem 11 with handovers; not joined to the lane's machine. `never_has_all` shows that the hypotheses are consistent, by a protocol that never commits |
| **Termination with unsafe arbiters that answer** | proved | `termination_if_arbiters_answer`, `safe_first_answers`, `safe_later_answers`, `anchored_one_face` | later arbiters check self-contained proofs of the confirmations; `TERMINATION.md`, Section 7 |
| **An arbiter that forks at a handover blocks, whatever the protocol** | proved, for two arbiters or more | `fork_blocks` | in the model of Theorem 11 with handovers; `TERMINATION.md`, Section 7 |
| (S2) can be replaced by what it is used for | proved | `followed_for`, `S2_followed`, `S1_S2_safe` | the theorems of this session assume `followed_for`, which (S2) implies |
| **Keys erased at a handover: a closed epoch** | proved, with the count κ + q − n − 1 | `closed_epoch`, `steady_erasing_covered` | theory `Closed_Epochs`; `ERASURE.md`, Section 2 |
| (S1) and erasure in place of (S2) | proved | `erasing_safe`, `agreement_erasing`, `validity_erasing`, `termination_erasing`, `own_confirmation_true` | session `Atomic_Commit_Erased` |
| **What one correct instance accepted every other can accept, or the instance it came from is convicted** | proved | `one_face_or_conviction` | the blocks under a digest are available in the model |
| **Convicted arbiters do not block** | proved | `termination_with_convictions`, `agreement_with_convictions`, `validity_with_convictions`, `erasing_not_convictable` | hypotheses `supplied` and `sound_excuses`, `ERASURE.md`, Section 3; all hypotheses met in `Unsafe_First_Arbiter` except those on liveness |
| Erasure does not exclude `Commit_Blocked` and `Exit_Blocked` | proved | `blocked_executions_erase`, `forking_sets_corrupt` | the set that forks is corrupt while active |
| Joint custody, lock to application | proved | `one_outcome_for_all_custodians` | custodians as participants. The fail on a free object with the other's receipt is not in it |
| Theorem 10 | proved, same hypotheses | `theorem_10_i`, `theorem_10_ii_one_object`, `theorem_10_ii_given_up`, `theorem_10_ii_signed`, `theorem_10_iii` | |
| Proposition 8(b), refusals | proved | `proposition_8b_stale`, `refusal_invariant`, `refusal_kept_while_needed`, `refusal_dropped_early` | |
| Theorem 13(b) | proved | `theorem_13b_lanes` | |
| Theorem 25(a) | proved as stated | `theorem_25a` | for k ≥ 3 all participants safe for the lane; under the old rules a true anchor and (S2) were enough |
| Theorem 25(b), (c) | proved | `theorem_25b`, `theorem_25b_safe`, `theorem_25b_convicts`, `theorem_6_validity` | |
| **Theorem 25(d)**, the guards | **proved without any assumption on the arbiters** | `freeze_enabled`, `cooperative_termination_enabled` | |
| The runs of defects 5 and 6 | Q's lock ends in each | `Fork_At_Arbiter`: `both_apply_commit`; `Fork_Before_Confirm`: `Q_applies_fail`; `Fork_After_Confirm`: `Q_applies_commit` | the last two meet all premises of the theorem on termination |
| Everybody safe, both commit | execution | `All_Safe_Commit`: `everybody_safe`, `both_apply_commit` | |

The assumptions can be met, all at once: `Handoff_Witness` is a lane of two participants and one arbiter that commits across a hand-off of the arbiter and one of a participant. One participant applies on a certificate of the arbiter's first roster, the other after it
has recorded the hand-off, on a path. The retired roster of the arbiter is then corrupted and signs a fail that counts under F's anchor. Every instance is safe for the lane (`all_safe`), and both apply commit (`both_apply_commit`, `attacked`). `Witness` is the same without hand-offs.
`theorem_12_every_point` gives an instance of the locales of Theorems 11 and 12 for every admissible size.

## The fence: the weakest hypothesis

The proof uses one fact about each entry: any two certificates that steady verifiers of the lane used under it, on the way of a walk from F's anchor, share a signer who was still honest at the
later of the two uses (`linked`). (S2) gives this by counting. Compared with (S2):

- Only entries that some walk of the lane reads matter. A successor recorded for a true entry that no walk of the lane reaches may be false.
- **F's anchor need not be true for agreement.** It must be the same for all verifiers, and the uses under the entries reached from it must be linked. Then no two contradictory statements are accepted. A true
  anchor is what joins the accepted statements to the instance's own chain, so Corollary 4 and Theorem 6 need it.
- Steadiness of the followed instance is not used for what others accept. It is used for what the instance does itself.

(S2) as written cannot be dropped, and neither can (S1): both countermodels keep everything else.

## The trade-off

**Model** (`Tradeoff`). An instance is a function from its history (requests, statements shown to it, ticks) to the statements it certifies. Statements may contain statements. In an execution every statement that a safe instance is said to have made, also inside another
statement, must have been certified by it; an unsafe arbiter says anything at any time. `live L β g`: the members of L tick for ever, and what one of them certifies is consumed by each of them before any instance has taken more than β ticks since the later of the certification and the moment g.
NT, V, AG and IT are the paper's four properties; V and AG allow any set of unsafe arbiters that leaves s safe ones, and IT has everybody safe.

**Theorem 11.** For at least two participants and s, l ≤ m: NT, V, AG and IT give m < 2l and s ≥ 2(m − l) + 1. In Lamport's form, with F = m − l arbiters that may be silent and M = m − s that may lie, this is m > 2F + M. One lemma (`sides_agree`) covers Claim 1 and the step at an unsafe Y: if one side commits when it
continues alone from E₂, the other commits when it continues alone from E₁, provided E₁ and E₂ differ only in the histories of arbiters common to both sides. The proof then needs no case for l ≤ m/2 beyond an empty Q.

**Theorem 12** (`View_Protocol`, `View_Termination`). The statement that was false in an earlier form is true as it stands now. The five rules are a machine that acts at once on each input: enter the highest view that m − l + 1 arbiters vouch for, start the timer, propose, prepare, accept, in that order. Agreement and validity hold in every
execution, stable or not, with up to m − s unsafe arbiters. Termination needs no bound on s: all m − l others may be unsafe, coordinate, equivocate and claim any view.
- The timing argument is shorter than the paper's. The moment t_v at which the first live arbiter starts its timer is not needed. It is enough to follow the arbiter a that leaves v first: its own Started(v) reaches everybody within one delay, and a counts vτ ticks from that statement on. Step (ii), that the first to leave has timed out, is `first_exit`.
- "At most 4β ticks" is exact in this model: after each delay the moment to look at is just before the tick with which a's clock would pass the bound, so vτ > 4β suffices, and not only vτ ≥ 4(β + 1).
- Where the clause for two outcomes is used: a proposal by a live coordinator is always valid, whatever the reports contain (`propose_cases`, `justified`). With "neither may be proposed" this step fails (row T6, not mechanized).
- Non-triviality needs that the first coordinator waits at least one tick for the locks, which "a fixed number of ticks" should say is positive.

## Evidence

Lemma 24 is true, and more is. For any instance, whatever its rosters did, let two verifiers with one anchor and one rule accept statements p and q. If p leaves a record that no rule removes and that blocks q,
and q leaves such a record against p or the two are separated by a height, then at least 2κ − n ≥ f + 1 members of one roster are convicted and all are corrupt.

- The participants in the lemma need not be steady in any further sense than that the final certificates are on their certified chain, and the arbiter's anchor need not be true.
- For R_1 no record of a fail is needed: the height decides.
- Only the closing digests between the two statements have to be opened, not all on the two walks.
- **The pairs of a participant are covered as well** (`participant_pairs_across_rosters`), which Section 13 lists as open: `Out(T)` against `In(T, o)`, `In(T, commit)` against `In(T, fail)`, and two locks on one
  version. The records are the object with its version and lock, the consumer of the version, and the refusal. For two locks of different lanes the two records must give the instance the same anchor and the same rule. If refusals are
  dropped at the height a_j, the judge also reads the height of the digest.
- What stays open is what the paper says: a state that nobody opens.

**The wording of bce22f3 against the theorem.** The definition of "leaves a record against" and of "separated by a height" are `leaves` and `apart_at`. The five kinds of records are, in the paper's order, `commit_leaves` with `decided_apart`; `endorsed_fail_leaves` and `commit_leaves`; `past_leaves`; `out_leaves` and `in_leaves`
(`gone`, `applied_here`); `locked_leaves` (`held`). Each property is word for word the one in the list. One difference: that the judge opens only the closing digests H_j to H_{j'-1} is read off the proof (`ordered_convicts`, `later_epoch_convicts`) and is not part of the theorem's statement.

## Defects

The first four are repaired in the paper since bce22f3. **The fifth and the sixth are new. At 178280c `main.tex` has both, and `rewrite/appendix-a.tex` has the sixth in its theorem on termination.**

**1. The size of a roster must be counted (2.1, 7.4). Gap.** The rule says that a roster is "a list of members with signature keys, and three numbers, which are its size n, its quorum q, and the number f", and that the numbers are sound if q ≤ n and 2q − n ≥ f + 1.
Nothing makes a follower compare n with the list, or the listed keys with each other. An unsafe roster can hand off to a list of seven members with the stated numbers n = 4, q = 3, f = 1. These are sound, and two
quorums of three among seven need not meet, so nobody is convicted, which is G8 again (`stated_size_must_be_counted`). In the proofs n is the number of members, and they fail with a stated one.
*Repair:* "The numbers are sound if the members are distinct, n is their number, q ≤ n and 2q − n ≥ f + 1." Or leave n out of the hand-off and count.

**2. (S2) does not say when a verifier acts. Imprecise.** "Whenever a steady verifier of the lane records a successor …, the roster of that entry is safe at that time." The verifier is an instance. Its members execute the block that
records at different times, and a member that catches up executes it long after the retired roster has been released. Read that way, (S2) never holds once a retired roster is corrupted, and the sufficient condition after the proposition
is false. The proofs need one moment only: the first at which the verifier's chain has a timely certificate over the block.
*Repair:* add "An instance records or accepts at the moment when a timely certificate of its own first covers the block in which it does so. An honest signer has checked the foreign certificate by then."

**3. "Serves" depends on F's rule. Unstated consequence (7.4).** The roster of an entry serves until a hand-off receipt *that counts under the entry* exists, hence one with κ(e) signatures. An instance hands off with its own quorum. If F asks for more and the
missing members never sign, the roster serves for ever in the sense of (S1) although the instance has moved on, (S1) then asks that it is never corrupted, and no statement of a later roster is accepted in the lane. No theorem is wrong, since such an instance is not live at the threshold.
*Repair:* one sentence: "With a rule above the quorum, both the end of a roster's service and the lane's progress wait for a hand-off receipt at F's threshold."

**4. The proof of Theorem 25(b) uses that the participants are safe for the lane, (S2) included.** It excludes p'' = p "because p froze and a safe participant with a frozen lock never certifies In". That speaks of p's own chain, while p' holds a *receipt* of In(T, commit) by p.
If p is only steady and a retired roster of p is corrupted, p' can exit on a forged In of p. With "safe" as now defined the step is right.
*Repair:* "… never certifies In, and by Proposition 22(b) p' accepts no other statement of p." The same half-sentence belongs where the proof of Theorem 25 says "being safe it never certified Out(T)".

**5. Theorem 25(d) is false if an arbiter changes its roster unsafely. Error (8.1).** The theorem says: if every participant is safe and live, the relay is correct and one participant freezes, then every participant that locked applies an outcome, "whether or not any arbiter is live". Nothing is
assumed about the safety of the arbiters. The proof ends: "Otherwise some In(T, o) is present, its final certificate is on the chain that certified it, and the participant applies o." A final certificate that one participant accepted need not be one that another can accept.
*Countermodel* (`Exit_Blocked`): two participants P and Q, one arbiter R, all rosters of one member, only R's first roster corrupt. R's first roster certifies Commit(T), and on another chain without Commit(T) it certifies a hand-off to a second roster that never signs. P is shown the first certificate and applies com. Q is shown the hand-off,
records it, and freezes. P's statement is In(T, com), so Q may not leave with fail. For com it needs a receipt of R that (V2) allows. Q's newest entry is the second one, which has no certificate, and Commit(T) is not under the closing digest that Q recorded. The first successor stays. Whatever Q executes from then on, on certificates that ever exist, its object stays locked
(`never_leaves`). Both participants are safe for the lane (`participants_safe`). A second roster that is alive does not help after the deadline: it certifies fail, and P has no In(T, fail).
*Repair, proved:* add to (d) "and every arbiter's anchor in F is true and (S2) holds for it". The arbiters may be dead and need not be steady. Then what one participant accepted can be shown to every other (`all_can_be_shown`), and a frozen participant always has a valid exit once each other participant has an Out or an In (`theorem_25d_exit_enabled`).
For arbiters that keep their roster (d) holds as it is, since every participant then counts certificates under the same entry. The text after the theorem should say that a lane whose arbiter forks at a hand-off can block for ever even if all participants cooperate; the two hand-off or outcome receipts convict the roster that did it.

**6. Theorem 7 is false if another participant changes its roster unsafely. Error (4.3), the same cause.** The theorem says: with every arbiter safe and live and a correct relay, a live safe participant that locks applies an outcome in bounded time, and "the other participants may be unsafe or dead". The proof hands the participant "the Λ that R_1 checked". What
R_1 accepted need not be acceptable to the participant.
*Countermodel* (`Commit_Blocked`): P's first roster is corrupt. It certifies its lock on one chain and a hand-off on another without the lock. Q is shown the hand-off first, R the lock receipt. R is safe and commits. Q needs a lock receipt of P for com, and by (V2) none can count any more. R will never certify fail. Q's object stays locked whatever Q executes (`never_applies`). R and Q are safe
for the lane (`others_safe`). A later arbiter that has recorded the hand-off is blocked in the same way when it is asked to endorse. So one unsafe participant can lock the others' objects for ever, without the exit and with safe and live arbiters; the lock receipt and the hand-off receipt convict it.
*Repair, proved for the last step* (`theorem_7_apply_enabled`): "the other participants may be dead. If the outcome is com, F's anchor is true and (S2) holds for each of them. For fail nothing is asked of them." Participants that keep their roster may be unsafe as the theorem says, since all verifiers then count their certificates under one entry.
A3 of Section 2.3, the row "outside chain" of Table 2 ("the lane blocks if any of them is dead") and the remark in 8.1 that recalls "its promise that the other participants may be unsafe or dead" need the same condition. The count of Theorem 12 is not affected: its model has no rosters.
*Better repair, proved:* the change of the rules in `TERMINATION.md`, which keeps the old promise. To accept the lock on the word of the arbiter gives up Theorem 6, and to accept it under a retired roster gives up Proposition 21(b); to check it before the arbiters decide gives up neither.

**Smaller points.**
- Lemma 24 asks for the record under "every closing digest on the two walks". Those from the epoch of the earlier statement up to the one before the later statement suffice.
- Section 13 can drop the sentence that there is no such lemma for pairs of a participant, if the paper takes the extension above.
- Theorem 3's first sentence needs only that the participant is steady.

The holes of the earlier rounds are all test cases here: the retired roster corrupted later (`S2_needed`), the member misled by an old anchor (any signature that carries a false closing digest is allowed, and counts under no true entry), two hand-offs of one epoch and the
honest successor (`evidence_across_rosters`), the poisoned anchor (successors are recorded for any entry and rule), the size-changing roster (thresholds per entry), the entry without the quorum, "safe" without the serving roster (`S1_needed`), and planted state (all pairs from every state).

## What the model leaves out

Signatures and hashes are perfect: a certificate exists exactly when its named signers have signed, and a digest fixes its chain and state. A member is honest for one epoch key; a member that restores an old record counts as corrupt. Relays, time bounds and liveness are absent for the chain protocol (Theorems 11 and 12 have their own model with ticks and delays, in which instances have no rosters). The dictionaries are functions of the key in the lane's machine; `Dictionaries` proves that the encoding gives this, and the two are not joined by a theorem. That a
valid request carries only existing certificates is what an honest member checks before it signs (assumption `honest_checks` of the locale `lanes`).
