# Validators that erase their keys at a handover

**Question.** Three negative results use one move of the adversary: a validator set that has handed over is corrupted afterwards and signs for its past. Do they disappear if this move is impossible?

**Answer.** As statements about every protocol, yes. As executions of our protocol, one of three.

| Negative result | With late corruption | Without it, the same rules | Without it, other rules |
|---|---|---|---|
| A certified step before the decision is necessary (`step_needed`) | validity fails without the step | the step stays; it is no longer needed | the rule without it has the failures of the protocol and no more |
| An arbiter that forks at a handover blocks (`fork_blocks`) | blocks | **still blocks**: the set that forks is corrupt while active | an arbiter that is convicted is no longer waited for: does not block |
| A forged confirmation of a correct participant leaves it locked (run M15) | stays locked | **terminates** | |

So erasure alone unlocks only the third. For the first two it makes a different rule sound. That rule loses validity (first) or agreement (second) as soon as a retired set can be corrupted.

## 1. The control runs

`docs/design/scripts/atomic-commit/erasure.py`, section 19 of `run.out`. The model is that of `confirm.py`. `late` corrupts the retired validator set of a safe instance after everybody has recorded its handover; it now exists for arbiters too. Each pair below differs in `late` only.

1. *No confirmations, conflicting lock receipts count* (`evidence`; `no step` if the later arbiters check self-contained proofs of the locks). All arbiters unsafe, m = 1 and m = 2: with `late` validity fails, without it validity holds. Without `late`, over every assignment of unsafe and crashed instances for (k, m) = (2,1), (2,2), (3,1), `no step` violates exactly what
   the protocol with confirmations violates (93 assignments). Plain `evidence` does not at (2,2): it blocks if a participant is unsafe, because R_2 checks the locks against the handovers that it has recorded. The check of self-contained proofs is needed, the same change that `Endorse` has for confirmations.
2. *A forked arbiter.* The protocol blocks with one forked arbiter, with or without `late`. With the rule `convict` nothing is violated for one forked arbiter at (2,2), (2,3), (3,2), in every position, also together with an unsafe participant, and for two forked of three if the rest answers. With `late` for the one safe arbiter, `convict` loses agreement; the protocol does not.
3. *Run M15.* With the forged confirmation termination fails, without it nothing does.

**The two repairs of the exploration note.**
- *A repaired rule for forked arbiters is not needed.* The rule `convict` (two branches count as both outcomes) works in its first form, without a deadline for later arbiters.
- *Relayed handovers are needed, in one place.* If the first of two arbiters forks and the adversary may hide for ever a handover that a safe instance has recorded, the safe second arbiter never learns of the fork and `convict` blocks. If the second forks, it does not matter. The hypothesis is not new: `live_for` in the termination theorem already lets a live instance record handovers on certificates that exist.
- *One row stays.* With R_1 and R_3 unsafe, `convict` blocks if one of them certifies an outcome on one chain that the rules do not allow and is not convicted for it. If every endorsement of an unsafe arbiter is justified it does not.

## 2. The hypothesis

`erases` (theory `Closed_Epochs`): a member that signs the closing digest of an epoch while it is honest signs no other message of this epoch afterwards, whoever holds its state later. It erases the keys of the epoch *before* this signature leaves.

What stays possible:
- An honest member that never signed the handover, because it was down, keeps its keys and may be corrupted later. There can be n − q of them. They are counted.
- A member that was corrupt when it signed, and a member that kept a copy.
- Withholding anything: certificates, handovers, blocks, a boundary state.
- Within an epoch, signing at every later height by members corrupted later. **The hypothesis is about handovers only.** Erasure per height is not modelled and nothing here uses it: inside an epoch the theorems rest on (S1). A verifier that accepts a certificate without those of the heights before it would gain nothing from erasure per height alone.

It is a hypothesis on how honest validators behave, and nobody can check it from outside.

**Lemma (closed epoch), `closed_epoch`.** *A set of n members hands over with a certificate of q signers, and a verifier asks for κ. If at most κ + q − n − 1 members were corrupt when that certificate existed, every certificate of the epoch at threshold κ, whenever it is made, is for a digest on the chain that the handover closed.*

A set verified above its quorum keeps only part of its margin: for n = 100, q = 67, κ = 80 it is safe while active with 59 corrupt members and closed for ever with 46 (`margin_after_handover`). For κ = q the two numbers agree. This corrects "a retired set that was safe is safe for ever".

**Erasure does not give (S2) as the paper states it.** (S2) counts corrupt members when a certificate is used, and asks for at most 2κ − n − 1. With 31 members and κ = q = 21, ten corrupt members and ten that never signed the handover are 20 usable keys, and (S2) allows 10. What (S2) is *used* for does follow: every certificate on which a correct instance relies is on the chain that was certified while the set was safe. The theorems of
`Atomic_Commit_Confirmed` now ask for this (`followed_for`), and (S2) implies it (`S2_followed`), so they are stronger than before and none has changed its conclusion except `proposition_22b_accepted`: it puts the accepted digest below a digest of the chain and not on a timely certificate of its own.

## 3. Theorems

Session `Atomic_Commit_Erased`, theories `Sealed`, `Convictions`, `Unsafe_First_Arbiter`, `Blocked_And_Erasing`. `erasing F X` is (S1) and `erases`.

| Before | Now |
|---|---|
| Every theorem for an instance that is safe for T needs (S1) and (S2) | `erasing_safe`: (S1) and erasure are enough |
| `theorem_3_agreement`, `theorem_6_validity`: (S2) for one arbiter, for the participant that locked | `agreement_erasing`, `validity_erasing` |
| `termination_if_arbiters_answer`: no confirmation of I_j is forged | `termination_erasing`: hypothesis gone, by `own_confirmation_true`. This is the end of run M15 |
| `anchored_one_face`: an arbiter with a true checkpoint and (S2) shows everybody the same outcomes | `one_face_or_conviction`: *any* instance does, or it can be convicted. Nothing is assumed about it |
| Evidence against a validator set may be the work of a retired one | `erasing_innocent`: there is no conviction of an instance that is safe while active and erases |
| `fork_blocks`: an arbiter with two branches blocks | `termination_with_convictions`, `agreement_with_convictions`, `validity_with_convictions` |

**The rule.** Where `Apply` or `Endorse` needs a receipt of an arbiter for an outcome, an *unsigned* receipt will do if a conviction of this arbiter comes with it. The state machine is unchanged. What changes is the check that an honest validator makes of the signatures in a request (`honest_checks` in `convicting_lanes`). A commit still needs the confirmations: the proofs at the later arbiters and the participant's own.

**Conviction** (`convictable`): from the checkpoint in F, handovers that exist lead to a consensus state under which two certificates exist that no honest member can have signed both. Two branches, two handovers, a chain that goes on after its handover, and commit and fail in one epoch are of this kind. So is *one* certificate for a digest whose blocks are not valid (`invalid_digest_convicts`).

**Theorem (`termination_with_convictions`).** *Let every arbiter be convicted, or answer, or be safe while active, erase and be live. Then a live participant that is safe while active, erases, and has locked applies an outcome.* Any number of participants and arbiters; nothing is assumed about the other participants or about retired sets. *Agreement* needs one arbiter that is safe while active and erases.

*Proof.* An execution with the rule is an execution of the protocol without it in which each excused arbiter has signed the unsigned receipts (the sublocale `w`). An excused arbiter is convicted, so it is unsafe, and nothing was assumed about it.

*Hypotheses to know about.*
- `supplied`: for a convicted arbiter somebody writes the unsigned receipts.
- `sound_excuses`: an instance of F that was excused in *any* transaction is convicted from its checkpoint in F too. This excludes that a correct instance, in another transaction with a false checkpoint of a safe arbiter, accepted a conviction from the false checkpoint. It holds if all descriptors agree on the checkpoint (`sound_if_true_anchors`). The rule does not seem to need it. The simulation does, because it treats an excused instance as unsafe everywhere.
- *Availability*, in the model and not a hypothesis of a theorem: a digest determines its blocks, so whoever has the digest can show them. **`one_face_or_conviction` rests on this.** If a branch of Q closes an epoch with a digest and withholds the blocks under it, an instance that has recorded this handover can neither accept what another instance accepted from Q, nor show that the two conflict. Such an arbiter counts as silent.

**An execution with everything at once** (`Unsafe_First_Arbiter`), which is also the instance for the locales. P hands over, and its whole retired validator set is corrupted afterwards, so that it is no longer safe (`P_hands_over`, `P_corrupted_late`); P still is `erasing` (`participants_erasing`). The arbiter certifies commit although nobody has confirmed, is convicted, and Q applies a fail (`arbiter_convicted`, `Q_applies_fail`).

**`Commit_Blocked` and `Exit_Blocked` remain executions.** In both, the set that forks is corrupt while it is active and signs nothing late, so they satisfy the erasure hypothesis (`blocked_executions_erase`, `forking_sets_corrupt`). What removes them is a change of rules, and that needs no erasure: the confirmations (`Fork_Before_Confirm`, `Fork_After_Confirm`) and the self-contained proofs at `Exit` (`Fork_At_Arbiter`).

## 4. What erasure does not fix

**The first arbiter that certifies commit without confirmations.** Without erasure the later arbiters refuse it, since they verify proofs of the confirmations. The participants are then still locked, unless R_1 also certifies fail. With erasure and the rule:
- *The block is not valid* (no receipt, or one that does not show a confirmation): R_1 is convicted by this one certificate, and everybody applies an outcome. Proved, with the execution above.
- *The block names certificates that nobody signed.* Its form is valid. In the model this is not a conviction, because the state machine does not see signatures. In reality anybody who has the block sees that a signature in it does not verify. Adding this kind to `convictable` should be sound: an honest signer of the digest has checked the certificates. **Not proved**, and it is what is missing for "only silence blocks". It is also the row of Section 1 that stays.

**Joint custody with cooperative termination.** Run J2 fails with every instance safe and no corrupted set at all, so erasure is irrelevant to it, and there is nobody to convict. Counting custodians one by one repairs it for safe instances, and then one unsafe custodian can break agreement for k ≥ 3. The candidate of `TERMINATION.md`, 7f, is neither run nor proved. **Open.** The paper's restriction stays.

**Silence**, all arbiters unsafe, double spending by an unsafe participant, and a withheld boundary state are unchanged.

## 5. The symmetric protocol in place of the chain

It does not remove the block by a fork where one safe arbiter is to suffice: `fork_blocks` is about every such protocol, and at s = 1 the bound l > m/2, s ≥ 2(m − l) + 1 leaves only l = m. Convictions do, which is why they come first.

*The protocol over validator-set changes, as it would be.* Views with a rotating coordinator among the arbiters, as in `View_Protocol`. `Prepare`, `Accept` and `New` are statements on the chains of the arbiters, accepted by (V1) and (V2). A participant applies an outcome that l arbiters accepted in one view. A commit is prepared only with self-contained proofs of the confirmations. A convicted arbiter counts towards a quorum for `Prepare`, `Accept` and an empty `New`.

- *Gain:* m − l arbiters may be silent. With convictions, forks should not use up this number.
- *Cost:* 2(m − l) + 1 safe arbiters instead of one. For m = 4, l = 3 that is three of four. It suits a panel that everybody trusts together, and not two parties that each trust their own arbiter. There are also more certified steps, and views need clocks.
- *Agreement with convictions* should follow by the simulation of Section 3, since the agreement theorem allows an unsafe arbiter any statement. *Termination* is not clear: if a convicted arbiter may claim any view, two of them could drive the views up without end. Hence the restriction to an empty `New`.

Nothing of this section is proved for instances with validator sets.

## 6. What remains

1. A conviction by a certificate in a block that nobody signed, and with it: an arbiter that is not convicted and has certified an outcome that everybody can accept, answers.
2. `sound_excuses` removed, by a proof in which an excuse counts for one descriptor only.
3. The step before the decision: that the rule `no step` is right under erasure is a model result ((k, m) up to (2,2) and (3,1)), not a theorem.
4. `step_needed` and `fork_blocks` with the late corruption removed from their hypotheses, and a protocol *in that model* that has all the properties. The theorems of Section 3 are about the chain protocol, and the two models are not joined.
5. Joint custody with cooperative termination; the symmetric protocol over validator-set changes.
6. That a node does erase before it signs, also across a crash: a property of code, not modelled.
