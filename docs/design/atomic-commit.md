# pqois: atomic commit across instances

2026-12-22. Design lane. This file answers open problem (a) of `open-problems.md`: a step that touches several independent BFT instances either happens in all of them or in none. It gives the protocol with one arbiter and with a chain of arbiters, says which of the five properties holds under which assumption, and reports an exhaustive check of a small model (`scripts/atomic-commit/`). The proofs here are short pen-and-paper arguments. The paper has them in full, and the part about certificates, guards and roster changes is machine-checked in Isabelle/HOL (`proofs/atomic-commit/`; the paper's status table says which statements).

**Superseded in part (2026-12-22, later the same day).** `../../papers/atomic-commit/` turns this file into a paper with the proofs written out, and corrects three things here. The corrected statements are marked "Corrected" below. A referee pass on the paper the same day (`REFEREE.md` there) added items 4 to 10.
1. Termination (Theorem 3) is proved for arbiters that are safe and live. For unsafe arbiters that keep answering there is the model and no theorem.
2. A second instance that co-signs locks, one per version, does not stop every double sale (§3.5). The co-signer has to hold the object jointly.
3. Theorem 6 needed a sharper premise and a different proof; the paper's Theorem 11 is the statement to use. The bound is Lamport's N > 2F + M for consensus, and the paper's Theorem 12 shows every point is attained.
4. The number of victims of an unsafe participant is bounded while its corrupt members b stay below its threshold κ: at most ⌊(n − b)/(κ − b)⌋ per object version, and unbounded only from b = κ (§3.5).
5. Evidence convicts when the two receipts are of one *roster*. Two hand-offs of one epoch to different rosters are a contradictory pair too (§1.3).
6. The arbiter must keep answering for old deadlines, and a record stops being lockable at a height of the participant's own chain (§1.1, §1.2).
7. With the exit, a participant must remember which lane consumed each version. The exit's apply is a statement of its own, `EXITED` (§2.5).
8. A receipt from before a hand-off stays good under the closing digest; nothing has to be certified again (§1.4, §4.3).
9. The fence must protect the members of *every* later roster while they catch up, not only the next one (§4.3).
   *Superseded by item 12.*
10. Joint holding needs the pair fixed by the object's identifier, and does not compose with the exit (§3.5).

A second reader (`SECOND-READER.md` there) added these:

11. **Fail on a free object** needs the owner's signature on the record and a height below a_j, or a receipt that the other holder of a jointly held object locked or failed it (§2.1). Otherwise a stranger's record, or an old one, cancels what the owner signed since.
12. **The signed bytes carry the closing digest of the previous epoch**, and a follower counts only messages with the digest it recorded. The fence then protects verifiers only. Retired rosters owe nothing to members who join later (§4.3).
13. **A refusal is kept** until the object has passed version v_j or the height a_j is reached, not only while the version is unchanged (§2.5).
14. **Records kept for ever go into authenticated dictionaries**; the instance stores roots and requests bring paths (§1.2).
15. **Lemma 1 covers statements made in the epoch of the roster that certified them.** A later roster inherits an old chain and signs over whatever is on it, so receipts of its for inherited statements convict nobody (§1.3).
16. Every point of the trade-off was known to be attained for consensus and for ledgers; only the transfer to commit is ours. Its termination needs a rule for entering views that one arbiter cannot abuse (§3.6).

A third reader (`READER-3.md` there) added these. The paper has the proofs.

17. **A verifier walks from F's own anchor.** Hand-offs are recorded as successors of the entry they follow (epoch, roster, closing digest). The earlier rule, "start from your own newest record", let a stranger's lane with a false anchor for the arbiter break agreement with every instance safe (§1.4).
18. **F fixes a threshold rule, not a number**, from which each roster's κ(e) ≥ q(e) follows. A fixed number stops meaning anything when a roster changes size (§1.1).
19. **A statement counts only under a certificate of its own epoch, or under the closing digest of that epoch.** The start of an epoch is read from the closing digest in the certificates (§1.3, §1.4).
20. **Two hand-offs of one epoch at different digests convict**, also if they name the same successor (§1.3).
21. **A dictionary places each entry by its key alone.** Otherwise a root inherited from an unsafe roster can make honest members certify commit and fail (§1.2). Refusals and recorded hand-offs go into dictionaries too.
22. Only the owner that F names may freeze (§2.5). Reuse of a version of a jointly held object needs both holders safe (§3.5). If two outcomes were prepared in the highest view reported, either may be proposed (§3.6).
23. **An entry contains the numbers of its roster** (size, quorum, fault bound), and a successor is kept per entry *and rule*. Otherwise a stranger's lane that names the arbiter's true epoch, members and closing digest with a quorum of one lets a single Byzantine member put a false roster in the arbiter's place, with every instance safe (§1.4).
24. **A verifier records a successor only if its numbers are sound**, 2q − n ≥ f + 1. An unsafe roster can otherwise name four members with quorum two, and two contradictory receipts convict nobody (§1.3, §1.4).
25. ***Safe* across epochs has two parts** (§4.3): every roster is safe while it serves, and no roster is corrupted while the lane may still act on its certificates. The second alone says nothing about a participant after its lock.
26. **A digest of an epoch adds at least one block to the closing digest it carries**, and a path to a position beyond the length of a chain proves nothing (§1.3).
27. **Evidence across rosters** (§1.3): the closing digests and the record of the lane under them convict some roster without executing anything, if the old states can be opened. The earlier text blamed the later roster, which may be innocent.

The Isabelle development (`../../papers/atomic-commit/MECHANIZED.md`) confirmed items 23 to 27 and added these:

28. **The size of a roster is counted, not stated.** Numbers are sound only if the members are distinct and n is their number. A list of seven keys stated as n = 4, q = 3, f = 1 passes 2q − n ≥ f + 1 and has disjoint quorums `[RAN 16]` (§1.1, §1.4).
29. **When a verifier "acts"** (§4.3): at the first moment at which a certificate of its own, timely at that moment, covers a block that uses the foreign certificate. Members that execute the block later rely on the honest signers of that certificate.
30. **A roster's service ends by F's rule, not by the instance's quorum** (§4.3). If F asks for more signatures than the quorum and the missing members never sign the hand-off, the old roster serves for ever and the lane accepts nothing from its successors.
31. **Agreement needs less than "safe".** Participants need only be steady (each roster safe while it serves). The arbiter needs a true anchor and no roster corrupted while the lane may act on its certificates; what it certifies beside that is not accepted by anybody steady.
32. **Evidence across rosters covers the pairs of a participant too**: `FROZEN`/`LEFT`, the two outcomes of `APPLIED`, and two locks on one version if both lanes follow the instance from one anchor under one rule (§1.3).

**Tags.** `[READ x]`: read in this lane, at the place named; §9 says how much of each source. `[READ via X]`: another file says so and I did not open the source. `[RAN n]`: section n of `scripts/atomic-commit/run.out`. `[MEMORY]`: recall, unchecked. `[INFERRED]`: my reasoning.

**Short names.** v2 = `architecture-v2.md`; core = `core-v3.md`; AG = `aggregation.md`; OP = `open-problems.md`. Paper names are in §9.

**Words.** An instance is *safe* if no two certificates of it, at the thresholds in use, state contradictory things. This follows if at most f of its members are Byzantine; at threshold k it follows up to 2k − n − 1 of them. It is *live* if a valid request relayed to it after the network stabilises is certified within a bounded time. An instance can be live and unsafe. A *participant* holds an object that the step changes. An *arbiter* decides or endorses the outcome.

---

## 0. Results

`[INFERRED, checked on the model where a run is cited]`

1. **Agreement needs one safe arbiter in the chain, and nothing from the participants.** If the participants themselves are the chain, it needs nothing at all (§2.3). Safe participants never apply different outcomes unless every arbiter named in the record is unsafe. If they do differ, the safe participants' own chains hold two contradictory receipts of *every* arbiter, and where the two are of one roster they convict at least f + 1 of its members.
2. **Termination needs every arbiter live. That price cannot be avoided.** If one safe arbiter out of m is to be enough for agreement, every one of the m must be live (§3.6). This is Lamport's bound N > 2F + M with F = m − l and M = m − s. The chain is the extreme point of the trade-off and every other point is attained, so OP's question A-ii is settled.
3. **"Commit only if everyone locked" need not rest on the arbiter.** If a commit travels with the lock receipts and each participant checks them, an unsafe arbiter cannot fake a commit. All it can fake is a *fail*, because a fail is a claim about an absence. AG §5.4 has participants check only the arbiter's receipt; this is a change.
4. **Containment is a bound per lane, not in total (Corrected).** Each victim loses at most what they put into the step. An unsafe participant can sell one object in several lanes, with every arbiter and every other participant safe: in at most ⌊(n − b)/(κ − b)⌋ with b < κ corrupt members, which is two at b = f + 1 of 3f + 1, and in any number from b = κ on. This is the strongest counterexample found (§3.5).
5. **Two contradictory statements convict without the block headers between them.** This is slightly stronger than core §1.6. It is needed, because an unsafe arbiter can put commit and fail on one chain with no fork at all (§1.3).
6. **Locks must have no timeout.** One participant unlocking on its own clock breaks agreement with every instance safe, and the trace contains no evidence against anyone.
7. **A dead arbiter need not block for ever if all participants are up.** They can leave together (§2.5). With three or more participants this costs a new assumption, one unsafe participant can force it on everyone, and it conflicts with sealing to the arbiter's outcome.
8. **Seal to the payment, not to the decision.** A payload sealed to "the instance that pays me applied commit" opens only if the sender was paid, whatever the arbiters did (§2.6).

---

## 1. Objects

### 1.1 The founding record

One canonical record F, hashed to **T = H(F)**. T names the lane, and every message below carries it.

| Field | Content |
|---|---|
| participants, j = 1…k | instance id; anchor (an entry: epoch, roster with its size, quorum and fault bound, closing digest of the epoch before); threshold rule κ_j(·); object id x_j; **object version v_j**; last height a_j of I_j at which this record may still lock; effect on commit. On fail the owner stays the owner |
| arbiters, i = 1…m, in order | instance id; anchor; threshold rule κ_i(·) |
| deadline d | a height of the first arbiter R₁ |
| payloads | per payload: hash of the ciphertext, custodian, sealing policy (§2.6) |
| exit rule | none, or the cooperative exit of §2.5 |
| owners' authorisations | signatures over all of the above |

Rules for a valid record:
- A threshold rule gives κ(e) for the roster of each epoch from its size and quorum, with q(e) ≤ κ(e) ≤ n(e); the hand-off names both and the fault bound f(e). The numbers are sound if the members are distinct, n is their number, q ≤ n and 2q − n ≥ f + 1; whoever checks counts the members. F's anchors must have sound ones. A fixed number fails when rosters change size: at κ = 21, a roster that grew from 31 to 100 with 21 corrupt members, well within its f = 33, certifies both outcomes, and one that shrank below 21 certifies nothing `[RAN 13]`. κ, n and f below are those of the epoch in question.
- An instance that is both participant and arbiter has one anchor and one rule: safe at κ as a participant does not imply safe at a lower κ′ as an arbiter.
- Participants are distinct instances, and so are arbiters. Several objects at one instance are one entry with one lock.
- Every instance the step touches is a participant with an object to lock, including one that only creates an output (§4.1).
- A record that names a jointly held object does not allow the exit (§3.5).
- An effect may only move what the instance already holds, or it labels what it creates with the instances it depends on (§3.5, item 5).

### 1.2 What an instance records

**Participant, per object:** `FREE(v)` or `LOCKED(T, v)`. The version rises by one on every outcome, commit or fail. There is no timeout. With the exit it also keeps, for every past version, the lane that consumed it (§2.5).

**First arbiter, per deadline d:** the set of lanes committed before height d. The set freezes at d. Fail is then a derived fact: "at height ≥ d, T is not in the set for d". Abandoned lanes cost the arbiter nothing to store. An early fail is stored explicitly in the same place.

**Later arbiters, per lane:** the one outcome endorsed.

An arbiter must never forget a committed lane while that lane can still be asked about. If it does, a later query reads as fail, agreement breaks with everyone safe, and the arbiter's honest members have contradicted themselves and are convicted `[RAN 5g]`. When it prunes, it keeps the frozen root of the set for good and answers a request that carries the path.

It must also never stop answering. Anyone may submit a signed record at any time. If an arbiter refuses questions about old deadlines, a record that never locked can lock late and never come free, with everyone safe `[RAN 5h]`. A last lock height a_j does not cure this alone, because the heights of two instances are unrelated `[RAN 5i]`; with an arbiter that always answers there is no such state `[RAN 5j]`. The height a_j is what makes an old record harmless for good without anyone's help. Before it, a final certificate for fail retires a record that has not locked, by raising the object's version.

A later arbiter has no height at which its record is final. It keeps one outcome per lane as long as the lane can be asked about.

Anyone can add to these records by founding lanes, so they must not grow in the state. Each kind (committed lanes by deadline, endorsed outcomes by lane, consumed versions by object, refusals by lane, recorded hand-offs by the entry they follow and the threshold rule) is an authenticated dictionary. The instance stores the root; a request brings the path that shows an entry present or absent. The entries are on the chain, and someone has to serve them.

The key alone must determine where an entry is, as in a sparse Merkle tree. A roster inherits its roots, and an unsafe predecessor may have built anything under them. In a sorted list of linked leaves it can plant two that overlap; an honest successor inserts a lane by splitting one, the other still shows the lane absent, and the honest members certify commit and later fail `[RAN 14]`.

Three details keep a participant's honest members out of trouble when the inherited state contradicts itself `[RAN 14]`: an application checks that the object is at version v_j; it overwrites whatever entry the version has; and a refusal is recorded even if another operation is recorded for the version. The tree of blocks is inherited too: a leaf planted beyond the stated number of blocks proves nothing, and every reader of a path compares the position with that number `[RAN 14]`.

None of this makes the instance answer. An unsafe roster can leave a root that nobody can open at T, or a lock at the wrong version, and then the lane waits although the present roster is honest.

### 1.3 What a certificate proves, and whom two of them convict

A **receipt** is a statement leaf, its path to a chain digest, and κ RATIFY signatures on that digest (core §1.2). Statements used here: `LOCKED(T, x, v)`, `REFUSED(T)`, `COMMIT(T)`, `FAIL(T)`, `ENDORSED(T, o)`, `APPLIED(T, o)`, `EXITED(T, o)`, `FROZEN(T)`, `LEFT(T, o)`. Attached receipts belong to requests and not to statements, so a relay may replace one by any other valid receipt for the same statement.

**The contradictory pairs** are: `COMMIT`/`FAIL`; two endorsements; `APPLIED` with two outcomes; `LOCKED(T, x, v)`/`LOCKED(T′, x, v)`; `FROZEN`/`LEFT`; and two hand-offs of one epoch, to different rosters or at different digests `[RAN 13]`. `FROZEN`/`EXITED` is *not* one: everyone who leaves by the exit certifies both.

**Lemma 1 (contradiction convicts).** Call two statements contradictory if no sequence of valid blocks contains both, from whatever state it starts. Take two receipts of one roster in one epoch, for contradictory statements, neither of them in the chain of the closing digest H that its own certificate carries, with thresholds k and k′. At least k + k′ − n members signed both digests, and every one of them is Byzantine.

*Proof.* The count is quorum intersection. An honest member signs under one H per epoch, only digests that extend its last one, and only after executing the blocks since H. Its two digests would therefore lie on one chain whose blocks since H it had executed, and those would contain both statements. ∎

- The judge reads the start of the epoch from H in the certificates. A start taken from another hand-off, which an unsafe predecessor can supply, or from heights that a member writes as labels, convicts honest members `[RAN 13]`.
- With k, k′ ≥ q this gives at least f + 1 members.
- The judge does not need to know whether the instance forked or executed wrongly on one chain. Core §1.6 covers only the fork.
- Signer by signer, for n = 4, 6 and 7: a contradictory pair exists exactly when at least k + k′ − n members are Byzantine, and no honest member is ever in the intersection `[RAN 9]`.
- It needs durable ratify records. One honest member restored from an old backup can be convicted `[RAN 9]`.
- **Receipts with f + 1 signatures are not enough.** They prove that some honest member signed, if the instance is safe. If it is not, two of them need not share a signer and convict nobody `[RAN 9]`. Herlihy–Liskov–Shrira accept f + 1 `[READ HLS §6.5]`; that is sound for their use and gives no accountability.
- Two certificates of one roster in one epoch also convict if neither digest extends the other, or if one goes on after the other's hand-off `[RAN 13]`. A digest must add a block to H, or an honest member that signed H itself could be convicted by a hand-off planted in H's last block.
- With k, k′ ≥ q the count is f + 1 only for sound numbers (§1.1).
- **Across rosters** the judge compares closing digests and the record of T under them, and executes nothing `[RAN 16]`. If the first statement is not under its epoch's closing digest, that roster forked. If it is, and the record it wrote is missing under some later closing digest before the second statement, the first roster whose closing digest lacks it is convicted. If the record is there throughout, the roster of the second statement is. A commit at a height of d or more, or a fail below d, convicts by itself. The proof is the paper's lemma on evidence across rosters. It needs somebody to open the old states at T; an unsafe roster can prevent that.
- The same judge serves any pair in which the earlier statement leaves a record that no valid block removes and that excludes the other statement: at a participant the object's version and lock, the lane that consumed a version, and the refusal. For two locks on one version in two lanes, both records must give the instance the same anchor and rule. Only the closing digests between the two statements need to be opened.

### 1.4 What a verifier checks on a foreign receipt

1. The instance id is the one in F, and the epoch is reached from F's own anchor by hand-off certificates, each signed by the outgoing roster. The verifier stores each hand-off as the successor of the entry (epoch, roster with its numbers, closing digest) that it follows, under the threshold rule by which it was counted, and only if the new roster's numbers are sound, for which it counts the listed keys itself. It walks from F's anchor along these. A hand-off recorded in another lane helps only if it is on that walk. Starting from the newest record of any lane, or matching the anchor by epoch number, or leaving the numbers out of the entry, lets a stranger's lane with a false anchor put a false roster in the arbiter's place `[RAN 13, 15]`.
2. Every signer is in that epoch's roster, with no duplicates, there are at least κ(e) of them, and the message carries the closing digest of the entry.
3. A statement made in the epoch of the newest entry on the walk needs a certificate of that epoch. One made in an earlier epoch of the walk needs a path to the closing digest of that epoch, and no signature beyond the recorded hand-off. So a lock or an outcome certified before a hand-off stays usable, also if its instance has died since `[RAN 8, (b) and (c)]`.
4. The path is correct, its position is within the length that the digest states, and the leaf names T, the object and the version.
5. The bytes signed include the domain tag, the instance id, the epoch, the height and the closing digest of the epoch before.

§4.3 gives the freshness rule that goes with step 3.

---

## 2. The protocol

### 2.1 One arbiter

1. **Found.** The parties agree on F and sign it. Registering F with the arbiter is needed only if something is sealed to the arbiter's outcome (§2.6).
2. **Lock.** Instance I_j orders `LOCK(F)` if: F is valid and authorised by x_j's owner; x_j is `FREE(v_j)`; I_j's height is below a_j; and d ≤ h + W_j, where h is the height of a certified head of R₁ shown with the request and W_j is I_j's longest permitted lock. A stale h only shortens the lock. I_j certifies `LOCKED(T, x_j, v_j)`.
3. **Refuse (optional).** If x_j has passed version v_j, or is locked at v_j by another lane, I_j may certify `REFUSED(T)`. Both conditions are permanent, because every outcome raises the version.
4. **Decide.** Anyone relays the k lock receipts. R₁ orders `COMMIT(T)` in a block of height below d if all k verify and no outcome is recorded. From height d the outcome is `FAIL(T)`. R₁ may also record fail early, on a `REFUSED(T)` receipt or a signed withdrawal by a party named in F.
5. **Apply.** I_j, holding `LOCKED(T, v_j)`, orders the outcome:
   - *commit* on R₁'s receipt for `COMMIT(T)` **and the lock receipts of all other participants**;
   - *fail* on R₁'s receipt for `FAIL(T)`. This is also allowed when x_j is still `FREE(v_j)`, if x_j's owner signed F and I_j's height is below a_j: it retires the record. For a jointly held object the height does not matter if the request shows that the other holder locked or failed it for T `[RAN 10]`. Every request carries F, and every guard checks that all owners it names have signed it.

   It then sets the object to `FREE(v_j + 1)` in the successor state and certifies `APPLIED(T, o)`. The receipts it relied on stay in its block, as evidence.

Validators of different instances never talk to each other. Relaying is any interested party's job, and a relayer can delay but not forge.

### 2.2 The chain of arbiters

Steps 1–3 are unchanged. R₁ decides as in step 4.

- **Endorse.** For i > 1, R_i records `ENDORSED(T, o)` for the first o it is shown with receipts of **all** of R₁, …, R_{i−1} for o, and all lock receipts if o is commit. It never endorses a second outcome. It has no deadline of its own.
- **Final.** An outcome is final when receipts of all m arbiters agree on it. Each participant checks all m, not only the last.

Two parts of this are easy to get wrong:
- **Checking only the last arbiter throws the benefit away.** Then the last arbiter alone breaks agreement, with R₁ safe `[RAN 5e]`.
- **The order matters.** If two arbiters decide independently and both must agree, one can commit just before its deadline while the other fails. The step is then stuck for ever, with every instance safe and live `[RAN 5b]`.

Each party can also ask for a higher κ_i from an arbiter it trusts less. That raises the Byzantine count at which the arbiter becomes unsafe to 2κ_i − n_i, and lowers the silent members it tolerates to n_i − κ_i.

### 2.3 Who the arbiters are

The parties choose them, by name, in F. An instance's own policy may refuse some. Four useful choices:

| Arbiters | Agreement fails only if | A lane blocks if | Good for |
|---|---|---|---|
| one outside instance R | R is unsafe | R is dead | a counterparty instance that may be down: the lane fails at d and the objects come back |
| the participants in order, (I₁, …, I_k) | never, among safe participants | any participant is dead | swaps between instances: nobody new is trusted |
| (R, I₁) or similar | both are unsafe | either is dead | the party at I₁ who does not trust R |
| one participant | it is unsafe | it is dead | two-phase commit; the cheapest |

The second row deserves attention. In a swap, each party already depends on both instances: on the one holding the object it gives and on the one holding the object it receives. If any participant is safe, the chain contains a safe arbiter, so Theorem 1 holds with no assumption left over: there is either agreement among the safe participants or no safe participant to protect. `[RAN 1, the lines with arbiters = first participants]` What the choice adds is exposure to the other side's outages.

### 2.4 Cost

`[INFERRED; δ is the message delay; block waiting time excluded]`
- An instance certifies in 4δ (core §1.4) and a relay takes δ. One arbiter: lock, relay, decide, relay, apply is 14δ, about 0.7 s at 50 ms. Each further arbiter adds 5δ.
- A participant checks k − 1 lock receipts and m outcome receipts for commit, and m for fail. At n = 31, with 69 kB lists `[READ via AG §5.2]` and no shared heads, k = 2 and m = 1 cost 138 kB per commit against 69 kB for the outcome receipt alone. Receipts that share a head share the certificate, so the busy case is far cheaper (AG §5.4).
- The messages are the instances' own agreements plus relayed receipts: k locks, m outcomes, k applies.

### 2.5 The cooperative exit

If an arbiter dies, every locked object waits for it. If F allows the exit, the participants can leave without it. This is the old cooperative termination idea for two-phase commit `[MEMORY]`, with certificates and an irrevocable step.

1. A participant in `LOCKED(T)` may order **freeze**: it certifies `FROZEN(T)` and will no longer accept the arbiters' outcome directly. One that has neither locked nor applied T certifies the same and will never do either. If the refusal is dropped when an earlier version is consumed, the old record can lock after the others left with fail `[RAN 10]`. It has no effect once the object has passed version v_j or the height a_j is reached, but F chooses both, and a stranger could fill the state with refusals that never lapse, so it goes into a dictionary by lane `[RAN 14]`. Without a `FROZEN` of another participant only the owner that F names may ask for the freeze: before version v_j the present owner may be an outsider to the lane `[RAN 10]`. The question is about the past, so a participant keeps the lane that consumed each version. One that forgets certifies `FROZEN` after `LEFT`, the others fail while it committed, and its honest members are convicted, with everyone safe `[RAN 5k]`.
2. A participant that has already applied o certifies `LEFT(T, o)`, with the final receipts for o. It certifies one of `FROZEN` and `LEFT`, never both.
3. With one such statement from every participant: if some `LEFT(T, o)` is present, the outcome is o; if all are `FROZEN`, the outcome is fail. The participant certifies `EXITED(T, o)`, not `LEFT`.

`[RAN 3; one arbiter, k = 2 and 3]`
- With all instances safe, agreement holds on every schedule, and a dead arbiter no longer blocks. A dead participant still does.
- A freeze is a commitment. After it, the lane needs every participant, even if the arbiter comes back. Owners should ask for it only when they believe the arbiter is gone.
- **One unsafe participant can force the exit.** It certifies `FROZEN`, and everyone who is shown that must freeze, with every arbiter safe and live. A further dead participant then blocks the lane, which it could not do without the exit `[RAN 10]`. An owner can also freeze after the arbiters committed and turn the commit into a fail. So Theorems 3 and 4 do not hold for lanes that allow the exit.
- **With three or more participants, agreement now also needs the participants to be safe.** An unsafe P₂ tells P₁ "frozen" and P₃ "left with commit", so P₁ fails and P₃ commits `[RAN 3a]`. P₂ is convicted by the pair. Adding a fallback arbiter X that decides from the same statements restores agreement unless X is unsafe too, or R₁ is.
- Step 1's second sentence is necessary. Without it, a frozen participant waits for ever on one that never locked `[RAN 3b]`. The model found this; I had missed it.

### 2.6 Sealed payloads

Three ways to tie a payload to the outcome, using construction A's formulas over (authority, event):

| Sealed to | Opens only if | Fails when |
|---|---|---|
| the arbiter's commit | the arbiter released its commit key | the arbiter is unsafe: it can open the payload and certify fail `[RAN 7c]` |
| the commit of **every** arbiter in the chain | all released | every arbiter is unsafe |
| **`APPLIED(T, commit)` at the instance where the sender is paid** | that instance applied commit | that instance is unsafe, which the sender already bears |

**Recommended: the third, or the third AND the second.** The sender's question is "was I paid?", and the instance holding the payment answers it. The payload then opens only against payment, even when the arbiter is unsafe `[RAN 7f: agreement fails, the seal does not]`. It costs one more instance decision before opening.

Rules:
- **An arbiter in a chain releases its commit key only after the whole chain's certificate exists**, not after its own endorsement. Otherwise a safe R₁ and an unsafe R₂ open the payload while no final outcome exists `[RAN 7a, 7b]`.
- **Do not combine the exit with a seal to the arbiter alone.** The arbiter commits and releases while the participants, frozen, leave with fail `[RAN 7d]`. With the seal on the apply this cannot happen `[RAN 7e]`.
- An authority erases the commit key when it certifies fail.
- **Binding.** T contains the ciphertext's hash, so the ciphertext cannot contain T. The parties reserve a lane number ℓ at each releasing authority first, seal under ℓ, put ℓ and H(ciphertext) in F, and the authority binds ℓ to T once. A participant whose owner depends on the payload locks only after seeing that binding. Without it, a second record using the same ℓ could trigger the release.
- **Custody.** A custodian is one more participant: its lock is its receipt for the ciphertext. Commit then implies that the ciphertext was stored.
- None of this shows that the content is what was promised. That needs a dispute after opening.

---

## 3. The five properties

U is the set of unsafe instances. "Checked" means that every assignment of safe/unsafe and live/dead to every instance was enumerated for (k, m) = (2,1), (2,2), (2,3), (3,1), (3,2), over the complete state space, and the property failed exactly where the theorem says `[RAN 1]`.

### 3.1 A1, agreement

**Theorem 1.** If at least one of the m arbiters is safe, no two safe participants apply different outcomes of T. No assumption is made on participants or on the network. *(No exit; §2.5 gives the exit's version.)*

*Proof.* A participant applies o only with receipts of all m arbiters for o. Let R_i be safe. It certifies one outcome for T: for i > 1 it endorses once, and for i = 1 commit needs a height below d while fail needs its absence at height d or later. So every applied outcome equals R_i's. ∎

**It is tight.** If all arbiters are unsafe, two safe participants can be split `[RAN 1, 4a]`. With one arbiter the trace is: both lock; R₁ certifies commit; P₁ applies it; R₁ certifies fail; P₂ applies it.

A1 as OP states it ("no two instances") cannot hold when a participant is unsafe, because what an unsafe instance "applied" has no meaning. It has to be read over safe participants.

### 3.2 A2, validity

**Theorem 2.** If a safe participant applies commit, every participant instance certified `LOCKED(T, x_j, v_j)`. Every *safe* participant really did hold x_j locked for T, from its lock until it applied an outcome of T. No assumption is made on the arbiters.

*Proof.* The participant checked all lock receipts itself. A safe instance certifies only what it did, and only an outcome of T ends the lock. ∎

If participants trust the arbiter for this instead, one unsafe arbiter makes P₁ commit while P₂ never locked `[RAN 5f]`. For an unsafe participant the theorem gives a receipt, not a fact; §3.5 says what the receipt is worth.

### 3.3 A3, termination

**Theorem 3 (Corrected).** If every arbiter is safe and live, then after the network stabilises every live safe participant that locked applies an outcome, within m + 1 instance decisions and as many relays of the latest of stabilisation, the deadline and its own lock. Unsafe arbiters that still certify an outcome with a valid prefix do not block in the model `[RAN 1]`; nothing obliges them to.

*Proof.* From height d, R₁ has an outcome with a valid receipt. By induction each live R_i is eventually shown a full valid prefix and certifies an outcome that has one. The participant is then shown a complete chain. ∎

**It is tight.** One dead arbiter blocks every locked participant `[RAN 1, 4b]`. The exit narrows this to "every participant live". If an instance is neither timely nor dead, nothing false happens; the objects stay locked.

A dead *participant* blocks nobody when the arbiters are outside instances: the lane fails at d.

### 3.4 A4, non-triviality

**Theorem 4.** If all instances are safe and live, all owners go through with the step, nobody withdraws, and the lock receipts reach a block of R₁ before height d, every participant applies commit `[RAN 2]`.

"Nothing fails" has to include the network being timely, as in Gray and Lamport's non-triviality condition `[READ GL §2]`. It also needs R₁ to include the receipts. An R₁ whose leaders leave them out until d produces a legitimate fail, and **no evidence**.

### 3.5 A5, containment

**Theorem 5.**
- **(i)** A safe participant applies at most one outcome of T, whatever U is.
- **(ii)** Suppose a party in lane T gave up its object under commit and, once the step has settled everywhere, does not hold what it was promised. Then the instance holding the promised object is in U, or the instance holding its own object is in U, or every arbiter is in U.
- **(iii)** In that lane, the party loses at most what it put in, plus the use of it while locked.
- **(iv)** Every violation of A1 among safe participants leaves two contradictory receipts of *every* arbiter. Every double sale on one version leaves two of the seller's instance. Two such receipts of one roster convict at least κ + κ′ − n ≥ f + 1 of its members. No honest member with a durable record is ever convicted.

*Proof.* (i) Applying consumes the lock, and T names a version that never returns. (ii) If the party's own instance, the other instance and some arbiter are safe, then by Theorems 1 and 2 the other object was locked for T and goes the same way. (iii) An instance touches only the object named in F. (iv) An A1 violation needs commit and fail receipts from each arbiter, and a double sale needs `LOCKED(T, x, v)` and `LOCKED(T′, x, v)`. Both pairs are contradictory; use Lemma 1. ∎

On the model, every state in which A1 fails carries a contradictory pair for every arbiter, and no safe instance ever has one `[RAN 1]`.

**What containment does not mean.** This is where the statement in OP needs correcting.

1. **It does not bound the total loss.** *The strongest counterexample* `[RAN 4c]`: P₁ is unsafe; P₂, P₃ and both arbiters are safe.
   1. P₁ certifies its object locked for lane T.
   2. P₂ locks for T, R₁ commits T, P₂ applies commit.
   3. P₁ certifies the same object, same version, locked for lane U.
   4. P₃ locks for U, R₂ commits U, P₃ applies commit.

   Every lane is individually atomic and every safe instance behaved. One object has been sold twice. Each buyer's loss is bounded by its own payment. How often it can be sold depends on the seller's instance: pairwise contradictory receipts have disjoint sets of honest signers, κ − b at least in each, so with b < κ there are at most ⌊(n − b)/(κ − b)⌋ of them `[RAN 9]`. For n = 31 and κ = 21 that is two at b = 11, three at b = 16, and no limit from b = 21.
2. **It does not make evidence timely.** The two receipts sit on different instances' chains. Nobody is obliged to compare them, and with different arbiters nobody has reason to. Evidence exists once someone holds both.
3. **It does not cover silence.** An arbiter that stops, or that censors receipts until the deadline, and a participant that certifies `LOCKED` and then never hands the object over, leave no contradictory pair. The loss is the lock-up, or the object at the unsafe instance, and nobody is convicted.
4. **It is not compensation.** Evidence supports exclusion. Nothing is staked.
5. **It does not stop at the lane if effects create claims.** Suppose the commit effect at a safe I₁ mints a token standing for an object at an unsafe I₂. Then everyone who later holds that token is exposed to I₂, without having been named in advance. So effects may only move what the instance already holds, or the created object carries the label "depends on I₂" for its whole life. Plain swaps have no such spread.

**What does bound the total:**
- **For arbiters, a cap that works.** An unsafe arbiter can split every lane open at it, all at once. The locks sit in the participants, so a safe participant can refuse new locks once the value locked under one arbiter reaches a cap. Total exposure to that arbiter is then the cap.
- **For participants, a second holder (Corrected).** A second instance E named by the object's policy that co-signs locks, one per version, stops two locks on one version `[RAN 4c, 4d, 4e]`. It does not stop this: the unsafe instance lets lane T on version v commit, then locks version v + 1 for another lane as if T had failed; E sees a new version and co-signs, and no two receipts are contradictory `[RAN 4i]`. E has to follow the object: co-sign each lock and each outcome in order, validating against its own copy `[RAN 4j–4l]`. Then a double sale needs both unsafe, or every arbiter of the first lane unsafe. The object's identifier must fix the pair, or an unsafe seller names another E in the next lane. Every statement about the object needs both receipts. If both holders are safe, the owner can reuse a version once both last heights have passed without a lock or a fail; an unsafe holder can still cancel the new operation by a late lock receipt `[RAN 10]`. If only one of the two locks, the other has to apply the fail to a free object, or the copies part `[RAN 10]`. A record that names such an object must not allow the exit: one holder can freeze while the other applies, and then neither statement counts `[RAN 10]`. This is the arbiter chain applied to the object, with the chain's price: a dead E stops the object. It answers OP's A-iii: preventable exactly when one of the object's holders is safe.
- **A cheap partial form.** R₁ commits each (instance, object, version) at most once. That stops double sales among all lanes that share a safe first arbiter `[RAN 4f, 4g]`. It does nothing across arbiters, nothing for a resale on the next version `[RAN 10]`, and only R₁ may apply the rule: a later arbiter that refuses would block the lane.
- **A conservation rule at the asset's home**, for fungible assets (`participant-trust.md` §5.2).

### 3.6 Why a chain, and what else is possible

**Theorem 6 (adapted from Tas–Tse–Wang, Theorems 2 and 11).** Take m arbiters under partial synchrony. Suppose A1 holds whenever at least s arbiters are safe. Suppose also that any l live arbiters are enough for a participant to finish without hearing from the other participants, with commit if it and they were shown all locks in time. Then l > m/2 and s ≥ 2(m − l) + 1.

*Proof sketch.* Pick live sets L₁ and L₂ of size l, overlapping as little as possible, and make exactly L₁ ∩ L₂ unsafe. P₁ and L₁ are shown all locks and hear nothing from the rest, so P₁ commits. P₂ and L₂ never see P₁'s lock, so P₂ fails after the deadline. Neither side can tell that the others are slow and not dead. If l > m/2 the overlap has 2l − m members, so 2(m − l) arbiters are safe and A1 is broken. If l ≤ m/2 the overlap can be empty and all are safe. ∎

| m | s (safe needed) | l (live needed) | form |
|---|---|---|---|
| m | 1 | m | the chain of §2.2 |
| 3 | 3 | 2 | their triangular composition |
| 4 | 3 | 3 | circuit |
| 5 | 3 | 4 | circuit |
| 7 | 5 | 5 | circuit |

The inequality is Lamport's N > 2F + M for consensus, with F = m − l silent and M = m − s lying members `[READ his 2002 note, Approximate Theorem 1]`. UpRight's 2u + r + 1 and Flexible BFT's quorum conditions are the same trade-off `[READ in part]`. TTW show that every point meeting the bound is achievable for ledgers `[READ TTW Theorem 1, Lemmas 7–9]`; the paper's Theorem 12 gives a commit protocol for every point, the agreement of Castro and Liskov among the arbiters with quorums of l, whose agreement holds in the model exactly down to s = 2(m − l) + 1 `[RAN 11]`. That the bound is attained is known (Lamport's note names Castro–Liskov). An arbiter must enter a higher view only on statements of m − l + 1 others and start its timer on l: with one statement, a single arbiter that is neither live nor dead prevents every outcome `[RAN 11, a simulation]`. The view timer must exceed four delays, exactly so for l < m, and if an unsafe arbiter got two outcomes prepared in one view, a proposal of either must be valid `[RAN 12]`. So a lane that must survive a dead arbiter cannot also rest on a single safe one. The liveness-favouring points need a real agreement protocol run among the arbiters. Letting three arbiters decide independently and taking any two is not one: it gets stuck when one is dead, and splits when one is unsafe `[RAN 5c, 5d]`.

The exit escapes the bound only because it uses the participants.

---

## 4. Known attacks

### 4.1 The Byzcuit replays

Sonnino et al. replay recorded messages of one run of a cross-shard commit into another, against both shard-led and client-led protocols, with every shard honest. They name two causes: messages are not bound to a session, and shards that only create outputs see just the second phase `[READ BZ §3–6]`.

| Attack | Here |
|---|---|
| Old pre-accept replayed in the vote phase | A lock receipt names T, hence the object version. A version is locked and consumed once |
| Old pre-abort replayed in the vote phase | A refusal is certified only if permanent, so replaying it says something still true. R₁ decides once in any case |
| Old accept or abort replayed in the second phase | Applying needs `LOCKED(T)`, which the first application consumed |
| Accept replayed to an output-only shard, creating the output again | Every touched instance locks. An output-only one locks a counter object at a version. This is Byzcuit's dummy object |

The model reproduces two of these when the rule is removed. Without versions in the record, P₁'s object locks again for the same T and the old commit is applied twice `[RAN 6a]`. An output-only instance that does not lock creates its output twice `[RAN 6c]`. With the rules, the same bound shows neither `[RAN 6b]`. The refusal row is argued, not run.

Byzcuit's session number is a maximum over the objects' sequence numbers, which shards must cache per transaction. Naming every version in a hashed record does the same work with no cache.

### 4.2 Lock-up griefing

- **A party that never locks.** The others wait until d. The bound is W_j, the participant's own limit. The party that is trusted more should lock first; early refusal and withdrawal shorten the wait.
- **The last party to lock holds a free option** until d: it can watch prices and then decide. Short deadlines shrink it, nothing here removes it. Xue and Herlihy hedge it with premiums under synchrony `[READ XH abstract only]`.
- **Nobody can be blamed.** A fail does not show who caused it. A missing receipt may be one that was withheld by a relayer or left out by the arbiter's leader. So no penalty may be attached to "your lock did not arrive".
- **An arbiter that never decides** locks everything for as long as it is dead. That is Theorem 3's assumption, the reason for the exit, and the second reason for a cap per arbiter.
- **Unlocking on a local timeout is not a remedy.** P₁ locks and times out; P₂ locks; R₁ commits on the genuine receipts; P₂ applies commit. All instances safe, agreement broken, no evidence `[RAN 5a]`.

### 4.3 Certificate replay across steps and across membership changes

**Across steps:** covered by T and by the domain, instance, epoch and height in the signed bytes.

**Across membership changes** there is a real gap, which epoch numbers do not close `[RAN 8]`: the arbiter commits in epoch 1 and hands off to epoch 2. Later the retired epoch-1 members are corrupted, and certify fail in epoch 1's name. A participant that has not heard of the hand-off accepts it. Checking hand-offs when they are presented does not help, since the attacker does not present them.

Any one of these closes it:
1. **Fence.** The retired roster keeps its duty until every participant holding a lock on the arbiter has recorded the hand-off. The model holds under this rule. A dead participant extends the duty.
   - This is enough only if every finality message carries the closing digest of the epoch before, and followers count only messages with the digest they recorded. Without it, a member of roster 3 that starts from an anchor at epoch 1 can be led to a false history by the corrupted roster 1, and verifiers would accept what it signs. The alternative is that roster 1 stays safe until every member of every later roster has passed its epoch `[RAN 8]`.
   - Misled members cost liveness. New members should be given an anchor in the epoch before their own.
2. **A window.** Each side accepts receipts only while its anchor is younger than a stated period, and rosters stay accountable for that long after retiring. For lock receipts this is automatic if the period exceeds W, since the arbiter takes them only before d. A participant still waiting after the window must fetch a fresh anchor from a source it trusts.
3. **Erasure.** Honest retiring members destroy their ratify keys. It cannot be audited.

So *safe*, in every theorem above, means two things for an instance that changes rosters: each roster is safe while it serves, and it stays safe for as long as someone in the lane may still act on its certificates. The first is needed for a participant: after its lock nobody in the lane looks at its certificates, and a corrupt next roster could apply either outcome `[RAN 15]`. The recommendation is 3 together with 2.

Three precisions. (i) An instance with only the first property is *steady*; agreement and validity need no more of the participant that applies. (ii) A verifier acts at the first moment at which a certificate of its own, timely then, covers the block that uses the foreign certificate; a member that executes the block later relies on that certificate. (iii) A roster serves until a hand-off receipt at *F's* threshold exists. With a rule above the quorum, a hand-off that only the quorum signs ends nothing for the lane: the old roster must stay safe, and nothing of its successors is accepted.

The same argument applies to a participant's old roster forging a lock receipt. The harmed parties are those who anchored F in that epoch, so parties should anchor at the newest one.

### 4.4 An arbiter that tells different participants different things

With one arbiter this is the violation of §3.1. It harms the party whose side committed, and the pair convicts κ + κ′ − n members. In a chain it takes all m, and convicts in all m. An arbiter with fewer than κ + κ′ − n Byzantine members cannot do it.

---

## 5. Against the literature

- **Gray–Lamport**: the properties are stability, consistency, non-triviality and non-blocking. Two-phase commit blocks when its coordinator fails, and Paxos Commit replaces the coordinator by a replicated one `[READ GL §2–4]`. Here each arbiter is itself replicated, so "blocks" means that a whole instance has lost liveness. Guerraoui and Wang study the exact costs in delays and messages `[READ abstract only, via a search summary]`; I did not compare the 14δ with their bounds.
- **Herlihy–Liskov–Shrira**: closest to the single-arbiter protocol. Their certified blockchain orders commit and abort votes from the *parties*; ours decides on lock receipts from the *instances*, so the arbiter need not hear from owners. They sketch why tolerating asynchrony forces a common decision point `[READ HLS §6]`. They make no use of an unsafe certified blockchain.
- **Zakhary et al. (AC3WN)**: also a witness network with a two-way state change. The atomicity lemma assumes that the witness network does not fork `[READ AC §4.2, Lemma 5.1]`. Theorem 5 is about what is left when it does.
- **Atomix**: client-driven; a client that disappears leaves funds locked until someone else unlocks `[READ OL §IV-C]`. Here anyone can relay and the deadline is the arbiter's.
- **RapidChain**: the output shard first moves each input to itself by a separate one-input transaction, then spends them together `[READ RC §4.4]`. A failed step leaves the moved inputs at the output shard. That avoids locks for fungible coins, and does not fit unique objects or instances that trust each other differently.
- **Chainspace**: has a threat model with dishonest shards, claims that evidence then pinpoints the parties or shards at fault, and shows that an auditor who re-executes the full history detects a shard that introduced an invalid transaction `[READ CS threat model; Security Theorem 3 with proof]`. Lemma 1 needs two receipts and no re-execution, and covers only contradictory statements.
- **Zhao 2007** (arXiv cs/0612083): replicates the coordinator of two-phase commit with a Byzantine agreement whose primary justifies its proposal by a decision certificate, the participants' signed registrations and votes `[READ §1–3]`. That certificate is our set of lock receipts; there only the replicas check it. Participants are single processes.
- **SpiralShard**: sequential endorsement, final when the whole group has endorsed; one honest shard per group gives safety `[READ SP §IV–VI, Theorem 1]`. The chain is the same mechanism with the group named by the parties and not sampled. Its cross-shard transactions fall back on standard two-phase commit.
- **Tas–Tse–Wang**: serial composition is safe if either chain is safe and live if both are; the converse is tight `[READ TTW §1, §4–6]`. Our chain is serial composition specialised to one decision per lane. They also note that when an overlay's safety rests only on its parts' safety, accountability carries over; Theorem 5(iv) is an instance.
- **Zamyatin et al.**: correct cross-chain communication is impossible without a trusted third party or synchrony `[READ ZA §3, Theorem 1, Corollary 1]`. The arbiter is that third party, chosen by the parties.

I found no prior protocol that combines a chain of deciders, participants checking the lock receipts themselves, and a conviction statement for every violation. The search was short: the papers here and two arXiv queries.

---

## 6. The model

`scripts/atomic-commit/`: `model.py` (protocol, exit, sealing, removed rules), `roster.py` (a roster change in mid-lane, and members who join after two), `signers.py` (Lemma 1 member by member, and how many contradictory receipts one roster can issue), `cross.py` (a second formulation of the protocol, with heights and joint holding of every statement), `tradeoff.py` (the proof of the liveness trade-off run on random protocols, and agreement of the protocol that meets the bound), `views.py` (termination of that protocol: one view with every schedule, and whole runs by sampling), `follow.py` (false anchors, rosters that change size, and whom a judge convicts across a hand-off), `dictionary.py` (dictionaries, an object and the tree of blocks in an inherited state), `combined.py` (false anchors, late corruption, late joiners and second hand-offs in one enumeration), `evidence.py` (the judge across rosters; numbers and stated sizes of a roster), `whole.py` (whole runs of the view protocol for two live arbiters), `run.py`, `run.out`. Run `python3 -I run.py`; it takes up to half an hour on a laptop.

**Abstraction.** Each instance is one certifying log. A safe one emits only what its rules allow; an unsafe one emits any statement of its own at any time. Every certificate stays in a pool from which anyone may be shown anything, at any time or never. That covers loss, delay, reordering and replay. The deadline passes when the scheduler says so. Dead instances may stop at any point.

**Bound explored.** The state spaces are finite and enumerated completely, with no depth limit. The limits are in the configurations:
- one lane, k ≤ 3 participants, m ≤ 3 arbiters, also with the participants as the arbiters;
- the exit with one or two arbiters;
- a roster change of one participant or of the arbiter, with two participants and one arbiter; up to two changes when anchors can be false or rosters change size;
- two lanes only for double sales and for competition over one object;
- at most two versions of an object.

Agreement, validity, single application and evidence are checked in every state. Termination is checked in every state where no live instance has a step left to take.

**What it does not cover.** Time (all bounds in Theorem 3 are argued, not run); the inside of an instance; wrong use of cryptography; more than two lanes; effects; the exit combined with a roster change. Theorem 6 is about all protocols; `tradeoff.py` tests its proof on random ones and does not enumerate protocols.

---

## 7. A first implementation

A plan, with no code written.

**What fits already** `[READ the files named]`
- `pqtr-sched`'s `Resolver` (`lanes.rs`) is R₁: it admits one outcome per lane, only before the deadline, and fail at the deadline. It separates applying a block from committing it, and issues a `Decision` only after the local commit. A lane of kind `LightClient` with H(F) as its `verifier` parameter and an `Evidence` implementation that checks k lock receipts is step 4.
- `Master::resolve` releases the admitted outcome's key and erases the lane. `Formula::all` expresses "every arbiter" and "arbiter and paying instance".
- `pqtr-tske`'s `Net` lets the test drive every delivery and inject messages for corrupt seats, which is what replaying the model's traces needs.

**What does not fit**
- **The harness's `Cert` must not be used as evidence.** It is a quorum of precommits of one round, and `Evidence::DoubleVote` needs one round. Two certificates from different rounds share signers who may have moved between rounds legitimately. RATIFY has to come first.
- `Block` carries an outcome number and release digests. It has no state, so there is nowhere to put a lock.
- `Resolver` never admits failure from evidence, which an endorsing arbiter must. A lane with three outcomes (commit, fail, never) and an unreachable deadline does it without changing the code; a proper endorsement lane would be cleaner.
- `Resolver` keeps every lane it founds. The unregistered form of §1.2, where fail is an absence, is new.

**Steps**
1. RATIFY over the harness: one signed message per member per height, the extension rule, a certificate of κ signers, and Lemma 1's judge. Test it with two Byzantine members of four.
2. A statement tree per block and a receipt type, with the checks of §1.4.
3. The participant table (`FREE`, `LOCKED`, versions) as a pure state machine, with lock, refuse and apply. Leave the exit for later.
4. R₁ on `Resolver`, then the endorsement lane.
5. Three instances of four members: two participants, one arbiter. Replay `run.out` traces 4a, 4c, 5a, 5f, 6a and 6c, each with its rule on and off, and compare the convicted seats with the model's.
6. A second arbiter: traces 5b, 5e, 7a and 7b.
7. Sealing to the paying instance's apply, as an own-chain lane at that instance.

**What to prove first:** Lemma 1, then Theorem 1. Both are statements about certificates only and need nothing about the agreement protocol inside an instance.

---

## 8. Changes for the other files, and weak points

**For the sibling files** (applied 2026-12-22):
- AG §5.4 step 4 and v2 §2.4 step 4: a participant should check the lock receipts as well as the arbiter's.
- OP A.1: A1 should range over safe participants. A5 (iii) should say "in each lane"; there is no total bound without an endorser, a cap or a home rule. A5 (ii) should add those who hold objects at an unsafe instance.
- OP A.4 item 2: each arbiter must check the whole prefix, not only its predecessor, and participants must check all m.
- v2 §2.4: seal to the paying instance's apply by default.
- Core §1.6 item 1: Lemma 1 also covers invalid execution on one chain.
- OP A.4 item 5: the second instance must hold the object jointly; co-signing locks is not enough.

**Claims that most need scrutiny:**
1. **Lemma 1's honest member** executes everything it ratifies. A member that ratifies on another's word can be convicted. State-synced joiners need the cross-epoch form, which is only sketched.
2. **Theorem 6** carries a known bound to one decision per lane. The premise that a participant finishes without hearing from the others is mine, and the exit violates it on purpose.
3. **"Live but unsafe"** in Theorem 3 means that the instance still certifies *some* valid answer for whoever asks. An unsafe arbiter that answers one participant and not another is not live in this sense.
4. **The per-arbiter cap** assumes that objects have a value the instance can compute.
5. **The participants as the chain** give agreement for free. They do not remove a party's exposure to an unsafe instance that holds the object it is buying (§3.5), and they make every participant's outage everyone's problem.

---

## 9. What was read

All from local copies or arXiv. "Read" is the parts named, not whole papers.

| Name | Paper | Read |
|---|---|---|
| GL | Gray, Lamport, *Consensus on Transaction Commit*, arXiv cs/0408036 | §2 in full; the end of §3; the paragraph on message delays; the rest by search |
| HLS | Herlihy, Liskov, Shrira, *Cross-chain Deals and Adversarial Commerce*, arXiv 1905.09743 | §2 properties; most of §6 |
| AC | Zakhary, Agrawal, El Abbadi, *Atomic Commitment Across Blockchains*, arXiv 1905.02847 | §5.1; §4.2 by search |
| BZ | Sonnino, Bano, Al-Bassam, Danezis, *Replay Attacks and Defenses Against Cross-shard Consensus*, arXiv 1901.11218 | §1–4.3, §5.2–6, §7.1 in part |
| CS | Al-Bassam et al., *Chainspace*, arXiv 1708.03778 | S-BAC Theorems 1–2 with proofs; Theorem 3's opening |
| OL | Kokoris-Kogias et al., *OmniLedger*, ePrint 2017/406 | §IV-C, by search output |
| RC | Zamani, Movahedi, Raykova, *RapidChain*, ePrint 2018/460 | §4.4 |
| SP | Lin, Li, Zhang, *SpiralShard*, arXiv 2407.08651 | parts of §IV and §V-A; Theorems 1–2 |
| TTW | Tas, Tse, Wang, *A Circuit Approach to Constructing Blockchains on Blockchains*, arXiv 2402.00220 | §1–2, §4–6.1; no appendices |
| TB | Sheng et al., *TrustBoost*, arXiv 2210.11571 | Theorem 4.1's proof in part; not used |
| ZA | Zamyatin et al., *SoK: Communication Across Distributed Ledgers*, ePrint 2019/1128 | Theorem 1 and Corollary 1 |
| XH | Xue, Herlihy, *Hedging Against Sore Loser Attacks*, arXiv 2105.06322 | abstract |

Not read: XCLAIM (ePrint 2018/643) beyond a word search, which shows a collateral design that does not fit an unstaked setting; the IBC specification; Guerraoui's 1995 paper and Skeen's. Shapiro's and Lewis-Pye's grassroots transactions are taken from OP.
