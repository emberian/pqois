# pqois: trust chosen by the participant, from a web of trust to a nation's court

2026-12-21. Design lane. Nothing here is built or proved. Companion files: `limits.md` (a bare "§n" with no decimal refers to it; "§n.m" refers to this file unless another file is named), `variables.md` (R/K/X/H/O numbers), `architectures.md` (A, B, C), `questions.md` (a marked addendum at its end carries the changes this file proposes), `scripts/participant_trust_costs.py` with `scripts/participant_trust_costs.out`. The sibling file `committees.md` (layered random committees, permissionless pools) appeared as I finished; I read its §0, §1.1–1.2, §2.5, §4, design D1, §6.1 and §11 (about 150 of 525 lines), and §7.4 reconciles the two.

## The brief, in ember's words

> "So basically I'm hoping our own construction is flexible enough that it can scale from webs of trust to these other things, up to the participant really. You may find the 'sovereign cell' models of the ~/dev/breadstuffs kinda interesting idk. i'm against totalizing architectures and towards flexibility, and i have in mind a mixed society of AIs and humans, with the legacy nations also still existing for a while at first idk....."

Standing context: foundational research, not a paper pipeline; no $DREGG staking; early negatives test crude versions.

## Tags

- `[READ src, extent]`: I read it in this lane.
- `[READ via X]`: a note I read says so with its own READ tag. X is one of: `limits` (the limits ledger and its sources), LS-nn (landscape file nn), PA (prior-art report), L13, NR (negatives revisited), A2 (pqtr-a-2 report).
- `[SNIPPET]`: a search-result excerpt fetched in this lane, page not opened. Saved under `<scratch>`.
- `[RAN]`: `scripts/participant_trust_costs.py`, a model with named constants, not a measurement.
- `[INFERRED]`: my reasoning. `[MEMORY]`: rests on something I did not open in this lane.
- For breadstuffs: **code** means I read the source or a test; I ran nothing. **plan** means a document that describes something not built.

---

## 0. The answer in one page

`[INFERRED throughout; each piece is argued below]`

1. **What is shared is a set of formats. No set of parties is shared.** Every guarantee is a statement by some *authority*, and an authority is whatever keeps one rule: for each tag it admits at most one outcome, once, signs that with a one-time key, and (if asked) releases a key on it. A friend's phone, a notary service, a group of seven running Simplex, a sampled assembly, a hundred-validator chain and a land registry all present that same interface (a sampled assembly only the part that needs no deadline, §1.2). They differ in what is inside and in who believes them.

2. **One policy language, used four ways.** L13's monotone access structures over (authority, event) atoms already express whom a ciphertext opens for. The same formulas can say who witnesses that a cell took one step and not two, what a receiver is willing to accept, and where a dispute goes. A participant moves along ember's continuum by editing formulas, and nothing else in the construction changes.

3. **Three parties hold three different choices about any object.** The *issuer* fixes the object's rules, including which kinds of witness are admissible and where disputes end. The *holder* picks the witnesses, inside those rules. Each *receiver* decides privately what it accepts. No one's choice binds the others; a weak choice harms those who accepted it.

4. **A sovereign cell, post-quantum, is a hash chain of steps whose uniqueness is attested by the holder's chosen witnesses and whose validity is shown to whoever relies on it.** Witnesses keep 72–96 bytes per step and never see state. Validity evidence is a ladder the parties choose from: re-execution by the receiver, re-execution by the witnesses, a bisection dispute, or a hash-based recursive proof (about 158 kB, about a second per step on a desktop, in the one measured post-quantum instance I found).

5. **The limit that shapes everything is one theorem.** Letting each party choose its own witnesses adds real tolerance for uniqueness and none for a joint decision (§2, the 2026 asymmetric-trust result). So a transaction between parties who chose differently keeps each side's uniqueness with its own witnesses, and puts the single commit-or-abort decision on one resolution lane at one authority that all the parties accept for that transaction. That authority sees digests only.

6. **Containment.** For value, a weak witness set can be fenced by a conservation rule at an authority the *asset* names (the asset's home), or avoided altogether with issuer-witnessed assets. For secrets there is no fence after disclosure; the defence is that the *sender* writes the sealing policy (their group AND mine). For unique things (a deed, a name) nothing contains a weak history; the issuer must require strong witnesses from the start.

7. **AIs are participants under the same formats, with two additions.** Delegation is a budgeted sub-cell plus a lease that must be renewed, so the most an agent can lose is its budget and revocation needs no race. And policies must count *failure domains*, not keys, because one operator can run any number of agents.

8. **Legacy institutions attach as authorities like any other,** named in a policy by those who want them: as an evidence source, as the issuer of objects whose rules require its signature, or as the last lane of a dispute path. Nothing gives them a global role. Their evidence is classical today, which is acceptable only while it cannot be forged during the window in which it matters (L13's rule).

9. **Architectures.** This is B with no privileged base, which is also the leaf level of C-fed. A becomes one possible authority: the widest audience, useful as a common arbiter, time anchor and asset home. Construction A is the natural release primitive because the sender names the authorities and they never coordinate; its ciphertext is linear in the number of authorities *named*, and a large quorum holding a joint key counts as one.

10. **First build:** the authority interface with admit-once seals over digests and one-time-signed attestations, as an extension of pqtr-sched's `Resolver`; then a cell library with receiver re-execution; then a two-party conditional sale through one lane with sealed delivery, where one party is a person with four chosen witnesses and the other is an agent on a budget using a notary. The sealed-bid venue is the same protocol with k locks.

What this gives up, stated early: no global statement that an asset was not inflated unless the asset names a home; no freshness without asking the object's own witnesses; no atomic step across parties who share no acceptable authority; small anonymity sets by default; and a holder who loses its data loses the object.

---

## 1. The continuum as one object

### 1.1 Authority

L13 defines an authority as "an independently keyed party (an operator, a guardian, an oracle) or a quorum holding a joint key" with a public commitment, per-tag keys that exist before the event, and a release it performs once when its own evidence rule accepts the event; an honest authority "never releases two conflicting tags", and two verifying releases for conflicting tags are evidence `[READ L13 §1.1, in full]`. pqtr-sched implements this with tags (evidence kind, chain, epoch, lane, outcome), a `Resolver` that "admits at most one outcome, only from a verifier of the lane's kind, and admits failure at the deadline", and a puncturable master whose `resolve` "releases the admitted outcome and erases its whole lane" `[READ A2 summary and §1–3; code not opened]`.

I propose to use that object for more than release. `[INFERRED]`

**An authority is anything that publishes a descriptor and keeps the admit-once rule.** The descriptor is a hash-named record:

| Field | Content |
|---|---|
| kind | individual, group, sampled, quorum, institution |
| keys | root of a per-epoch tree of one-time signature keys; root of a calendar of encapsulation keys, if it releases |
| decision rule | for a group: roster commitment and threshold; for an individual: none |
| succession rule | how the descriptor changes: its own amendment rule, a parent that admits changes, or a sortition rule with its beacon |
| evidence rules | which evidence kinds it accepts for which lanes (L13 §2.6's clauses) |
| declared domains | operator, jurisdiction, software or model family (claims, attested by whoever is willing; §6.1) |

Its identifier is the hash of the first descriptor in its succession chain. An authority makes three kinds of statement, all checkable offline by anyone holding the descriptor:

- an **attestation**: a one-time signature over (authority id, descriptor version, tag, digest), at most one digest per tag;
- a **release**: the key of an enumerated tag (64 B under construction A);
- a **cut**: a periodic signed root over everything it has attested and resolved, which supports non-membership proofs "as of this cut".

A one-time hash signature is the right carrier for the first: signing twice with one leaf is self-incriminating and also damages the signer's own key `[READ via limits §9, citing prior-art F §1.3 and §6]`. Peter Todd's single-use seal, the idea underneath client-side validation, is "a formal promise to commit once (and only once) to a yet-unknown message in the future, such that the fact of commitment is demonstrably known to all members of a certain audience" `[SNIPPET docs.rgb.info, single-use seals page]`. An authority's tag is a single-use seal, and the "audience" in that definition is the variable ember is asking about.

### 1.2 The points on the continuum

| Point | What the authority is | How it decides internally | Why anyone believes it | Cost of one attestation to an outside verifier `[RAN §1]` |
|---|---|---|---|---|
| Myself | my own key | nothing | I do | 0 |
| Personal web of trust | t of m keys I picked: friends, my devices, my agents | each signs alone | I chose them; others must know them or not accept | 4.3 kB at 3 of 4 |
| Chosen notaries | named services | each alone, or a small cluster | reputation, contract, a record | 1.4 kB each |
| Small group | k members with a roster | one Simplex instance per decision (minidregg's joint-decision files) | the members are the parties, or chosen by them | 7.2 kB at k = 7 |
| Sampled assembly | seats drawn from a pool by a beacon | speak-once votes counted seat by seat (committees.md D1), or Simplex | the pool's membership rule plus an unpredictable draw | 227 kB per batch at 171 seats and quorum 0.8, shared; 114 B of it plus a 352 B path per item `[READ committees.md D1, that lane's model]` |
| Large quorum | n validators (architecture A's set) | Simplex, cuts | a named list, vouching, or whatever R4 settles on | 96 kB per cut, shared, plus a 640 B path per item |
| Legacy institution | a court's or registry's signing key, or a notary that watches its public record | its own procedure | law | about 5 kB with ML-DSA-65; classical today |

All rows are the same interface, with one split that committees.md §2.5 forces: **a sampled assembly attests presences and cannot certify an absence.** A later sample cannot establish that an earlier one decided nothing, so deadlines, failures and exits need a standing body. The interface therefore has two parts. A *seal* admits one digest per tag; every row can offer it. A *lane* also admits failure at a deadline; only standing authorities can (an individual, a group, a quorum, an institution, or a pool's standing arbiter). Wherever this file says arbiter, fallback or lease, read a standing authority.

The differences that matter to a relying party are three numbers that a threshold over independent authorities fixes `[RAN §7]`:

| t of m | uniqueness survives this many colluding witnesses (2t − m − 1) | progress survives this many silent (m − t) | secrecy of something sealed to them survives (t − 1) |
|---|---|---|---|
| 1 of 1 | 0 | 0 | 0 |
| 2 of 3 | 0 | 1 | 1 |
| 3 of 4 | 1 | 1 | 2 |
| 3 of 5 | 0 | 2 | 2 |
| 4 of 5 | 2 | 1 | 3 |
| 5 of 7 | 2 | 2 | 4 |
| 67 of 100 | 33 | 33 | 66 |

The first column is the one people get wrong. Two conflicting quorums of a t-of-m policy share 2t − m members, so "3 of 5 friends" gives no protection against a double step if even one friend signs both; "3 of 4" or "4 of 5" does. A witness the holder controls counts as colluding from a receiver's point of view, since the holder is the party who would take the double step; one's own second device is a fine guardian and a worthless witness. Sealing and witnessing want different thresholds from the same people, and the policy language lets them differ.

### 1.3 Three policies

`[INFERRED]`

- **Rule policy**, set by the issuer when an object is created and part of its identity. It names the program (by hash), the admissible witness kinds, the conservation authority if the object is value (§5.2), the availability requirement, the exit clause (§4.8), and the dispute path (§4.7).
- **Witness policy**, set by the holder and changed by the holder, within the rule policy. A monotone formula over authorities; a quorum of it attests each step.
- **Acceptance policy**, held by each relying party and never published. A predicate over an object's rule policy, its whole history of witness policies, and the validity evidence offered.

Corda is the deployed precedent for the middle one: every state names its notary, "a notary cluster will only sign a transaction if it is the appointed notary", "a network can have several notary clusters, all running different consensus algorithms", a transaction "is not allowed to consume states controlled by multiple notaries and thus there is never any need for two-phase commit between notaries", and a special notary-change transaction re-points a state first `[SNIPPET docs.r3.com notaries pages and the Corda technical white paper]`. Corda's notaries are admitted by a network operator `[MEMORY]`; here the list is each receiver's own.

---

## 2. The minimal shared substrate

The question is what must be common for parties with different trust choices to deal with each other. I take the functions in the limits ledger one at a time. The ledger's own summary table (§2) already says: "Nothing in this table says 'all validators, total order'."

| Function | What the ledger says is needed | What therefore has to be common | What does not |
|---|---|---|---|
| **Commitments** | a party that holds only a commitment needs the holder to supply the rest (§5, last row) | one hash function family with domain separation; hash-named, self-describing records | where the committed data lives |
| **Uniqueness** (no double step, nullifiers) | one message per (object, sequence): consistent broadcast; "a quorum system every relying party accepts; it may differ per object" (§2 table) | the seal format; the attestation format; the equivocation-evidence format (two attestations by one leaf for one tag) | the witnesses. By the asymmetric-trust result, per-party choices add real tolerance exactly for this task `[READ arXiv 2607.04887 abstract and §1, 150 of 855 lines]` |
| **A joint decision** (k writers; an atomic step across objects) | consensus among "a group the k writers and later readers accept"; for a cross-object step, "the objects' groups, plus one log they all accept" (§2 table) | the resolution-lane format (L13 §2.6): identifier, finite outcomes including failure, deadline, evidence clauses | the group. But for each decision there must be *one*: "every failure scenario that permits solving a task requiring depth at least two can also be tolerated by a suitably constructed Byzantine symmetric quorum system", and such tasks include "reliable broadcast or consensus" `[READ same, abstract]` |
| **Absence** (timeout, expiry, not revoked, never arrived) | "needs consensus or a synchrony assumption" (§2); "a proof of absence can be gathered without consensus; making it win against a racing certificate cannot" | the cut format with non-membership proofs; the failure outcome of a lane | whose clock. Each authority's deadline is in its own time; comparing two authorities' times is explicit evidence, never ambient |
| **Cuts** ("the state as of now") | lattice agreement among "everyone who wants one notion of now" (§2) | the cut format | a common now. Two parties share a present only through an authority both read |
| **Release** | encryption to a monotone access structure over (authority, event) atoms (§8, last paragraph) | the envelope format, `Key`/`Rel`/`Ver` | the authorities; they "never coordinate" under construction A `[READ L13 §0]` |
| **Evidence** | deterrence "needs transferable evidence, a judge, and something to take" (§0 row E; §9) | attestations verifiable from a descriptor alone; evidence never verified against a key carried in the exhibit (PA §4 lists two forgeries of that shape) | the judge and the remedy |
| **Validity** | "the computation must be done at least once. Every further copy is a trust choice" (§5) | the step-record format and the program's hash; the format of each kind of validity evidence (§4.4) | who re-executes |
| **Naming** | Douceur: without a scarce resource one party presents many identities (§3) | self-certifying identifiers (a hash of a descriptor or a genesis record) | names. A human-readable name is a private petname for a key, or a nickname the key's owner proposes, or a name passed along a relationship `[SNIPPET skyhunter.com petnames; files.spritely.institute petnames paper]`. A registry of names is one more authority someone may consult |
| **Membership** | "the group" (§2 table) | the succession rule inside a descriptor, with a version in every signed statement (install discipline D0, §3) | any global list |

So the common substrate is ten formats and their verification rules `[INFERRED]`:

1. hashing and record encoding, with scheme identifiers so that a broken hash or signature can be replaced per object;
2. the authority descriptor and its succession chain;
3. attestation, release and cut;
4. the seal (object, sequence) and equivocation evidence;
5. the policy language (monotone formulas over atoms and over authorities, with thresholds and domain-distinctness constraints);
6. the resolution lane;
7. the step record and the kinds of validity evidence;
8. the sealed envelope (pqtr-sched's, with recipient release and branches);
9. the capability and lease formats (§6.1);
10. the custody receipt (§4.6).

Three things are deliberately absent: a validator set, a token, and a global clock or height.

**Why Sybil resistance stops being a substrate question.** An identity matters only where something counts or samples identities. In a design where each party names its own authorities, "creating nodes nobody lists gains nothing" `[READ via LS-01 §2, on Stellar]`. The Sybil question returns exactly where an authority is *sampled from a population* (the assembly row) or where *thresholds over keys* stand in for independence (§6.1). It is then that authority's problem and its relying parties', with the options in variables R4 and the landscape's file 01, and not a property the substrate must supply.

**What the substrate cannot give, however it is designed.** A negative about an object ("no other successor exists") is knowable only from that object's witnesses. A statement about all objects of a kind ("total supply is N") is knowable only if they share an authority. These are the two rows of §2 and §10 that survive every scoping move.

---

## 3. What breadstuffs has, as code and as plan

| Piece | Status | What it does | Source |
|---|---|---|---|
| `CellMode::Sovereign` | **code** | "Federation stores only a 32-byte state commitment. The agent must provide cell state in each turn." It is the default mode. The ledger keeps a commitment map, registrations with a time-to-live (default 1,000 blocks) and a per-cell witness sequence | `[READ cell/src/cell.rs:11–25, 436–485, 940–960; cell/src/ledger.rs grep of the sovereign API]` |
| Witness path | **code**, tested | The holder submits the full pre-state. The executor checks it against the stored commitment, checks an Ed25519 signature by the cell's key, a gapless sequence number, and that the signed effects hash equals the effects presented; then re-executes and compares the post-state commitment | `[READ turn/src/turn.rs:82–139; tests/src/sovereign_proof.rs third test]` |
| Proof-carrying path | **code**, tested at one height | The holder's clerk produces a STARK of the transition; the executor verifies it and updates the commitment without re-executing ("zero computrons"). In the test the cell is registered both as a sovereign commitment and as a hosted cell, because "the executor still needs balance/nonce for basic validation" | `[READ tests/src/sovereign_proof.rs in full]` |
| Peer exchange | **code** | Two cells that know each other exchange signed transitions "without contacting the federation"; each keeps the other's last commitment, sequence and timestamp. A transition proof is refused unconditionally (the old proof path is retired). In the part I read, nothing detects a peer that shows different transitions to different peers | `[READ cell-crypto/src/peer_exchange.rs:1–330]` |
| Custody receipt and fraud proof | **code**, with a Lean model | A relay signs a promise to deliver or refund a box by a deadline. A fraud proof pairs that signed promise with a fact read from the inbox cell's own state; "the verdict is a pure function of the inbox cell's own authenticated state … never the disputant's claim". The inbox state is taken as an input; its provenance from finalized history is described, not derived, in that crate | `[READ captp/src/custody.rs:1–140 and declaration list; captp/src/fraud_proof.rs:1–120 and declaration list]` |
| Two-AI handoff demo | **code**, real harness; some artifacts fabricated | Handoff certificate, a turn authorized by it, a sovereign witness with tamper rejection, slot caveats (write-once, monotonic), and a bilateral binding check for which the helper "fabricates the WRs from the canonical … schedule". It "deliberately does NOT prove" consensus, cross-federation, scale or privacy | `[READ demo/two-ai-handoff/README.md in full]` |
| Silver-vision end to end | **plan** | "No harness binary or script." A specification of 51 must-pass and 35 must-not-pass assertions | `[READ demo/silver-vision-e2e/README.md in full]` |
| Private migration, private governance, selective disclosure, padding | **plan** | Agent-written analysis. Its claim that a cell can move between federations unlinkably rests on a migration protocol it then lists as missing | `[READ plans/privacy-governance-fluidity.md in full]` |
| Dispute as a circuit | **plan** ("Design Prototype") | A five-state dispute machine as constraints, with signatures and the block height supplied by the executor as trusted inputs | `[READ plans/disputable-as-circuit.md in full]` |
| State shrinking | **plan** | "Sovereign cells don't cost the federation anything"; the nullifier set "genuinely grows forever" | `[READ plans/honey-i-need-to-shrink-the-kids.md in full]` |
| Operation census | **analysis**, checked by a prior lane | 34 of 38 effects need no consensus when the cell has one writer; "every capability grant carrying a state-writing facet converts its target from a single-owner account into a k-shared one"; "k is computable" from the capability graph; consensus-free designs risk "account lockout" on equivocation | `[READ docs/reference/FLUID-MEMBERSHIP-2026-08-08.md §0, §1.5, §3; PA §3.5 records that lane D2 checked its main claims]` |

The only text in that tree I can attribute to ember is the README above "(end-of-human-text)": "Dragon's Egg is my experiment in the metatheory of constructive knowledge" `[READ README.md:8–12]`. Everything in the table is agent-written.

**What the survey found wrong, that bears here** `[READ PA §3, in full]`: the owned-cell fast path "could not certify anything" and was deleted; balances in account cells and a global fee well made every transaction conflict; several services wrote state outside the order; a 27-hour state-root split went unnoticed; evidence was verified against a key carried in the evidence. And a point specific to this file: **in breadstuffs a sovereign cell is sovereign over its data and not over its trust.** One federation's ledger holds every commitment and one executor checks every turn. Nothing in the code lets a cell choose who witnesses it.

**What is not post-quantum.** Ed25519 on witnesses, peer transitions, receipts and handoff certificates; X25519 in store-and-forward; Pedersen commitments and Bulletproofs in value conservation; stealth addresses; the Pickles and Groth16/BN254 wraps; BLS. The transition proof is a FRI-based STARK, which is hash-based in principle, but the tree's own notes say the shielded pool claimed "a post-quantum posture the deployed path does not have", record a claim that the deployed query sampling is biased, and carry STARK soundness as an assumed proposition `[READ via prior-art B, lines 433–528, grep hits only]`. The outbound path "gives up post-quantum soundness at the last step" `[READ PA §3.10]`.

**What to take.** The shape "holder keeps state, substrate keeps a commitment and a sequence number"; the four witness checks; the custody-receipt pattern (a signed promise, a deadline, a fact the judge reads for itself); slot caveats as cell programs; the census's rule that a writing capability raises a cell's consensus number. From ember's dsig line, the positive-heartbeat lease: "no delegated capability can outlive `leaseExpiryEra` or amplify its parent capability's expiry", with emergency revocations that are evicted after one era `[READ dregg-winter-workshop dsig-v2/lean/Dsig/Spine/StatelessGapAndClockWheel.lean module docstring, 45 of about 2,000 lines; ember named this file as "the right direction" for offline deadlines, per the project memory note]`.

---

## 4. Sovereign cells, post-quantum

All `[INFERRED]` unless tagged. This is a sketch at the level of records and rules, not of messages.

### 4.1 The cell

- **Genesis record** G: program hash, rule policy, initial witness policy, initial state commitment, the holder's first authorization commitment. The cell's identifier is H(G).
- **Step record** Sᵢ: cell id, i, previous and new state commitments, a digest of the effects, the authorization commitment for the next step, the witness policy that will govern step i+1, and optionally a lane binding (§4.5) and custody receipts (§4.8).
- **Seal** for step i: the tag (cell id, i) at each witness.
- **Receipt** ρᵢ: attestations for that tag over H(Sᵢ) from a set of witnesses satisfying the policy named by step i−1.
- **Head**: (Sᵢ, ρᵢ). The holder keeps the state, the step records it needs, and the receipts. Each witness keeps one small item per step.

Rules: a witness attests at most one digest per tag (the authority rule). A step is *taken* when it has a receipt. A relying party accepts a head by walking back to a point it already trusts and checking, for each step, the receipt against the policy then in force, each policy against its own acceptance policy, and whatever validity evidence it requires.

### 4.2 What the witness sees and stores

Two settings, a variable.

- **Authorized admit-once.** The step carries one one-time signature by the holder (976 B with its key `[RAN §1]`); the witness checks it and stores a 72 B item. Griefing is impossible; the witness learns the cell id and can count its steps.
- **Unlinkable log.** Compact Shielded CSV shows the other end: the chain records, per coin spent, a nullifier `n = H(sk, cid)` and a "degriefer" `dg = H(n, sk, t)`, 96 B for one input, and "no proof and no signature is validated" by consensus; several blobs may name one nullifier, the log records the conflicts, and the owner proves off chain which one is authorized `[READ arXiv 2609.32015 §1–2.3 and §3, about 500 of 3,821 lines; the Lean appendix not read]`. Its account variant is exactly a sovereign cell: "the nullifier would be derived from the account's previous state commitment … Every single-account transaction would then occupy exactly three hashes on chain". The witness then cannot link two steps of one cell. The price is that the authorized claim is identified by a zero-knowledge proof, which needs the recursive prover of §4.4.

A middle setting needs no proof system `[INFERRED; the commit-then-reveal idea is the Guy Fawkes protocol, MEMORY]`: step i−1 commits to pk = H(sk); the claim for step i carries H(tag, sk, digest); the witness logs claims in order; the holder reveals sk to its counterparty after the receipt; the first claim whose tag verifies under sk is the step. This costs 64–96 B at the witness, with the witness trusted for the order of claims, which it is already trusted for.

### 4.3 Uniqueness when the cell chooses its own witnesses

**It works, for the reason the theorem gives.** One successor per (object, sequence) is consistent broadcast, a depth-one task, and those are the tasks for which per-party trust choices buy extra tolerance `[READ 2607.04887 §1]`. The form used here is simpler than general asymmetric quorums: the *object* has one quorum system at a time (its witness policy) and each *subject* decides whether that system is inside its own assumptions. Cachin and Tackmann's consistency condition, that any two quorums intersect in a process at least one of the two parties assumes non-faulty `[READ arXiv 1906.09314 Definition 4 and the wise/naive/guild definitions, about 80 lines]`, becomes: any two quorums of the object's policy intersect in a witness the relying party trusts. Table §1.2 is that condition for thresholds.

**Four things go wrong, each with a known remedy.**

1. **Wedging.** If the holder sends different digests to different independent witnesses, neither may reach a quorum and the seal is stuck. Sui's fast path had this ("equivocations lock the assets forever", repaired by a 24-hour epoch) `[READ via breadstuffs FLUID-MEMBERSHIP §3.4]`. For a single-writer cell this is self-harm. For a cell with several writers it is an attack, and the census says a cell has several writers as soon as it has granted one writing capability. Rule: **a cell with more than one writer names one authority as its sequencer**, and the other witnesses attest only what the sequencer admitted. A sequencer that is a group runs consensus inside itself. This is the theorem again: several writers make a joint decision, and a joint decision needs one quorum system. A single-writer cell may add an un-wedge clause: after a deadline a named authority voids the stuck sequence number.
2. **Handover.** The holder changes witnesses by a step, attested under the old policy, that names the new one. A receiver must then accept *every* policy in the history, since "a reconfiguration is only as safe as the weakest configuration in the chain" (§3). Corda's notary change has the same shape.
3. **Old witnesses rewriting the past.** After a handover, the old witnesses' keys can attest a different step at an old sequence number. One-time keys make that self-incriminating if the old leaf was used, but do not say which branch came first. Remedies, in the holder's and receiver's hands: witnesses erase used leaves (unauditable); each witness's cut is anchored in the cuts of other authorities, and a receiver prefers the branch anchored earlier in an authority *it* accepts for time; counterparties keep what they saw (TrustChain's entangled logs `[READ via LS-10 §2.7]`). The landscape survey found that "no surveyed system solves" history rewriting without stake `[READ LS index §0 item 8; LS-05 §1.8]`; anchoring in authorities of the reader's choosing is the participant-trust form of its "external timestamp" row and is no stronger than those authorities.
4. **Detection is not prevention.** Without a quorum, per-author logs "detect equivocation; with one they prevent it. Detection is enough where a cheat can be punished after the fact … and not where the cheat can leave with the value" `[READ LS-10 §2.7, in full]`. Breadstuffs' peer exchange is the detect-only end. It is a legitimate point on the continuum (bilateral credit between people who know each other) and the acceptance policy should say so in those words.

**Freshness.** "Is this still the head?" is a negative and only the witnesses can answer it, as of a cut. A transfer does not need it: the receiver waits for the receipt on the step that names it. What needs it is a read with no write, such as checking a credential; §6.1 handles that with leases, so the question becomes "is there a current lease", a positive.

### 4.4 What replaces the STARK and Groth16 proofs

The proof did one job in breadstuffs: convince someone who does not hold the state that a step was valid. That job has five answers, and a receiver's acceptance policy names the ones it takes.

| | Validity evidence | Who learns the state | Post-quantum basis | Cost | Needs |
|---|---|---|---|---|---|
| V1 | The receiver re-executes the steps it depends on | the receiver | hashes | 1.6–7.4 kB of record and receipts per step of history carried `[RAN §2]`; history grows and is disclosed, as in RGB's "transfer consignment" `[SNIPPET docs.rgb.info glossary]` | the history |
| V2 | The witnesses re-execute; their attestation means "unique and valid" | the witnesses | hashes | k executions | trust in the witnesses for validity too. This is Canton's stakeholder validation and architecture B's instance |
| V3 | A chosen or sampled set of watchers holds the step data and can file a fraud proof | the watchers | hashes | 26 watchers for one-honest at a third corrupt (§4) | a window, a judge, something to take |
| V4 | A bisection game: the step commits to the root of its execution trace; a challenger narrows a disagreement to one instruction, which the judge runs | the challenger | hashes | logarithmic rounds | a window, a judge, the data available to challengers `[MEMORY: refereed delegation; the paper is in paperbin and was not opened]` |
| V5 | A hash-based recursive proof carried with the head | nobody | FRI-style proximity tests and an arithmetization-friendly hash | 157.9 kB constant, 3.8 ms to verify, 1.03 s per recursion step on a desktop CPU for a delegation-credential circuit; the authors call their 128-bit setting "nominal parameter targets, not security levels established by this analysis" `[READ arXiv 2611.27250 abstract, §5 opening, §6.3 heading; 2,442 lines, about 120 read]`. Compact Shielded CSV gives no sizes or times. ANNULAR reports 1.4 s on sixteen cores for a sender proof `[READ via LS-07 §8.3, one table row]` | a prover the holder trusts with its state, or the holder's own hardware |

Observations `[INFERRED]`:

- V1 costs less than V5 until the carried history passes roughly 22 to 97 steps, depending on the witness policy `[RAN §2]`. So proofs belong **at the border**: produced when an object leaves the circle that was re-executing it, not at every step. This is variables X4(e) made concrete.
- V5 is the only row that hides history from the receiver, and the only one resting on assumptions younger than the hash functions used elsewhere. After December 2026's warnings about classical primitives `[READ LS index §0 item 4]`, I would not make it the only path to validity for anything.
- A proof shows validity. It cannot show uniqueness, which is the absence of another branch. Receipts stay necessary in every row.
- Breadstuffs' dispute-circuit plan needed the executor to vouch for signatures and the block height. Here those are attestations and cuts, checked directly; no circuit is involved unless V5 is chosen.

### 4.5 Bilateral and multilateral exchange between cells with different trust choices

Alice's cell X is witnessed by her policy W_A; Bo's cell Y by W_B. They want X and Y to change hands together or not at all.

By §2 of the ledger this is an atomic commit: all-yes, with an arbiter for timeouts, on "one log they all accept". The construction:

1. **Found a lane.** Alice and Bo agree on an arbiter authority R and a founding record: lane id, outcomes {commit, fail}, a deadline in R's time, and the clause "commit is admitted on presentation of lock receipts for X under policy digest w_A and for Y under w_B". This is a resolution in L13 §2.6's sense and `Resolver::found` in pqtr-sched.
2. **Lock.** Each takes one step on its own cell whose record binds the cell to the lane and fixes both possible successors: on commit, the owner (and, if wanted, the witness policy) becomes the counterparty's; on fail, nothing changes. Each side's own witnesses attest its lock, once, like any step.
3. **Resolve.** Either party hands both lock receipts to R. R checks them against the founding record and admits commit, or admits fail at the deadline. R stores about 97 B and never sees content `[RAN §4]`.
4. **Continue.** The next step on each cell presents R's attestation as evidence of which successor applies.

Sizes: 15–33 kB in total for the examples computed, dominated by receipts `[RAN §4]`. With k parties there are k locks and the same lane; that is the sealed-bid venue of L18, with the venue's freeze-and-clear decision as the lane.

**Who trusts whom.** Each party trusts its own witnesses for its own cell, as before. Both trust R for one bit, and R's misbehaviour (admitting both outcomes) is two conflicting attestations, which is self-proving evidence. Alice additionally relies on W_B to the value of Y, because she is accepting an object whose past uniqueness W_B vouched for; that is her acceptance policy at work, and section 5 below is about limiting it.

**Choices for R**: an authority both already accept; the asset's home (§5.2); an ad hoc group made of both sides' witnesses running one Simplex instance (the asymmetric-trust paper's "compiler" suggests such a union is the general answer; I did not read the construction); the widest quorum available; or, where both sides can assume synchrony, no arbiter at all, with one side's authority acting as the oracle and staggered deadlines, which is the hash-timelock pattern and inherits its race at the deadline `[SNIPPET via limits §2, Herlihy et al.]`. minidregg's joint-decision code, in which "the last required domain keeps its abort until the others are ready" `[READ via architectures §2.1]`, is the form to use when the parties' own groups are the arbiter.

### 4.6 Delivery

Client-side validation has an unsolved problem its authors state plainly: "a receiver could claim not to have received the proof … we regard this proof-of-delivery problem as potentially serious, and (like everyone before us) we have no good solution to it" `[READ 2609.32015 §3]`. The landscape survey independently says, of post-quantum private designs, "the unsolved piece is note delivery, not validity" `[READ LS-07 §11 V3 in full; the quoted sentence is one grep hit in §8.3]`.

Two modes, both built from pieces pqtr already has `[INFERRED]`:

- **Disclose, then lock.** Bo shows Alice Y's state and evidence before either locks. After commit Alice needs nothing more from Bo, because the successor state was fixed by the lock. Cost: Alice learns Y's state even if the lane fails.
- **Seal to the outcome.** Bo encrypts the bundle with `encrypt_to(Γ, ek_Alice)`, where Γ is R's commit atom, and deposits the ciphertext with custodians named in the founding record, who sign custody receipts. R's commit clause additionally requires those receipts for H(ciphertext). After commit Alice alone can open it, from public data and her key; if the lane fails, R erases the commit key and nobody ever can (branch sealing's forward secrecy, A2 §3). Bo's proof of delivery is R's resolution plus the custody receipts. L13 anticipated this: "availability becomes the delivery guarantee" `[READ L13 §2.3]`. Cost: 2.2–9 kB of envelope for one to seven named authorities `[RAN §3]`, and one gap, also L13's: "nobody but R can confirm that the sealed content is what was promised". The remedy is a dispute lane after commit: Alice reveals her per-claim decapsulation key, or Bo reveals his encapsulation coins, and the judge decrypts and checks. That makes a bad payload a provable fault with a remedy, and does not prevent it.

### 4.7 Disputes and fraud proofs

The captp pattern generalizes cleanly `[INFERRED]`: **a signed promise by the accused, plus a contradicting fact the judge reads for itself, gives a verdict that is a pure function of the two.** In this construction:

| Fault | The promise | The contradicting fact | Who can judge | Needs synchrony |
|---|---|---|---|---|
| A witness or arbiter attests two digests for one tag | first attestation | second attestation | anyone, offline | no |
| A holder signs two steps at one sequence number | first signature | second signature | anyone, offline | no |
| A custodian or relay drops what it accepted | custody receipt with a deadline | the failure outcome of a lane at the authority named in the receipt, or a non-membership proof in that authority's cut | the named authority supplies the absence; anyone checks | yes, for the deadline |
| An invalid step | the step record and receipt | one mis-executed instruction (V4) or a full re-execution (V1–V3) | the dispute authority | yes, a window |
| A sealed payload is not what was promised | the founding record's description | the opened payload | the dispute authority | yes |
| A release before the event, by a quorum in private | — | nothing; "early decryption by a coalition at or above the threshold leaves no evidence" (§9) | nobody | — |

The third row is where the ledger's absence rule bites: breadstuffs' fraud proof takes the inbox state as an input, and here that input has to be an attested absence at an authority both sides named in advance.

**The dispute path is a policy.** The rule policy lists lanes in order, each with an authority and a deadline: for example the arbiter R within an hour; then three named arbitration agents from different operators, two of three, within a day; then a human arbitrator or a court, within ninety days. A later lane's outcome overrides an earlier one only for what is still held back (a bond, an escrow), since a release or a transfer already made "cannot be undone" (§8).

**Remedies without stake**, each chosen by the parties: a bond cell in any asset whose program pays out on a verdict lane; the convict's removal from others' acceptance policies, which costs nothing to apply and is how Stellar and Holochain work in practice; and the legal system, for parties identifiable to it.

### 4.8 Availability of the holder's own data, recovery, and exit

"Data loss is fund loss" in every design of this family `[READ LS-07 §6.5]`. Choices, per cell:

- **Backup.** Encrypt each step's state delta and deposit it with custodians who sign receipts: five chosen ones, or 26 sampled for one-honest at a third corrupt. For 100 kB of state that is 0.5 or 2.6 MB of replicas and 7–37 kB of receipts `[RAN §6]`. The rule policy can require the receipts in every step, which is how a shared cell protects its other writers and a person's heirs.
- **Key recovery.** Seal a recovery secret to a policy over guardian authorities' events: "3 of 5 guardians release on their 'holder lost the key' lane", optionally OR a court-order atom, optionally AND a clock atom to force a delay. Guardians are authorities with committed calendars who release on their own evidence rule; L13 gives "Personal guardians AND a validator quorum" as its example of sender-chosen authorities `[READ L13 §2.1 item 2]`. 5.7 kB at five guardians `[RAN §3]`.
- **Exit.** The holder changes witnesses by a handover step, which the *old* witnesses must attest. Witnesses who have died or been captured can therefore freeze a cell. The rule policy needs an exit clause fixed at genesis: a fallback authority F may attest the next step if the holder posts a challenge at F and the witnesses do not answer with their latest attestation by F's deadline. This is an absence decision, so it needs F and a clock. It also widens the trust statement to "the witnesses, or F after a challenge", which a receiver can see in the rule policy. architectures.md's claim 4, "leaving is the remedy for capture", holds exactly when this clause exists and the holder has its own receipts and a backup.

---

## 5. Composition between parties who chose differently

### 5.1 Whose rules apply

| Question | Answer | Why |
|---|---|---|
| Who attests that Alice's cell stepped once? | Alice's witnesses | uniqueness is per object (§2) |
| Who decides commit or abort? | one arbiter named in the lane's founding record | a joint decision needs one quorum system (§2) |
| Who decides whether Y is good enough for Alice? | Alice | acceptance is private |
| Who witnesses Y after Alice holds it? | whoever Alice names in the commit successor, within Y's rule policy | the holder chooses |
| Which secrecy threshold protects Alice's sealed content? | the one Alice wrote | the sender chooses the sealing policy; AND takes "the stronger secrecy and the weaker liveness" `[READ L13 §2.1]` |
| Where does a dispute go? | the path in the rule policy of the object in dispute, or in the lane's founding record | fixed in advance, by the issuer or by both parties |

### 5.2 How a weaker choice is contained

A receiver who takes Y under W_B is exposed to W_B's *past*: if W_B once attested two successors, another branch of Y exists. Four containments, in decreasing strength `[INFERRED]`.

1. **Issuer-witnessed assets need none.** If the issuer is the sequencer of everything it issues (a personal or community IOU), a double attestation only debases the issuer's own paper, and nobody holds it who did not choose to. Shapiro's first tier is this: "Grassroots Dissemination with leader-based equivocation exclusion is sufficient for implementing grassroots currencies, as their longevity need not exceed that of the issuer" `[READ via FLUID-MEMBERSHIP §0, quoting Grassroots Currencies §5]`. Trust-line credit has the matching loss bound: a node "can lose at most the credit it chose to extend to its direct neighbours, however many identities the adversary makes" `[READ via LS-10 §2.7, which tags it RECALL]`. This is the least totalizing form of money in the design and needs no common authority at all.
2. **A conservation rule at the asset's home.** For an asset meant to circulate among strangers, the rule policy names a home authority that keeps one number per witness domain: how much of the asset lives under those witnesses. Moving value from one domain to another is a decrement there, written by the source domain's own lane, so it needs no extra agreement (architectures §2.4). A corrupt domain can inflate inside itself and can export at most what was deposited in it. Holding a note under a domain is then like holding a balance at a bank, and a receiver who dislikes the bank asks for the note to be moved first. This is the "public value boundary" that the survey found was what actually contained Zcash's counterfeiting bug `[READ LS index §0 item 9]`. The home sees flows between domains and nothing else. It is an authority the *asset* chose, so it is a centre for that asset only.
3. **Disclosure and discount.** The history of witness policies travels with the object. A receiver can refuse, limit, or discount, or require a short exposure: accept, then immediately re-home through (2).
4. **Nothing, for unique objects.** A deed or a name cannot be made whole by a conservation rule. Its issuer must require adequate witnesses in the rule policy from genesis. This is the honest reason registries exist.

For secrets, the ledger's Q6 stands: "what a group saw, it saw." Containment is entirely in the sender's sealing policy, and in not sending.

### 5.3 What each party learns, for the swap of §4.5

| Observer | Learns | Does not learn |
|---|---|---|
| Alice's witnesses | that a cell of hers stepped, a digest, the time; the cell id unless §4.2's unlinkable setting is used | the state, the counterparty, the lane's meaning |
| Bo's witnesses | the same for Bo | the same |
| The arbiter R | the lane, two lock digests, both witness-policy digests (so which authorities are involved), the outcome, timing | the objects, the amounts, the content |
| Alice | Y's rule policy and witness history; Y's state in disclose-then-lock mode, or only on commit in sealed mode | Bo's acceptance policy; Bo's other cells |
| An outsider reading cuts | that some seals closed and a lane resolved | which, unless it already knows the identifiers |
| The asset's home, if any | value moving between two domains | who inside them |

The metadata that remains is the item streams and their timing, which is architectures.md's own caution about its claim 6. Scoping also shrinks the crowd: a witness with ten clients hides each among ten. A widely used witness or admission-key mint gives a larger anonymity set and is a step back toward a common base; that tension (questions Q14) does not go away here.

---

## 6. AIs and legacy institutions

### 6.1 AIs

**Same formats.** An agent holds a key tree, holds cells, and can be an authority. Nothing in sections 1–5 of this file asks whether a participant is a person.

**Keys, honestly.** A model served by an operator cannot keep a key from that operator or from whoever runs its harness. An agent's key is therefore as independent as its hosting: weights and hardware the agent's principal controls give it the standing of a person with a laptop; a hosted agent's key is in practice a grant from its host. The construction should not pretend otherwise, and the declared-domain labels below are how a policy can tell the difference. `[INFERRED]`

**Delegation is a budgeted sub-cell plus a lease.** `[INFERRED, from three sources]`
- The census: a writing capability on the principal's cell turns it into a shared account with consensus number k, and a misbehaving capability holder can wedge it (§4.3). So the principal does not grant write access to its own cell. It moves a budget into a sub-cell whose program carries the caveats (counterparties, purpose, per-era spend, expiry) and whose witnesses it chooses. Splitting a floor into budgets is the ledger's escape from non-confluence ("escrow", §2). The agent can lose the budget and nothing more, and a counterparty can check the cap before dealing.
- The lease: a capability is valid for era e only if the principal (or an authority it names) has released the "still valid in e" outcome of a lease lane. Revocation is not releasing. On an exclusive and exhaustive lane, negation is the other outcome, so this stays monotone (L13 §2.1). This is ember's positive-heartbeat lease, and it turns the one capability operation priced above consensus number 1, revocation `[READ via FLUID-MEMBERSHIP §0, citing Frey–Gestin–Raynal]`, into waiting for an era to end. The cost is revocation latency of up to one era, chosen by the principal.
- Recovery of the unspent budget is a step on the sub-cell that competes with the agent's steps for the next sequence number; the sub-cell's sequencer settles it.

**Capability formats, by who must be able to check** `[RAN §5]`:

| Format | Size at depth 4 | Who can verify | Basis |
|---|---|---|---|
| Chained MACs with caveats (macaroons: "nested, chained MACs", bearer credentials whose caveats "attenuate and contextually confine" `[READ birgisson2014 abstract]`) | 160 B | only the holder of the target cell | hashes |
| Chain of one-time signatures, each delegation attenuating the last (UCAN's shape: "each direct delegation MUST either directly restate or attenuate" `[SNIPPET ucan.xyz]`) | 4.4 kB | anyone; usable as evidence | hash signatures |
| One recursive credential that hides the chain | 157.9 kB | anyone; lineage hidden even from the holder | V5's proof system `[READ 2611.27250 abstract]` |
| A hash chain of N preimages as an allowance of N calls `[MEMORY: PayWord]` | 32 B per call | the service it was committed to | hashes |

A macaroon's third-party caveat (valid only with a discharge from a named service) is an atom: the discharge is that authority's release. `[INFERRED]`

**Accountability.** An agent's act that binds anyone is a step signed by the agent's key under a delegation chain that ends at a principal, with a receipt. That bundle is transferable evidence of who authorized what, up to which cap. Whether the principal is *liable* beyond the budget is law or contract, not protocol; the protocol's contribution is that the cap and the chain are checkable beforehand and provable afterwards. Tomašev et al. put the requirement as delegation that "incorporates transfer of authority, responsibility, accountability, clear specifications regarding roles and boundaries" `[READ arXiv 2602.11865 abstract]`.

**Rate limits and Sybils.** An agent can mint identities without bound, so nothing may be counted per key. What limits an agent is what flows to it along relationships: a budget, a lease, an allowance, a line of credit. A reputation built from payment paths out of the rater's own trusted network was measured as about 23 times harder to manipulate than similarity-based rating on 66 million agent transactions `[READ arXiv 2611.05586 abstract]`; that is a web of trust for agents, computed locally, and it is an input to acceptance policies, not a substrate rule. Personhood schemes are the option that mixed populations break: the survey's row for them reads "counts follow subsidies; AI and rental" `[READ LS index §1 table]`.

**Agents as witnesses and arbiters: count domains, not keys.** Five witness agents run by one operator, or five instances of one model that share a flaw, fail together. Quorum systems were defined for this: fail-prone *sets* "often based on shared properties such as geographic location, operating system, or administrative domain" `[READ 2607.04887 §1]`. So a policy must be able to say "3 of 4, from distinct operators, at least two model families, at least one human". L13's general monotone formulas already express it; what is new is the descriptor's declared-domain field and the question of who attests those declarations (an open problem; section 9 below). `[INFERRED]`

**Time.** Agents act in milliseconds, people in days, courts in months. Every lane carries its own deadline in its own authority's time, so the construction has no single tempo. A challenge window must be as long as the slowest party entitled to challenge, unless that party delegates watching to an agent holding a capability that can file a dispute and cannot spend. `[INFERRED]`

**Volition, both ways.** Lewis-Pye and Shapiro model transactions as "executed atomically by machines and guarded by their people's volitions", for example a swap "guarded by both parties, while a payment is guarded by the payer" `[READ arXiv 2604.25596 abstract]`. In policy terms a guard is a required atom: a cell's program can require its principal's own attestation above a threshold, and, symmetrically, a person can require an agent's co-signature on their own cell as a guard against coercion or error. The same mechanism serves a person supervising an agent and an agent protecting a person.

### 6.2 Legacy institutions

**Three ways to attach, none global** `[INFERRED]`:

1. **As an evidence source for a lane.** L13 §2.6's table already lists the kinds and their hazards: signed packets from a named set (the first admission is final); another ledger's light-client state; and notarized TLS receipts, which ember has ruled are bilateral evidence only and not public evidence. Most institutions will not run a committed calendar. The realistic forms are an institution's own signature in whatever scheme it uses, or a notary authority that watches the institution's public record and attests what it saw, in which case the trust is the notary's plus the record's.
2. **As an issuer.** A land registry can issue deeds whose rule policy requires the registry's attestation on every transfer. The registry is then mandatory for those objects, because the objects say so, and for nothing else.
3. **As the end of a dispute path.** The last lane names a court or an arbitrator. The evidence bundle (descriptors, attestations, receipts, step records) verifies with hash functions alone, which a court's expert can do. Enforcement needs the parties to be identifiable to that forum, or a bond the forum's verdict can move.

**What keeps them optional.** No rule in the substrate mentions any particular authority. A nation's key has force in exactly the policies that name it. A nation can of course require by its own law that certain objects name its registry; that is expressible, and the people it binds are the people its law already binds.

**Their evidence is classical.** "The system is only as post-quantum as its evidence", and classical evidence is acceptable "exactly as long as it cannot be forged during the lane's open window", because admission is one-shot and the unrealized keys are erased `[READ L13 §2.6]`. A long-lived deed attested by a classical signature does not meet that test, so an institution acting as *issuer* needs a hash-based or lattice signature, or a post-quantum notary in front of it.

**Questions for a lawyer, not for this file:** whether an arbitration clause naming a protocol-defined arbiter yields an award a national court enforces; what liability a named witness or arbiter takes on; and whether operators of witnesses that see only hashes are "service providers" under the rules the survey flags for 2027 `[READ LS-07 §11 V7]`. The survey also notes that a named set which votes on interventions is an identifiable group. A design with no single named set changes that fact pattern; I cannot say in which direction.

---

## 7. What this makes of architectures A, B and C

### 7.1 The reading

`[INFERRED]`

- **B's interface, without B's base.** architectures.md §2.1: "the base is a resolution-lane machine and nothing else". Here every authority is that machine, for the objects and lanes that name it. B is the special case in which everyone names the same one.
- **C-fed's leaf level.** A federated community is an authority whose succession rule points at a parent; the parent is the natural fallback for exit (§4.8) and the natural arbiter for its children (the lowest common ancestor). C-fed adds structure to how authorities relate; this file is about what a participant does with authorities however they relate.
- **C-mesh is a witness policy computed from the object's id and a beacon.** It is the one point on the continuum where the participant does not choose, and it needs a pool with a membership rule. architectures §3.3 says it also needs a small corrupt fraction; committees.md §11 corrects that to a small *silent* fraction, by moving the quorum.
- **A is one possible authority.** A flat validator set with lanes as its only interface is the widest audience on offer. It is worth having as a common arbiter for strangers, a time anchor for §4.3's rewrite defence, a home for assets that want one, and a large mint for admission keys. It may also execute shared public state for those who want global atomic composability among themselves and are willing to pay for everything conflicting with everything. Nobody else has to.

The nesting the predecessor noted becomes a statement about policies: a participant can name A's set, a small group, and three friends in one formula.

**The boundary of flexibility is the theorem.** Per-object uniqueness can be chosen by the participant. Every decision that involves several writers or several objects needs one authority all of them accept, for that decision. The design does not remove agreement; it confines it to the parties and the moment where a joint decision actually exists.

### 7.2 Which pqtr and ancestor pieces plug in where

| Piece | Role here |
|---|---|
| pqtr-sched `Resolver`, lanes, tags with an evidence-kind byte | every authority's state machine. Needs one addition: a seal lane that admits an arbitrary digest once and answers with a one-time signature, since a calendar tag enumerates outcomes and a step's digest is not enumerable (the prior-art report's rule: "a digest-bound share must be inside the signed COMMIT" `[READ PA §0]`) |
| `Master::resolve` (puncturable) | per-lane forward secrecy: the unrealized branch of a swap is erased |
| `encrypt_to` / `decrypt_as` (recipient release) | sealed delivery (§4.6); key recovery through guardians (§4.8) |
| `seal_branches` | per-outcome instructions in a lane: what each party should receive on commit and on fail |
| `LinearPolicy` | a small venue's one-dimensional aggregate |
| The signed-packets evidence kind (today a Keccak-MAC stand-in in tests `[READ A2 §1]`) | made real: "an attestation by authority descriptor D" is the evidence one authority accepts from another. This is the wire between any two points on the continuum |
| Construction A | the default envelope. "It is the only construction where the sender picks the authorities and the policy, and the authorities never coordinate" `[READ L13 §0]`. 3.4–8 kB for three to seven named authorities `[RAN §3]` |
| Threshold ML-KEM, TSKE, C1 | internal to a large, slow-changing authority, which then appears in a policy as one atom of 1.1–2.8 kB. From outside, a hundred validators with a joint key are one authority |
| Dealer-sampled slot keys (NR §8.3) | the atom for "an assembly drawn from a population": about 30 kB whatever the population `[READ NR §8.3]` |
| Any-trust samples (26–41) | custodians and watchers (§4.4 V3, §4.8) |
| Per-epoch one-time key trees with erasure | every authority's and every holder's signing keys; the erasure is what makes a handover mean something |
| Generic Simplex engine and its per-committee safety theorem | inside any group authority |
| minidregg `Kernel/Joint*.lean` | the arbiter of §4.5 when the parties' own groups decide |
| `World.admit` (typed cells, guarded patches, read footprints, nullifiers) | the cell program. Note the survey's point that a declared input list in the clear "tells an observer which cells a sealed transaction touches" `[READ LS index §0 item 7]`; here the footprint stays with the holder and only a digest reaches the witnesses |
| breadstuffs custody receipts and fraud proofs | the dispute pattern of §4.7, with hash signatures and with the absence supplied by a named authority |
| breadstuffs slot caveats; dsig positive-heartbeat leases | capability caveats and leases (§6.1) |
| L24 admission keys | per-authority denial-of-service control; an agent's allowance is the same object handed down |
| Compact Shielded CSV's nullifier and degriefer | the unlinkable witness setting (§4.2) and, with a recursive prover, V5 |

### 7.3 Three landscape findings that change weight here

- "Release shares cap what any scalable consensus could save. If the release threshold is over all validators, each node handles Θ(n) shares per slot whatever the agreement protocol costs" `[READ LS index §0 item 2]`. Under participant-chosen policies a release is performed by the authorities a sender named, so its cost follows the policy and not the population.
- Committee-held threshold keys failed three ways in 2026: a hostile member leaking shares through failed signing rounds, a memory-safety bug in the messaging library, and a per-epoch key generation that halted a chain during restarts `[READ LS index §0 item 3]`. That supports keys generated locally by each authority as the default, and joint keys only inside authorities whose membership moves slowly, with restart-safe key material and an abort that leaks nothing.
- Linera, the nearest design to "one small chain per user", ceased operations in September 2026 before mainnet, and "a leased validator set and ordering as a service found no buyers" `[READ LS index §0.1 and item 11]`. Those are facts about demand for ordering sold as a product. In this file witnessing is a relationship a participant sets up, not a service the design sells; that is a difference in kind, and it is also not evidence that anyone wants it.

### 7.4 Reconciliation with `committees.md`

The two lanes arrived at the same frame independently: committees.md §0 item 7 reads "an assembly is one kind of authority, not the mechanism … A participant's policy is a monotone formula over atoms of any kind: a key they hold, notaries they chose, a group, an assembly nobody chose, a whole pool, a court." `[READ committees.md §0, §1.1–1.2, §2.5, §4, D1, §6.1, §11; the rest not read]` Where they touch:

| Joint | committees.md | This file | Resolution |
|---|---|---|---|
| The interface | an assembly's output is each seat's own one-time signature with its ticket, bound to (pool, epoch, slot, step, digest) (§4) | an attestation is a one-time signature over (authority, version, tag, digest) | the same object. A descriptor for a pool carries its ledger rule and beacon in the succession field |
| Thresholds | quorum ρ is "safe while fewer than 2ρ−1 of its seats are corrupt and live while at most 1−ρ are silent"; 171 seats at 0.8 for 2⁻⁴⁰ against a pool one-third corrupt (§0 items 1, 3) | t of m survives 2t − m − 1 colluding and m − t silent (§1.2) | the same dial. Its numbers for sampled bodies supersede the symmetric-rule sizes I inherited from `architectures.md` §3.3 |
| Absence | "a sampled assembly attests presences"; "a ladder of assemblies needs one standing arbiter of absences per scope" (§2.5) | arbiters, exit fallbacks and lease lanes decide absences | adopted in §1.2: seal for every authority, lane only for standing ones |
| Secrecy | "secrecy cannot be escalated … a secret is as safe as the first body that can open it" (§2.5) | no containment for secrets; the sender writes the policy (§5.2) | the same statement |
| Hand-over and rewriting | no standing witnesses: items carry their predecessor's path and assemblies are redrawn per slot; an epoch's slot votes add up to a quorum of the pool as a second finality (D1, best design) | chosen witnesses hand over by a step; old witnesses can sign the past (§4.3) | an assembly-witnessed cell inherits the pool's defence and the pool's own long-range question; a cell with chosen witnesses needs the anchoring of §4.3. Both are open in the same place |
| Sybil base | "pool should be a first-class, plural object with its own weight rule, and a relying party's policy should name pools" (§11) | Sybil resistance is each sampled authority's problem (section 2 of this file) | the same position |
| Who is the witness for strangers | "the sampled assembly earns its place as the witness two strangers can share without having chosen each other" (§0 item 7) | strangers meet at an authority both accept (§4.5) | complementary: an assembly is the witness nobody had to choose; its pool's arbiter, or any standing authority both accept, decides the lane |

One difference in emphasis remains. committees.md's best design gives every pool member one tree carrying lottery tickets, vote keys and release seeds, and keeps "secrecy out of the small bodies". This file lets a sender seal to three friends. Both are right for their relying parties; the policy language is what lets one person use each where it fits.

---

## 8. The first workload, end to end

### 8.1 The workload

**A conditional sale between two parties who chose differently, one of them an agent.** `[INFERRED]`

- Ana is a person. Her cells are witnessed 3 of 4 by two friends' devices, a notary her housing co-op runs, and a notary she pays: four distinct operators, none of them her. Her recovery secret is sealed to 3 of 5 guardians, one of which is her own second device.
- Bo is a small business. Bo's purchasing agent holds a budget sub-cell with a per-era cap and a one-hour lease, witnessed by a notary service Bo uses.
- Ana sells a file (or a credential, or a metered delivery: see the end of this section). The price is in an asset both hold.
- The arbiter is a notary both know. The dispute path is: the arbiter for one hour; then a two-of-three panel from different operators for a day; then a named human arbitrator.

Steps, with what is exercised:

| | Step | Exercises |
|---|---|---|
| 1 | The agent shows Ana its delegation chain, cap and current lease. Ana's acceptance policy checks them and the witness policy of the budget cell | §6.1; acceptance policies; leases |
| 2 | They found a lane at the arbiter: {commit, fail}, a deadline, clauses naming both witness-policy digests and the custodians | resolution lanes |
| 3 | Ana seals the file to (commit atom, the agent's fresh key) and deposits the ciphertext with two custodians, who sign receipts | recipient release; custody receipts |
| 4 | The agent locks the payment on the budget cell; Ana locks nothing but her promise (or a bond). Each lock is one step with a receipt | cells; seals; receipts |
| 5 | The arbiter admits commit on seeing the lock and the custody receipts, and releases the commit key; or admits fail at the deadline and erases it | admit-once; release; branch erasure |
| 6 | The agent decrypts. The payment's successor names Ana; her next step re-homes it under her own witnesses | sealed delivery; handover |
| 7 | Fault injections: the agent double-locks; Ana's notary attests twice; a custodian drops the ciphertext; the payload is garbage; Bo's lease lapses mid-sale; Ana's witnesses go silent and she exits | every row of §4.7's table; §4.8's exit |

The model's byte count for the lock-and-resolve core is about 15 kB when both sides lock `[RAN §4]`, less here since only the agent does, plus a 2–5 kB envelope `[RAN §3]`.

**Why this one.** It is the two-party case of the L18 venue (k locks on one freeze-and-clear lane), so nothing built for it is wasted on the workload questions.md Q7 leans toward. It touches every format in §2. It has a person, an agent, a notary, and a human arbitrator in one transaction, which is the mixed society in miniature. And a relying party needs from the wider world exactly "that this decision is unique, and when it timed out", which is Q2's test for whether B's interface suffices.

**The version that points at ember's long aim.** Replace the file with "10 kWh delivered between 14:00 and 15:00" and the custody receipts with a meter authority's attestation; the lane's commit clause is the meter reading. The meter operator or utility is then a legacy institution attached as an evidence source (§6.2 form 1). I have not read the dispatch notes in the ancestor repositories; this is a pointer for whoever does.

### 8.2 Build order

1. **The authority interface.** Descriptor, succession chain, attestation, cut, and the seal lane, as an extension of pqtr-sched; a reference verifier that checks any authority's statement from its descriptor. This is the piece wasted in no architecture: it is A's application interface, B's base, C's parent–child link, and every witness here.
2. **The evidence kind "attested by descriptor D"** with real one-time signatures, replacing the MAC stand-in.
3. **A cell library**: genesis and step records, receipts, policy evaluation, receiver re-execution (V1) over a `World.admit`-shaped program.
4. **The two-lock lane** with `seal_branches` and `encrypt_to`, custody receipts ported to hash signatures, and the fault injections of step 7 as tests that must fail closed.
5. **Budget sub-cells, leases and the hash-chain allowance.**
6. **Exit and handover**, then the dispute path with a bond cell.
7. Later, and only when an object must cross a border with its history hidden: one recursive proof of one cell's history (V5), sized on real hardware.

### 8.3 What to prove first

Stated against an abstract authority, so each is reusable at every point of the continuum (this extends questions Q17 item 3):

1. Admit-once and fail-at-deadline for the lane machine, including the seal lane.
2. **Swap atomicity, relative to stated trust**: if the arbiter attests at most one outcome and each party's witnesses satisfy that party's own assumption, then no execution leaves one cell on its commit successor and the other on its fail successor.
3. **Containment**: if the arbiter and Ana's witnesses are as she assumes and Bo's are arbitrarily faulty, Ana's loss is bounded by the value of what she accepted from Bo; with a home authority, a faulty domain's exports are bounded by its deposits.
4. **No blame for the obedient**: no evidence predicate in §4.7 fires on a witness, holder or custodian that followed its rule (the ledger's HotStuff caution, §9).

### 8.4 Experiments that would discriminate

| Question | Experiment | What it decides |
|---|---|---|
| Is the interface really one interface? | Run step 5 of the workload three times with the arbiter as a single key, a group of four running the Simplex engine, and a pqtr-sched validator set, with no change on the parties' side | whether "authority" is an abstraction or a wish |
| How often do independent witnesses wedge? | Drive a 3-of-4 policy with a buggy client that retries with a changed step | whether single-writer cells need the un-wedge clause by default |
| Where is the border for proofs? | Measure V1's carried history against one recursive proof for a real cell program | fixes the crossover that the model puts at 22–97 steps |
| Does the home's conservation rule leak too much? | For one asset, list what the home sees over a day of the workload | tests §5.2 item 2 against §5.3 |
| Can a policy count domains? | Write the acceptance policy "3 of 4, distinct operators, one human" and try to satisfy it with one operator's agents | what the declared-domain field must contain to be worth anything |
| Does scoping make hiding easier or only different? (architectures §6, last row) | The workload's observer table (§5.3), measured | the same claim, on a concrete case |

---

## 9. What this gives up, what stays open, and where totality could creep back

**Given up.**
- A global statement of supply, unless an asset names a home. Canton has the same gap: "there is no public supply audit" `[READ via LS-07 §6.1]`.
- Freshness without contacting an object's witnesses.
- Atomic steps between parties who share no acceptable authority and cannot assume synchrony.
- Liveness independent of one's own choices: silent witnesses stall a cell until the exit clause runs.
- Large anonymity sets by default.
- Simplicity for the user. A person now has policies to write. Defaults, templates and agents that manage them are part of the design and I have not designed them.

**Open problems** `[INFERRED]`.
1. **Who attests failure domains.** A declared operator or model family is a claim. Without some attestation, "distinct operators" is unverifiable; with a single attester, that attester is a centre.
2. **A fault model between "a fraction of everything" and "you chose badly"** (architectures §3.8 asks the same). The wise/naive/guild vocabulary of asymmetric trust is the nearest thing; I read its definitions and none of its protocols.
3. **The union arbiter.** Whether two witness policies can always be compiled into one group that both sides accept, and at what cost in assumptions.
4. **The rewrite defence.** Anchoring in authorities of the reader's choosing is as good as those authorities; a quantitative statement is missing.
5. **Verifiable sealed payloads** without a dispute, post-quantum, at useful sizes. L13 found none measured for ML-KEM.
6. **Nullifier growth at a witness.** Every witness's seal index grows without bound in CSV's design; ember's dsig line has a "stateless delta-ring" non-membership structure with client fast-forward that I saw only in a docstring.
7. **Policy privacy.** Witness policies are visible to receivers and policy digests to arbiters. Hiding them is unexamined.
8. **Usability of acceptance policies**, for people and for agents acting for people.

**Where a totalizing structure could return**, so that it can be watched for:
- **The widest authority becomes mandatory in practice** because everyone's acceptance policy demands it. Deployed federated agreement "has converged on proof of authority with the list maintained by mutual inclusion" `[READ via LS-01 §2, that lane's inference]`.
- **Asset homes** are centres for their assets. Issuer-witnessed assets are the counterweight.
- **Anonymity** rewards large shared witnesses and mints.
- **The formats themselves** are a commons someone maintains. Scheme identifiers in every record and per-object replaceability keep any one maintainer from being a chokepoint, in principle.
- **Law** can make an authority mandatory for a class of objects. The design neither prevents nor assists that.

**Claims here that most need ember's scrutiny.**
1. "An authority's tag is a single-use seal, so witnessing and release are one interface." If a workload needs witnesses to do more than admit once and sign, the interface grows.
2. "One policy language for sealing, witnessing, accepting and disputing." The four uses want different thresholds (table §1.2) and possibly different operators; I have shown they fit one formula language, not that one evaluator serves all four.
3. "A cell with several writers needs one sequencer." This is my reading of a theorem whose abstract and introduction I read.
4. "Issuer-witnessed assets need no common authority." True for uniqueness; I have not examined redemption, credit limits or pathfinding.
5. "Budget plus lease makes delegation revocable without a race." The lease moves the race to the era boundary; whether one era of exposure is acceptable is a per-use judgment.
6. "The home sees flows and nothing else." Flows between small domains may be most of what there is to see.

---

## 10. What I read and did not

**Read in this lane.**
- `limits.md`, `variables.md`, `architectures.md`, `questions.md`: in full. `scripts/costs.py` constants and the first sixty lines of `costs.out`.
- `committees.md`: §0, §1.1–1.2, §2.5, §4, design D1, §6.1, §11 (about 150 of 525 lines). Not its amplification mathematics, its adaptive-adversary section, designs D2 and D3, or its scripts.
- Prior-art report: §0–4 in full (lines 1–225). Sub-lane notes A and B: grep hits only.
- Landscape: `index.md` §0–§1; file 01 §2, §5, §6; file 07 §6 and §11; file 10 §2.7; file 05 §1.8; file 12 §F. Nothing else in those files.
- L13 report: §0–2.3 and §2.6–3 (lines 1–215 and 312–352). Not §2.4–2.5 or §4–6.
- pqtr-a-2 report: summary and §0–3 (150 lines). No pqtr source.
- Negatives revisited: §8 only.
- Breadstuffs: the files and extents in the table of section 3 above. I ran no test and built nothing. I did not read `sdk/src/cipherclerk.rs`, the executor's sovereign branch in `turn/src/executor/execute.rs`, `cell/src/note_bridge.rs`, `captp/src/handoff.rs`, the Lean custody model, or the 23-lane audit the prior-art report mentions.
- Papers, at the extents tagged: Compact Shielded CSV (about 500 of 3,821 lines); Amores-Sesar et al. 2026 (150 of 855); Cachin–Tackmann (about 80 lines around Definition 4); PCC (about 120 of 2,442); CryptoConcurrency, macaroons, Anduin, Tomašev et al., Lewis-Pye–Shapiro, Bowe–Miers, pod, proof-carrying agent actions: abstracts only.
- One docstring in ember's dsig Lean tree.

**Not read, and relied on by memory or snippet.** The Guy Fawkes protocol; PayWord; refereed delegation; Malkhi–Reiter quorum systems; the Corda white paper and documentation beyond search excerpts; RGB and Taproot Assets beyond search excerpts (Taproot Assets' "universes" are a relevant precedent for an asset-chosen audit authority and I did not get past the snippet); the petname essays; OCapN's handoff specification; UCAN's specification; anything on polycentric governance beyond titles and abstracts in search results, which is why this file makes no claim from that literature. The asymmetric-trust compiler, the depth hierarchy paper it builds on, and every protocol in Cachin–Tackmann. ember's dark-coordination paper and the dispatch notes. No web page was opened beyond the search excerpts; no paper was downloaded.

**Not done.** No protocol here is specified to the level of messages. No adversarial schedule was run. The cost figures are one model with three guessed constants (step-record size, caveat size, delegation body size), all named in the script.

## Files

- `~/dev/pqois/docs/design/participant-trust.md` (this file)
- `~/dev/pqois/docs/design/scripts/participant_trust_costs.py` and `participant_trust_costs.out`
- `~/dev/pqois/docs/design/questions.md`: one new marked section at its end
- Search excerpts: `<scratch>` through `q7-plural.txt`
