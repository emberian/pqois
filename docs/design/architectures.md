# pqois: three candidate architectures

> **Superseded as the working design (2026-12-21)** by `architecture-v2.md`. C-mesh and the sampling in C's spine are withdrawn (`retired-sampling.md`).

2026-12-21. Design lane. Nothing here is built or proved; every architecture is a sketch worked far enough to compare. Tags as in `limits.md`; "§n" refers to `limits.md` unless a file is named; "Vxx" refers to `variables.md`. Numbers tagged `[RAN]` are from `scripts/costs.py`, a model with named constants, not a measurement.

> "considering all the concepts as ... concepts, that can be decompiled into their actual physical/mathematical limits, and see what we can't do towards some scale-free mesh of joining and leaving flexibly" — ember

Each architecture is one answer to a single question from the limits ledger: **what has to be global?**

| | Answer | One line |
|---|---|---|
| **A** | Everything | One validator set orders, executes, stores and holds keys for all state. |
| **B** | Only uniqueness, cuts, absence and last-resort keys | A small base admits one outcome per lane and releases on it; the parties to a decision make the decision. |
| **C** | Nothing by necessity | Groups of bounded size, recursively federated; global facts are assembled by recursion and sampling when someone wants them. |

They nest. A's validator set can serve as B's base. B's instances are C's leaf groups, and C replaces B's fixed base with a recursion of assemblies. So the choice is less "which one" than "which layer is primary, and in what order to build" (§5 of this file).

---

## 1. Architecture A: one validator set, Simplex-style ordering, the release layer

### 1.1 Sketch

- **Set.** n validators, n ≥ 3f+1, admitted by some rule that is not $DREGG stake (V-R4). Practical size about 100; the cost model below puts the post-quantum wall near 10³.
- **Ordering.** Generic Simplex with 1/3-VA (arXiv 2609.32985): propose, vote, commit; the agreement path is authenticated by MACs only; the COMMIT and the proposer's header are signed with one-time hash signatures from a per-epoch key tree `[READ via prior-art report §0–1]`.
- **Release.** The release share rides on COMMIT at threshold n−f, bound to the view, with release after local decision as the slow path `[READ via E §4.3; L19 §2.1]`. This rests on the unproved lemma that n−2f correct COMMITs make the view's value permanent.
- **Execution.** Order signed calls, then execute; a fee envelope outside the seal; an ordered item that turns out invalid is a paid, recorded no-op; a quorum signs the post-execution root `[READ via prior-art report §1 item 4]`.
- **Membership.** Changes installed at a commit, configuration identity in every signed message, a learner phase, a churn bound; Constitutional Consensus's amendment and coronate hand-off `[READ via prior-art report §5.6]`.
- **Outsiders.** A checkpoint certificate off the vote path: a list of one-time signatures at n ≈ 100, a hash-based SNARK aggregate above that.
- **Later step.** Several proposers per slot (Quantum Chorus/Coda shape) with proposer-sealed proposals. Lane E warns this "is not a parameter change of Generic Simplex" and that the Lean proof covers the single-leader protocol only `[READ TA findings-D §3]`.

This is the prior-art report's recommendation. It is the best-evidenced of the three and it is the design the audit says answers a narrower question than ember asked.

### 1.2 Where each existing piece plugs in

| Piece | Role in A |
|---|---|
| minidregg `Kernel/GenericSimplex*.lean` and its safety proofs | the ordering core, at one committee size |
| The n−2f COMMIT lemma (unproved) | the first new theorem; licenses the share on COMMIT |
| Install discipline D0–D8, `ConfigBoundary.lean`, `LeaveDrain.lean` | reconfiguration |
| Per-epoch one-time key trees (F §6) | vote keys; the same tree can carry release seeds and give forward security (TA S8) |
| pqtr-sched (construction A) | user sealing to a named slot or lane; 113.6 kB per leaf at n = 100 `[RAN §2]`; 64 B release, which can *be* the COMMIT (TA S8) |
| pqtr-mpc (threshold ML-KEM) or pqtr-tske | chain-owned per-slot keys with 1.1 kB or 2.8 kB ciphertexts, and the beacon (unique released key) |
| C1 (v2, v2-2f, or the one-message variant in NR §8.1) | sealing to a label with no registration; "encrypt to any future round from one key" (TA S10) |
| Hash-only secret sharing dealt by the proposer (ASKS; Anza's packed sharing) | proposer-sealed proposals, no key at all (TA S9) |
| L19 §2.1 binding rule; L12 Route F; evidence types LosingRelease and EarlyRelease | release timing, share verification at degree 2f, release accountability |
| L13 resolution lanes, recipient release, branch sealing, linear release | already built on construction A in pqtr-sched `[READ pqtr docs/reports/pqtr-a-2.md summary]` |
| L24 admission keys, tiers, private reads | the fee envelope and the anonymity layer, sized for n = 100 |
| L16 sealing rules | rule 1 for batches and proposer sealing; ticketed lanes for user mempool |
| L18 clearing | a venue is a contract on the chain; the sealed batch opens at a freeze slot |
| `World.admit` shape (typed cells, footprints, nullifiers) | the executor's data model |

### 1.3 What it gives up

- **Scale-free joining and leaving, in every reading of V-R1 except the threshold one.** Joining is a global reconfiguration; every validator carries every transaction; cost per validator grows with n.
- **Cheapness.** Every transaction is executed and stored n times and competes in one fee market (§6).
- **Hiding from the validators after release.** Everything sealed opens to all n and to the public.
- **Per-user or per-group trust.** One fault threshold for everyone.

### 1.4 Which limits bind

- n ≥ 3f+1 and n² messages per decision (§1): 128,700 messages per view at n = 100 `[RAN §2]`.
- No compact post-quantum quorum certificate (§10).
- Secrecy threshold at most 2f with guaranteed release, and jointly held keys must be reshared at every membership change (§3, §7).
- Accountability only for what is signed; no forensic theorem exists for this protocol family (§9).
- Dynamic availability is impossible here: departure must be announced (§3).
- Fee-mechanism impossibilities apply in full, because there is one contended order (§6).

### 1.5 Cost sketch `[RAN §2]`

Per validator, inbound, per block, with a 64 B seed share on each COMMIT:

| n | messages per view | per validator per block | at 2 blocks/s | checkpoint certificate (list) |
|---|---|---|---|---|
| 30 | 11,310 | 55 kB | 0.9 Mbit/s | 20 kB |
| 100 | 128,700 | 186 kB | 3.0 Mbit/s | 64 kB |
| 300 | 1.2·10⁶ | 562 kB | 9.0 Mbit/s | 191 kB |
| 1,000 | 1.3·10⁷ | 1.9 MB | 30 Mbit/s | 635 kB (or a ~227 kB aggregate) |
| 10,000 | 1.3·10⁹ | 18.8 MB | 301 Mbit/s | 6.4 MB |

With a 2.6 kB TSKE release in place of the seed, multiply by about 2.3. One-time vote keys for two signed message types over 18,000 slots are 86 MB per validator per epoch at n = 100 and 8.6 GB at n = 10⁴. These figures leave out the transactions themselves, which every validator also receives, executes and stores.

### 1.6 Open

Liveness of the engine is "proved for no roster size"; the base case of the running replica's safety is unproved; the fsync ruling must be re-decided; which fallback messages are signed is undecided; no distributed key has been generated across hosts in either ancestor repository `[READ via prior-art report §0, §3.7, §3.12]`.

---

## 2. Architecture B: a notarizing base under many small joint-decision instances

The audit's synthesis S7 says the evidence for this design was in the prior-art notes and was not argued: minidregg already runs one Simplex instance per joint-decision slot among participant domains; CryptoConcurrency lets owners choose their own consensus with validators notarizing; Constitutional Consensus gives each group its own amendment rule; Pastro shows membership need not be consensus `[READ TA §6 S7]`.

A deployed relative exists. In Canton a sequencer orders encrypted "views" and delivers each only to its designated recipients, a mediator collects confirmations and issues the verdict (two-phase commit), the stakeholders of each view validate it, and "the synchronizer cannot access the symmetric session key, and, consequently, cannot decrypt the views"; the public network's synchronizer is run by 13 nodes. What it leaves is also B's weak point: nobody checks a view they are not a party to, so "a holder's assurance about an asset is the signatories' honesty … there is no public supply audit" `[READ via LS-07 §6.1 and LS-01 §1; the last quotation is that lane's inference]`. The landscape lane files this family as "do not replicate the data" and notes it "is the only family that reduces cost instead of adding it" `[READ LS-07 §0]`. Canton is classical cryptography with no release layer; B is the same shape with post-quantum votes, lanes, and release on admission.

### 2.1 Sketch

**The base is a resolution-lane machine and nothing else.** L13 §2.6 defines a resolution: fixed at founding, with an identifier, a finite outcome set that includes failure, a deadline, and clauses saying which evidence admits which outcome; the chain "admits at most one outcome, once; at the deadline it admits failure", and on admission releases that lane's key and erases the rest `[READ L13 §2.6]`. pqtr-sched's `Resolver` already implements it `[READ pqtr-a-2 summary]`. In B, that interface *is* the base.

- **Base set.** A modest, slow-changing set (30–100). It runs an ordering core only to agree on a sequence of *cuts*. A cut is a set of admitted (lane, outcome) pairs; order inside a cut means nothing.
- **What the base holds per decision.** An item of about 72 B: (lane id, sequence number, digest of the decision, outcome index) `[RAN §3]`, plus whatever authorizes it (below). It never sees content, never executes application logic, and stores no application data.
- **What the base decides.** (1) Uniqueness: at most one outcome per (lane, sequence number). (2) Absence: a lane that reaches its deadline resolves to failure. This is the decision that §2 says needs consensus or synchrony. (3) Cuts, which give outsiders a common "now" and a root to check non-membership against. (4) Its own membership. (5) Optionally one fixed rule: conservation of value moving between instances (§2.4 below).
- **Instances.** An instance is a set of participants with a registered roster and rule. The participants reach each decision among themselves by whatever agreement they chose: nothing for one owner, a pair of signatures for two, a Simplex instance per decision slot for k (minidregg `JointSimplexBinding`: each participant domain votes yes or no; the last required domain keeps its abort until the others are ready `[READ]`). The result goes to the base as one item.
- **Finality.** A decision is final when a cut containing its item is certified.
- **Ruling R12 applies literally**: "a commit certificate is evidence of ordering and never of authorization" `[READ via prior-art report §3.2]`. The base orders (admits once); those who rely on a decision check its authorization, or trust the instance.

**What the base checks before admitting an item** is a variable with three settings: nothing beyond a registered submitter (72 B per item, no transferable evidence of who asked); one one-time signature by the instance's submitter (about 1 kB per item); the instance's own certificate (k−f signatures, 2.9 kB at k = 4). The second seems the natural default: it makes squatting impossible and makes a double submission self-incriminating, and leaves validity inside the instance, where the damage of a wrong decision also stays `[INFERRED]`.

### 2.2 Where each existing piece plugs in

| Piece | Role in B |
|---|---|
| pqtr-sched `Resolver`, lanes, puncturable master | **the base's state machine**: one lane per open decision, admit once, release, erase |
| minidregg Generic Simplex engine and proofs | twice: the base's cut agreement, and every k-party instance. The safety theorem is per committee for n ≥ 3f+1, so it covers both |
| minidregg `Kernel/Joint*.lean` (16 files, 2,938 lines `[RAN ls, wc]`; the audit counted 17) | the participant side of a joint decision, already written |
| Constitutional Consensus amendment rule | each instance amends its own roster; the amendment is an item in its own lane |
| Install discipline D0–D8 | the base's own reconfiguration, and any instance large enough to need it |
| Construction A | **the default release primitive for instances.** At k = 4–30 a ciphertext to the whole group is 4.5–34 kB `[RAN §3]`, there is no key ceremony, and the sender picks the threshold. Its one large cost was linear size in n, which scoping removes |
| Threshold ML-KEM, TSKE, C1 | base-level keys only: the base changes slowly, so a jointly held key is affordable there. They give a 1.1–2.8 kB "base atom" a sender can AND with the group's atoms |
| L13 access structures over (authority, event) | native. An instance group is an authority; the base is an authority; a sender writes a policy over both |
| L19 §2.1 | applies inside each instance and at the base. The two-layer variant becomes structural: the base's lane key (quorum threshold, outcome-specific) can wrap the group's release |
| L12 Route F | at the base, if it holds degree-2f shares |
| L24 admission keys | minted by the base once per epoch; spent at the base (to found or notarize) and inside instances |
| L24 tiers and private reads | the base sees no content, so pre-open inference by base validators mostly disappears; network anonymity is needed toward the instance's own members and toward observers of the base's item stream |
| L16 sealing rules | rule 1 fits: everything sealed to a venue's freeze lane is meant to open together; rule 4 (share the payload among the group) is cheap at small k |
| L18 clearing | a venue is an instance: orders sealed to its freeze lane, cleared by a small computation among its operators, the price certificate notarized at the base |
| captp custody receipts and fraud proofs | the pattern for disputes: "the adjudicator reads the owner's cell and not the disputant"; here the adjudicator is the base reading a lane |
| `World.admit` | the state machine *inside* an instance |
| Per-epoch one-time key trees | registered at founding by each participant; the base can judge equivocation from two signed items |

### 2.3 What it gives up

- **Global atomic composability.** A transaction touches one instance, or several by an explicit joint decision. There is no "call any contract atomically".
- **Liveness independent of your counterparties.** An instance can be stalled by its own members. The base's deadline rule is the escape, and it resolves to *failure*, not to progress.
- **Uniform security.** A decision is as sound as the instance that made it. The base guarantees only that there is one of it.
- **A public, replayable history.** Nobody outside an instance holds its data unless asked to. A later receiver of an asset needs its provenance, a recursive proof of it, or settlement through the base's value rule (V-X7).
- **Scale-freeness of the base itself.** Instances come and go freely; the base is still a fixed, privileged set. Its job is narrow and content-blind, which is what would let C replace it.

### 2.4 Value between instances

If an instance can hand assets to another, a corrupt instance could mint. The standard containment is a "firewall": the layer above tracks how much value each child holds and refuses outflows beyond it. Filecoin's hierarchical consensus describes child subnets as "firewalled from parent subnets" `[SNIPPET, Protocol Labs page]`. In B the base would run one fixed rule: per-instance escrow totals, changed only by notarized items, with outflow ≤ balance. Withdrawal is a decrement under a floor, which is not invariant-confluent (§2), and the instance's lane sequence is its single writer, so no extra agreement is needed `[INFERRED]`. Cost: the base sees net flows between instances at settlement. Hiding those amounts needs commitments and range proofs, unsized here.

### 2.5 Which limits bind

- Consensus number k (§2): an instance of k writers must run consensus among a group the k accept; and by the asymmetric-trust result, that group needs one shared quorum system.
- Proving a negative (§2): revocation, expiry and "unspent" still go through the base. That is exactly its job description.
- Atomic commit (§2): cross-instance steps block without the base as certifying log.
- Post-quantum certificate size (§10), softened: one cut certificate (20–64 kB) is shared by every item in the cut.
- n² at the base (§1) remains, amortized: one cut costs each base validator 186 kB at n_b = 100 however many items it covers; at 10⁴ items per second that is under 20 B per item `[RAN §3]`.
- Secrecy threshold (§7) is now two thresholds: the group's and, if the sender asks for the base atom, the base's quorum. An early opening needs both.
- Accountability (§9) improves in one structural way: every instance has a judge outside it (the base), and the base has judges outside it (every instance holding its signed cuts). ember's earlier notes observed that release misbehaviour is punishable "only if a judge outside the quorum sees it".

### 2.6 Cost sketch `[RAN §3]`

| Quantity | Value |
|---|---|
| Base validator, per cut (n_b = 100) | 186 kB inbound, independent of item count |
| Base validator, item traffic at 10⁴ decisions/s | 5.8 Mbit/s at 72 B per item; about 80 Mbit/s if each item carries a 952 B signature |
| One joint decision among k = 4 | 5.6 kB per participant, 23 kB total |
| One joint decision among k = 16 | 28 kB per participant, 451 kB total |
| Sealed bid to a group of 4 / 16 / 30 (construction A) | 4.5 / 18 / 34 kB |
| Proof to an outsider: object X has head h at cut c | under 1 kB of Merkle path plus one 64 kB cut certificate shared by all proofs at that cut |
| Execution and storage per decision | k copies, not n |

Compared with A at the same base size, the base's bandwidth per decision falls from "the transaction, executed and stored 100 times" to "72 B to 1 kB, hashed once". The work that remains is done by the k parties who care.

### 2.7 Open

- The base's exact admission check (three settings above) and what evidence each leaves.
- Whether cuts need the ordering core at all, or lattice agreement on admitted sets suffices. Conflicting items for one (lane, sequence) and deadline decisions are the two things that seem to need a sequencing point `[INFERRED]`.
- Provenance for receivers (V-X7).
- How an instance recovers when its members disappear: who holds its state (an any-trust backup of 26 holders? `[RAN §1]`), and whether exit to the base's value rule is always possible.
- Anonymity toward one's own counterparties in a small instance.
- Prior systems with this shape: Canton (above, via the landscape lane); and, from memory and unread, Corda's notaries, client-side validation with single-use seals, Linera's multi-owner microchains, validiums `[MEMORY]`. The landscape lane's file on shared security and rollups was still empty.

---

## 3. Architecture C: recursive groups, sampling, a sparse mesh

This is the direction of ember's sentence. I give it as a spine with two instantiations, because the spine is where the limits bite and the instantiations differ in what they assume about people.

### 3.1 The spine

1. **Every agreement is among a bounded group** of size g (tens to a hundred). No protocol step involves all N.
2. **Groups are authorities** in L13's sense: each has a committed calendar and releases on its own decisions.
3. **A group's parent plays B's base for it**: admits one outcome per lane, decides absences, tracks value crossing the group's boundary, judges equivocation, backs up state. The parent is itself a bounded group.
4. **Global facts are built by recursion.** Each level commits to its children's heads. A cut of everything costs each node one size-g agreement per epoch, whatever N is `[RAN §4]`.
5. **Sampling is used only for jobs that fit it** (NR §4): holding data, watching, mixing and key-making need one honest member in 26–41; anything that needs under a third corrupt in the sample needs a large gap between the population's corruption and one third (§4 table).
6. **Soft state** (peer lists, load, clocks) spreads by gossip and sampled voting and is never agreed exactly.
7. **Cost follows activity.** A quiet group sends nothing; calendars are produced lazily (L13 §3 item 3); Constitutional Consensus has a quiescent mode `[READ via D1 §2.4]`.

The published structure closest to items 1, 3 and 4 is the one inside the polylog-communication agreement protocols: "a polylog(n)-degree communication tree … in which each node is assigned with a committee of polylog(n) parties", a root committee with a 2/3 honest majority, almost all parties connected to it, and certificates aggregated "in a recursive manner up the communication tree" `[READ Boyle–Cohen–Goel §1.2]`. C makes that tree persistent and gives its committees standing duties.

### 3.2 Instantiation C-fed: groups people choose

- **Membership** follows Grassroots Federation: communities form on their own, federate into a directed acyclic graph by mutual consent, leave unilaterally; a community that outgrows direct self-government is governed by an assembly drawn by sortition; parent assemblies are drawn from their children's populations `[READ 2505.02208 §1]`. A person or operator may belong to several communities.
- **Trust is chosen.** You rely on your community because you joined it. A captured community harms its members up to what they placed in it; the parent's value rule stops it minting outward (§2.4 of this file).
- **Leaving is the remedy for capture.** The almost-everywhere results (§3) say some honest parties will sit among corrupt neighbours. In a federation such a party can re-home, provided its state is not hostage: it must hold its own objects' certificates, and its data must have a backup outside the group `[INFERRED]`.
- **Shortcuts.** Two groups that deal with each other often can federate directly, which gives them a nearer common parent and cheaper joint decisions. That is the small-world long link, created by use.
- **Several roots are allowed.** The federation paper is explicit that federations "need not converge to a single apex". By the asymmetric-trust result (§2), parties under different roots can still share uniqueness facts; for a joint *decision* they need a common ancestor or an explicit joint instance.

### 3.3 Instantiation C-mesh: witnesses nobody chooses

- **Each object has a witness set** drawn from the whole population by a public function of its id and an epoch beacon, or privately by lottery tickets (§11). The witnesses enforce one successor per (object, sequence).
- **Size.** For witnesses to give both safety and liveness the sample needs under one third corrupt: 120 members at 10% population corruption, 504 at 20% `[RAN §1]`. A sample where one honest member suffices (26) cannot give liveness for uniqueness, since one corrupt witness could block; it suits backup, watching and mixing.
- **Membership** is a population list everyone can sample from, which itself needs agreement or lattice agreement, or Byzantine-resilient peer sampling `[MEMORY: Brahms]`.
- **Epoch hand-over.** A new witness set must inherit an object's head from the old one. Doing it eagerly costs work proportional to the number of objects, idle ones included; doing it lazily needs the old sets' legitimacy to stay checkable, which is the forward-secure-key problem again.

C-mesh needs a global population measure and a small corruption fraction; C-fed needs neither but gives no guarantee to someone who chose badly. They combine: federated groups for decisions, sampled any-trust sets for backup and watching.

### 3.4 Where each existing piece plugs in

| Piece | Role in C |
|---|---|
| Generic Simplex engine and proofs | at every node of the recursion (the theorem is per committee) |
| `Kernel/Joint*.lean` | cross-group decisions; the arbiter is the lowest common ancestor |
| pqtr-sched `Resolver` and lanes | the parent–child interface at every level |
| Construction A | **the universal release primitive.** Assemblies rotate, so any jointly held key would be reshared at every rotation (§3); per-operator calendars need none. 34 kB to an assembly of 30 |
| Dealer-sampled slot keys (NR §8.3) | compact sealing to "the population": k ≈ 28 keys made by sampled makers, backed up at a quorum; about 30 kB independent of N; verifiable dealing open |
| Sparse one-shot dealing (NR §8.2) | if a jointly held key is wanted at a high level: about 400 dealers who speak once and erase |
| Any-trust chains (NR §8.4) | the anonymity mechanism that fits sampling: 26–69 hops, linear work, abort-and-retry harmless on sealed cells |
| L13 access structures | policies across levels: AND(group, parent), threshold over several roots |
| L19 §2.1; the COMMIT lemma | per group, unchanged |
| Constitutional Consensus; D0–D8 | per group |
| Per-epoch one-time trees with erasure | forward security at every level, so that a past assembly cannot rewrite its term; also the lottery ticket for private sortition |
| L24 admission keys | minted per community or by a high assembly. Smaller mints mean smaller anonymity sets, a real cost of scoping |
| L14 packed MPC over all validators | has no place unless some level is large and stable |
| L18 venues | a venue is a group; cross-venue clearing is a cross-group decision |
| Hash-only ASKS and agreement on a dealer set (lane C's composition) | a setup-free beacon for an assembly |

### 3.5 What it gives up

- **A constant-fraction-of-everything guarantee.** Safety is per group and, for sampled assemblies, probabilistic. An assembly of 100 drawn from a population that is 10% corrupt has more than a third corrupt with probability 2⁻³⁴; at 20% corrupt that is 2⁻¹⁰, and at 25%, 2⁻⁵ `[RAN §8]`. Recursion does not rescue a population that is a quarter corrupt; larger assemblies (300: 2⁻²⁶ at 20%) or accountability have to.
- **Resistance to an adversary who corrupts after seeing who matters.** §1's lower bound says no subquadratic design survives that. Visible assemblies that hold state for a term are targets. Mitigations: short terms, private sortition, roles that speak once and erase (NR §4), forward-secure keys.
- **Global atomic composability and a canonical global order.** There is no block height. Cost of a joint decision grows with distance in the hierarchy.
- **Large anonymity sets by default**, and uniform fees.
- **A simple operational and legal story.** No single validator set to name; that may be a feature or a problem (the landscape lane notes that a named set that votes on interventions is an identifiable group `[READ ../landscape/09-governance-upgrades.md §0 only]`).

### 3.6 Which limits bind

- The strongly adaptive Ω(f²) bound (§1): C exists only under "not strongly adaptive".
- The newer bounds in §1: with only hashes, MACs, ordinary signatures and public randomness, nothing is subquadratic. C needs at least one of private per-node setup for secret self-selection, private channels with erasures, or succinct proofs over signature sets. A chain has registered keys and can have private channels; the lottery ticket of §11 is the private setup.
- The sharding result (§1): groups drawn from one population do not scale against a fully adaptive adversary, and against an epoch-adaptive one they need succinct proofs of each group's state updates every epoch. This bears on C-mesh directly, and on C-fed wherever assemblies are drawn by lot.
- The landscape lane's finding (§1, last row): at 100 to 1,000 known participants nothing beats all-to-all with small unsigned messages. C is not a cheaper way to run a hundred validators. Its case rests on populations in the thousands and up, or on locality of joining, leaving, seeing and executing.
- Sampling tails (§4) and the Sybil question (§3): sortition needs a weight function, and without stake that is personhood, vouching, or an operator list. The landscape lane's summary is that sortition and subsampling "are layers, not bases" `[READ ../landscape/01-sybil-membership.md §0 only]`.
- Almost-everywhere isolation (§3).
- The two dynamic-availability impossibilities (§3): a layer cannot both tolerate silent leaving and produce accountability. C can choose per layer: finality and evidence inside groups (leaving announced, with a drain), availability in the soft layer.
- Atomic commit (§2) at every cross-group step.
- The beacon (§11): sortition needs unpredictable randomness, produced by an assembly that was itself drawn with the previous value.
- The anonymity trilemma (§7), sharpened by small sets.

### 3.7 Cost sketch `[RAN §4, §5]`

| Quantity | g = 30 | g = 100 |
|---|---|---|
| Per member, one local decision | 55 kB | 186 kB |
| Global cut, per node per epoch, at N = 10⁴ / 10⁶ / 10⁹ | 57 kB at each | 189 kB at each |
| Same cut by one flat agreement over all N = 10⁴ | 18.8 MB per node | 18.8 MB per node |
| Light-client proof (one list per level), N = 10⁶ | 101 kB (depth 4) | 192 kB (depth 2) |
| Joint decision, 2 groups, common parent one level up, per participating node | 55 kB | 186 kB |

Messages per global decision at N = 10⁶: all-to-all 1.3·10¹³; recursive groups of 100, 1.3·10⁹; sampled voting about 4·10⁸; a polylog tree about 4·10⁸; gossip 2·10⁷ `[RAN §5]`. The recursive figure is N·g·13: linear in N.

The per-node figures equal A's at n = g. C does not make agreement cheaper. It stops the cost of agreement from depending on how many others exist.

### 3.8 Open

- Whether a persistent committee tree can be maintained under churn with the almost-everywhere guarantee. The protocols that build such trees do it once, for a static adversary; the original analysis had a gap that stood for nineteen years `[READ via LS-02 §3]`; I did not read the construction.
- A concrete instantiation of the "succinctly reconstructed" certificate with hash-based recursion, or a decision that shallow lists (100–320 kB) are good enough.
- The lottery ticket of §11: a design and a grinding analysis.
- What "damage bounded by what you placed in the group" means for hiding, where the damage is information, not value.
- A fault model for C-fed that is neither "fraction of everything" nor "you chose badly". Shapiro's line leaves Byzantine behaviour and liveness largely open `[READ via D1 §1.3]`.
- Hierarchical consensus in Filecoin's sense is prior art I know only from a search excerpt.

---

## 4. Side by side

| | A: one set | B: base + instances | C: recursion and sampling |
|---|---|---|---|
| What is global | everything | uniqueness, absence, cuts, value conservation | nothing by necessity |
| Messages per decision | 13·n² | 13·k² plus one base item | 13·g² per group touched |
| Who executes and stores | all n | the k parties | the group |
| Joining | global reconfiguration | found an instance: one base item | join a group: local |
| Leaving | announced, epoch boundary | stop; open lanes fail at deadline | unilateral; drain inside the group |
| Safety statement | f < n/3 of one set | per instance; base f < n_b/3 for uniqueness | per group; probabilistic for sampled assemblies; damage scoped |
| Adversary it survives | adaptive, within f | adaptive within each set | not strongly adaptive |
| Release primitive that fits | any; jointly held keys affordable | construction A in instances; jointly held keys at the base | construction A; dealer-sampled keys |
| Secrecy threshold | up to 2f of n | group threshold AND base quorum | group threshold AND ancestors, as the sender chooses |
| Outsider's proof | 64 kB list or 227 kB aggregate per checkpoint | 1 kB path + 20–64 kB cut certificate | 60–320 kB chain of lists |
| Judge outside the quorum | none inside the system | the base for instances; instances for the base | the parent for each group |
| Atomic composability | global | inside an instance; joint decisions across | inside a group; cost grows with distance |
| Fee pressure | one global auction | per-item base charge; instances price themselves | per group |
| Anonymity set | everyone on the chain | base-wide for admission keys; small inside an instance | per community unless minted higher |
| Evidence it works | Lean safety proof of the core; two ancestor systems; production relatives | minidregg's joint-decision code; three papers; no end-to-end system I have read | published feasibility results; no system |
| Main unknown | liveness; multi-proposer sealing | provenance and recovery; the base's admission check | maintaining the tree under churn; the adversary model |

## 5. They nest: what to build that is wasted in none

`[INFERRED]`

1. **A proof per committee.** The n−2f COMMIT lemma and the exposure-count invariant (TA S3), stated for any committee with n ≥ 3f+1 and an abstract release authority. A uses it once, B per instance and at the base, C at every node.
2. **The resolution-lane machine** (`Resolver`): admit once, fail at the deadline, release, erase. It is A's market interface, B's whole base, and C's parent–child interface.
3. **One committed tree per operator per epoch** carrying vote keys and release seeds, ratcheted and erased; with a durable record written before any reveal.
4. **Construction A with policies over several authorities.** The piece whose weakness (size linear in n) turns into a strength as groups shrink.
5. **The joint-decision protocol** between groups, with an arbiter. In A it is unused, in B the arbiter is the base, in C the common ancestor.

A path: build A's core at a size of about 30–100 with lanes as its only application interface. That set is then B's base the day instances are allowed to decide for themselves and send only items. C begins when a second base exists and the two federate.

What differs along the path, and so should stay a variable: whether the first set executes application logic at all. If it does, B and C inherit a base that can see and compute on content, and every later scoping step has to take that away.

## 6. Experiments that would discriminate

| Question | Experiment | What it decides |
|---|---|---|
| Is the COMMIT lemma true for the engine as written? | State and prove it in Lean against `GenericSimplex.lean`; then restate it for a 4-member instance | whether shares can ride on votes in all three architectures |
| Does B's base need an ordering core for cuts? | Write the base as a set-valued state machine and look for a pair of admissible items whose admission order matters, beyond conflicts and deadlines | whether the base can be leaderless (lattice agreement) |
| What does a joint decision really cost? | Run minidregg's existing joint-decision path among 4 participant domains on separate hosts, with one-time signatures stubbed at 952 B | replaces the 5.6 kB model figure with a measurement |
| How small can a useful base item be? | Enumerate what a relying party needs from the base for three workloads (a swap, a sealed-bid venue, a shared cell) | fixes the base's admission check |
| At what population corruption does recursion stop helping? | Extend `costs.py` §8 with accountability (majority samples plus evidence) and with term length against an adversary that corrupts a fixed number of named members per day | gives C an adversary model with numbers |
| Can an assembly rotate without resharing anything? | Design the rotation with construction A calendars only, and count what an outgoing member still owes | tests coupling 2 of `variables.md` |
| Does scoping make hiding easier or only different? | For one L18 venue, list what each of: a bidder, a venue operator, a base validator, an outside observer learns before and after the freeze, under A and under B | the claim "a layer that never receives a value cannot leak it" against a concrete case |

## 7. What I did not do

- No protocol in this file is specified to the level of messages. The cost figures are one model (`costs.py`) applied to three shapes; the constants for unsigned message size and the 13-messages-per-peer bound are the only inputs for agreement cost.
- I did not check B against Corda, Linera, client-side-validation systems or validiums, or C against Filecoin's hierarchical consensus, Polkadot or Cosmos; these are named from memory or from one search excerpt. Canton I know only through the landscape lane's section on it.
- The landscape lane (`../landscape/`) appeared late. I read the sections listed at the end of `limits.md` and folded in what changed a statement here; I did not reconcile every claim against its eleven files.
- I did not read King et al.'s tree construction, so "C makes that tree persistent" is a design wish, not a result.
- I did not open ember's dark-coordination paper or the hfhss notes; the clearing and anonymity rows rest on L18 and L24 and on the negatives-revisited lane's reading.
- minidregg's joint-decision files: I read the first 80 lines of `JointSimplexBinding.lean` and the declaration list of `JointDecisionRecovery.lean`, not the proofs or the receivers.
