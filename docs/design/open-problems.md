# pqois: three open research problems

2026-12-21. Design lane. Companion to `architecture-v2.md` (v2 below), which leaves exactly these three problems open. Each is stated as a research question, then: what the classical standard demands, what is known (literature and our own results), candidate approaches, and the first concrete experiment.

ember's read (2026-12-21), which frames the three:
- cross-instance atomicity is a protocol-level problem;
- membership without staking is a trust-infrastructure problem that may be fundamentally unsolvable as stated;
- the anonymity layer needs a fair post-quantum shuffle.

**The classical standard**, as used throughout: each agreeing set tolerates f < n/3 Byzantine members, with crash faults on top (n ≥ 3f + 2c + 1, quorum n − f − c); every member is counted; nothing is sampled; partial synchrony unless a sub-protocol says otherwise; no $DREGG stake.

**Tags** as in v2: `[READ x]` read in this lane at the place named; `[READ via X]` a sibling file or report says so and I did not reopen the source; `[WEB]` a page fetched in this lane; `[MEMORY]` recall, unchecked, to be read before anything rests on it; `[INFERRED]` my reasoning, checked by nobody.

**Local copies.** Papers are cited by their file in the paper library or by IACR ePrint number. Where neither copy was opened in this lane the tag says so.

---

## A. Atomic commit across 1/3-safe instances with aggregate certificates

### A.1 The question

Instances I₁, …, I_k, each a classical BFT set with its own roster, f_j and quorum q_j, each producing certificates that name their signers (a list, or a Dovetail aggregate; v2 §2.3). A transaction T changes one object in each of several instances. Call an instance *safe* in an execution if at most f_j of its members are Byzantine, and *unsafe* otherwise.

Find a protocol, with a stated set of deciding instances, that gives:

- **A1 Agreement.** No two safe participants apply different outcomes of T, and none applies two. (Corrected 2026-12-22: what an unsafe instance "applied" has no meaning.)
- **A2 Validity.** Commit is applied only if every participant locked its object for T.
- **A3 Termination.** After GST, if the deciding instances are live, every live participant applies an outcome within the deadline plus a bounded delay.
- **A4 Non-triviality.** If every participant locks before the deadline and nothing fails, the outcome is commit.
- **A5 Containment.** If a set U of instances is unsafe:
  - (i) a safe participant applies at most one outcome;
  - (ii) the parties who can lose anything are named in advance: those whose object, or whose promised object, is held by an instance in U, and everyone in T if all its arbiters are in U;
  - (iii) what each can lose *in T* is bounded by what they put into T (corrected: there is no such bound across steps; an unsafe instance with b corrupt members can sell one object in up to ⌊(n − b)/(κ − b)⌋ steps while b < κ, and in any number from b = κ on);
  - (iv) every violation of A1 leaves two contradictory receipts of some u ∈ U, checkable from descriptors alone. If they are of one roster they convict at least f_u + 1 of its members, and never an honest member. (Corrected: across a roster change this is open.)

**Status, 2026-12-22.** `atomic-commit.md` and `../../papers/atomic-commit/` answer the sub-questions below with a protocol, proofs on paper and an exhaustive small model. A-i: one arbiter suffices, and the participants can be the arbiters. A-ii: a chain of m arbiters needs one safe and all live, and s ≥ 2(m − l) + 1 is the exact trade-off. A-iii: a double lock is prevented exactly when the object is held jointly by two instances of which one is safe. Still open: machine-checked proofs, evidence across rosters, and the run of A.5 item 4.

Then three sub-questions:

- **A-i.** What is the smallest deciding set? Is one arbiter instance necessary, and can the participants themselves be it?
- **A-ii.** What is the strongest form of A1 when the arbiter is unsafe? With one arbiter there is none. Can several arbiters be composed so that one safe one suffices for agreement, and what does that cost in liveness?
- **A-iii.** Can an unsafe participant's double lock be prevented, or only contained? (A participant that issues two lock receipts for one object, to two lanes at two arbiters, harms whoever accepted the object.)

### A.2 What the classical standard demands

- Per-instance safety at f < n/3 with no probability; the deciding set must also be a classical instance, or a composition whose safety follows from its parts' classical safety.
- An abort at the deadline is a decision about an absence, so it needs consensus or a synchrony assumption `[READ via limits.md §2, D2 §1.6]`. Under partial synchrony some standing body must make it.
- Liveness after GST, with the crash budget of every instance involved.
- Accountability: since nothing is staked, the remedy is evidence plus exclusion, so (iv) is not optional.

### A.3 What is known

**Literature.**
- Two-phase commit blocks when the coordinator fails; three-phase commit removes blocking under synchrony; non-blocking atomic commit is at least as hard as consensus in the asynchronous model with crash failures (Gray; Skeen; Guerraoui 1995) `[MEMORY]`. So A3 forces a consensus-capable decider, which answers A-i's first half: yes, some deciding body is needed `[INFERRED from the MEMORY items and limits.md §2]`.
- Cross-chain swaps and deals: timelock protocols work under synchrony; under partial synchrony the parties need a shared log certifying commit or abort (Herlihy–Liskov–Shrira) `[READ via limits.md §2, SNIPPET there]`. Herlihy's 2018 swap protocol is the synchronous case `[MEMORY]`.
- Sharded ledgers: OmniLedger's Atomix is a "two-phase client-driven lock/unlock" protocol `[READ 2017-406, line 60]`; RapidChain, Chainspace's S-BAC and ByShard are later variants `[MEMORY; RapidChain is in the paper library, unread]`. All assume every shard is safe, which they make likely by sampling. Avarikioti et al. show sharding cannot scale against a fully adaptive adversary and, against an epoch-adaptive one, only with succinct proofs of each shard's state updates `[READ via limits.md §1]`.
- **Corrupted shards.** SpiralShard lets some shards have up to 2/3 malicious members and finalizes a shard's block only after "endorsement in sequence from all other shards within the same endorsement group"; with one honest shard per group, "no shard can have multiple conflicting forks being finalized" `[READ 2407.08651, §I]`. Its groups are drawn at random; the endorsement mechanism itself is not statistical `[INFERRED]`.
- **Composing trust.** Alpos, Cachin, Tackmann and Zanolini give static composition rules for symmetric and asymmetric quorum systems run by possibly disjoint sets, such that a protocol that runs on each runs on the composition `[READ 2107.11331, abstract]`. Amores-Sesar, Cachin, Kamp and Villacis: per-party trust adds tolerance only for depth-one tasks; for consensus every solvable failure pattern is solvable with one symmetric quorum system `[READ via limits.md §2]`. So the deciding set for T must have one quorum system, which may be a composite of the participants'.
- **Deployed shape.** Canton: a sequencer orders encrypted views, a mediator collects confirmations and issues the verdict (two-phase commit), stakeholders validate `[READ via architectures.md §2]`.
- **Grassroots.** Shapiro's grassroots atomic transactions and Lewis-Pye–Shapiro's volition-guarded transactions (a swap guarded by both parties, a payment by the payer) specify k-party atomic steps among people's machines; they leave Byzantine behaviour largely open `[READ 2604.25596 abstract; READ via limits.md §2 for the grassroots-transactions paper]`.

**Our results.**
- The arbiter protocol (found, lock, resolve, apply) and its costs with lists and aggregates `[READ via aggregation.md §5.4]`: atomic if R and every participant are safe; an unsafe participant can double-spend its own object and leaves two certificates convicting f_j + 1; an unsafe R can tell participants different outcomes and two certificates convict f_R + 1.
- One proof over the heads an arbiter block cites: 119 kB and 62 ms in place of 5.1 MB of lists for 100 heads of 31-member instances `[RAN via aggregation.md §5.4]`.
- The participant side of joint decisions in minidregg, with "the last required domain keeps its abort until the others are ready" `[READ via limits.md §2]`.
- Sealed delivery to the outcome: payloads sealed to R's commit atom open only on commit; the fail branch's key is erased `[READ via participant-trust.md §4.6]`.

### A.4 Candidate approaches

`[INFERRED throughout]`

1. **One arbiter (the baseline).** As above. Agreement rests on R alone.
2. **Arbiters in sequence (endorsement chains, without sampling).** The founding record names arbiters R₁, …, R_m in order. R₁ decides the outcome, including fail at the deadline. Each R_i (i > 1) endorses exactly one outcome, on receipts for it from *all* of R₁, …, R_{i−1}, and never endorses a second. The outcome is final when all m receipts agree, and each participant checks all m. (Corrected 2026-12-22: checking only the last arbiter lets R_m alone break agreement.)
   - Agreement: if any R_i is safe, it endorses one certificate, and every later arbiter can only endorse what it endorsed; earlier arbiters' equivocations stop at it. So two final outcomes need every R_i unsafe. This holds however badly the other arbiters fail, because an endorsement must carry its predecessor's certificate.
   - Cost: m decisions in sequence, and liveness needs every R_i live. Safety goes from "R safe" to "one of m safe"; liveness goes from "R live" to "all m live".
   - It is SpiralShard's endorsement with the group named by the parties, and it answers A-ii with a trade the parties choose.
3. **The participants as the decider.** A composite quorum system: a quorum is q_j members of every participant instance. Alpos et al.'s rules say when it supports consensus. One Dovetail aggregate certifies such a composite quorum in one proof `[READ via aggregation.md §5.4]`. Costs: one agreement among the union of the participants' validators per transaction, which is the price B's base was meant to avoid; good for repeated dealings between the same instances.
4. **A participant as the decider.** Two-phase commit with one participant instance as coordinator, which moves last and holds the timeout. Agreement rests on that instance.
5. **Joint holding, for A-iii.** (Corrected 2026-12-22: this item proposed that a second instance endorse each lock. That is not enough. The unsafe instance lets one step commit and then locks the object's next version for another buyer.) A second instance, fixed by the object's identifier, runs the object's state machine too, and every statement about the object counts only with a receipt from both. A double sale then needs both unsafe. Such an object cannot use the cooperative exit. Without it, A-iii has containment only: an issuer-witnessed asset, a home's conservation rule, or the receiver's acceptance policy (participant-trust.md §5.2).

### A.5 The first experiment

**An exhaustive check of the composition over abstract instances, then one concrete run.** `[Items 1 to 3 are done: atomic-commit.md §6. Item 4 is not.]`

1. Model each instance as an abstract certifying log, the same abstraction as the consensus locales in the release paper: a safe instance certifies at most one statement per slot; an unsafe one may certify any set of statements; each certificate names a signer set, and two conflicting certificates name an intersection of at least f + 1 members of an unsafe instance.
2. Model the protocols of A.4 items 1, 2 (m = 2) and 3 as transition systems over these logs, with a deadline and an adversary that controls the network before GST and every member of the unsafe instances.
3. Enumerate, for k = 2 participants and one or two arbiters, every assignment of {safe, unsafe} to the instances and every schedule up to a bound, in a small explicit-state checker (Python, or TLA+ with TLC). Check A1–A5 and record, per assignment, which property fails, who is harmed, and whether the evidence produced names only members of unsafe instances.
4. Then run the baseline once in the pqtr-tske Tendermint harness with three instances of n = 4 (two participants, one arbiter), first with f = 1 each, then with two Byzantine members in the arbiter, and check that the harness's evidence matches the model's prediction.

What it decides: whether the endorsement chain's agreement claim survives every schedule; the exact containment statement to prove; and whether the abstract model is faithful enough to state the theorem in the same locales as the release proof.

---

## B. Membership without staking

### B.1 The question, split in two

ember's read is that this may be unsolvable as stated. The first job is to separate the part that is impossible from the parts that are not.

**B-global (impossible as stated).** *Is there a membership rule for an open validator set that keeps the Byzantine share below 1/3 against an adversary who can create identities freely, with no scarce resource and no authority?* No: Douceur (B.3). Every escape names a scarce resource or an authority, and the incumbents of a set are an authority.

**B-pool (open).** *For a single instance with its own admission rule, and for a resource X that is not $DREGG stake, what bound on the Byzantine share of the roster can be shown, against an adversary with a budget in X, over a stated time, and what does the rule cost honest newcomers?*

**B-relying-party (open).** *Given instances with different admission rules, what can a relying party conclude by combining them, and what does it need to know about each rule?* In particular: does requiring an AND over instances whose rules rest on different resources (operator vetting, personhood, vouching, a bond in another asset) give a guarantee that fails only when every resource fails, and how should independence between them be measured?

A conjecture that would organize the design: **permissionless founding, permissioned joining.** Anyone may found an instance at no cost and offer it to relying parties; joining an existing instance is that instance's decision; there is no third option. `[INFERRED]`

### B.2 What the classical standard demands

- Each instance's roster is known to its protocol (n is fixed between reconfigurations). That is what lets a classical protocol run at all under partial synchrony (B.3, Lewis-Pye–Roughgarden).
- A reconfiguration is a decision of the instance: votes against a committed roster, configuration identity in every signed message, a joiner counted only once it holds state, bounded change per step `[READ via limits.md §3]`.
- Old rosters must not be able to sign an alternative history after leaving: forward-secure keys or anchoring `[READ via limits.md §3]`.
- f < n/3 is a statement about the roster's members. Without a Sybil-free roster it is a statement about seats, and the relying party must believe it about people or operators.

### B.3 What is impossible

1. **Douceur (2002).** Without a logically centralized authority, Sybil attacks are always possible "except under extreme and unrealistic assumptions of resource parity and coordination among entities" `[WEB microsoft.com/en-us/research/publication/the-sybil-attack, abstract as summarized by a search; paper not opened]`. This settles B-global.
2. **Lewis-Pye and Roughgarden, *Permissionless Consensus*.** A hierarchy (fully permissionless, dynamically available, quasi-permissionless) by how much a protocol knows about current participation. In the fully permissionless synchronous setting every deterministic Byzantine agreement protocol has a non-terminating execution, even with Byzantine players severely restricted; in the dynamically available setting under partial synchrony no protocol solves Byzantine agreement with high probability, even with no Byzantine players; in the quasi-permissionless setting, with a bound on the Byzantine share of the resource, a deterministic protocol does solve state machine replication; and proof-of-stake replication using only time-malleable primitives is open to long-range attacks `[WEB arXiv 2304.14701 abstract, summarized by the fetch tool]`. Their framework assumes a resource throughout. What it says for pqois `[INFERRED]`: a classical instance must at least know its roster (it is quasi-permissionless or permissioned), and history rewriting by former members needs something beyond signatures, such as forward-secure keys with erasure.
3. **Social-graph defences have a floor.** For defences based on the mixing time of a social graph, SybilLimit proves "a lower bound of Ω(1) on the number of sybil nodes accepted per attack edge", and SybilLimit itself accepts O(log n) per attack edge `[READ 2008 SybilLimit, lines 100–106 and §8]`. So vouching bounds Sybils by the number of honest people who vouched for the adversary; it never removes them. The 2013 SoK finds a universal defence for community-structured graphs open and argues for "securely white-listing a local region of the graph" instead `[READ 2013 SoK, abstract and §C]`.
4. **Reputation.** Cheng and Friedman (2005) show that symmetric reputation functions are not Sybil-proof `[MEMORY; cited by the 2013 SoK and by Anduin 2611.05586, neither of which I read for this result]`.
5. **Per-party trust does not help consensus.** Asymmetric trust adds tolerance only for depth-one tasks such as consistent broadcast `[READ via limits.md §2]`. Letting each party choose whom to believe does not dissolve the membership question for a set that must agree.
6. **Nothing to take.** Without stake, deterrence is exclusion, loss of future income, reputation, contract and law (limits.md §9). For release, whoever can decrypt can be paid, and early decryption by a coalition at the threshold leaves no evidence `[READ via limits.md §7, §9]`. This is not a theorem about membership; it is why membership has to carry the weight that slashing carries elsewhere.

### B.4 What is achievable

`[INFERRED unless tagged]`

- **Per instance, any rule.** An instance's guarantee is conditional: "safe if at most f of these n seats are Byzantine". The admission rule is the instance's evidence for that premise. Families: a named operator list amended by the incumbents (Constitutional Consensus); personhood; vouching with budgets and liability; a bond in another asset; a non-refundable admission fee plus a service record; work `[READ via landscape 01-sybil-membership.md §0]`. Each prices a different resource and needs a legal read where money is involved (questions.md Q4).
- **Per relying party, a local judgement.** A relying party credits instances by their descriptors, the way the SoK's local white-listing credits a region of a graph. Its guarantee is exactly as good as its own judgement of each instance's rule, and it never needs a global count.
- **AND over different bases.** A policy that requires attestations or releases from two instances whose rosters rest on different resources fails only if both rosters are captured. This is the non-sampled form of committees.md §2.4 item 5. It needs a measure of independence: declared failure domains (operator, jurisdiction, model family), attested by someone (participant-trust.md §6.1, §9).
- **Exit.** A relying party who stops crediting an instance re-homes its objects, if the objects' rule policies include an exit clause and the holder has its receipts (participant-trust.md §4.8).
- **Openness in founding.** A newcomer who is admitted nowhere can found an instance and offer it. Whether anyone credits it is the newcomer's problem to solve in the world, which is where Sybil resistance has always actually come from.

### B.5 Candidate approaches to B-pool and B-relying-party

`[INFERRED]`

1. **Incumbent amendment with structure.** Constitutional Consensus's supermajority amendment, plus three rules: a cap on admissions per epoch (churn), a cap on seats per declared failure domain, and a probation period during which a new member votes but does not count toward the f + 1 intersection that convicts. The question is how long a patient infiltrator takes to reach n/3 as a function of these caps and of the incumbents' rate of detecting it.
2. **Vouching with budgets and liability.** A member can vouch for a bounded number of newcomers per epoch and loses its seat if a vouchee is convicted. Sybils per attack edge are then bounded by the vouch budget, which turns SybilLimit's Ω(1) floor into a design parameter.
3. **Institutions as one pool.** A legacy registry (one seat per verified resident or per licensed operator) as the admission rule of one instance, used in AND with an instance of another kind; never as the only base.
4. **Fee plus service record.** A sunk admission fee in any asset plus a record of attested service, with weight vesting over time; distinct from stake because nothing remains to lose, which is also its weakness.
5. **Work.** Hash-based work is the one open resource that is post-quantum as deployed `[READ via landscape 01 §0 item 4]`; it needs a reward stream, which has always been a native coin.

### B.6 The first experiment

**A capture-time model for an incumbent-amendment instance, and the same model for an AND of two instances with different bases.** `[INFERRED design]`

1. Write one instance's membership rule (A.5's style: a transition system) with incumbent amendment at quorum q, an admission cap of a per epoch, a domain cap d, probation p epochs, vouch budget b, and a detection probability δ per infiltrator per epoch (detected infiltrators are removed with their vouchers).
2. Adversary: a budget of identities that look honest until it chooses to act, a number of attack edges (honest members willing to vouch for it), and patience.
3. Compute, by exact Markov-chain calculation where possible and simulation otherwise, the distribution of the time until the adversary holds n/3 seats, at n = 31 and 100, over a grid of (a, d, p, b, δ). Report also the time an honest newcomer waits.
4. Repeat for a relying party that requires two instances with independent adversary budgets, and with correlated budgets (an operator present in both), to see how much the AND buys as correlation grows.

What it decides: whether any setting gives capture times long compared with an instance's expected life at a waiting time newcomers would accept; which cap matters most; and how much independence of bases is worth. A negative here tests a crude version and should be read as a statement about this rule, not about the problem.

---

## C. A fair post-quantum shuffle

### C.1 The question

M senders each submit one item of L bytes (an admission key, a sealed cell) to an instance of n servers with at most t Byzantine. The protocol outputs the items in an order π. Find a protocol with:

- **S1 Privacy.** Any coalition of at most t servers, together with any set of senders, learns nothing about π restricted to honest senders beyond what the output itself reveals.
- **S2 Fairness of the permutation.** π is uniform, and no coalition of at most t servers or senders can bias it.
- **S3 No selective failure.** Whether an honest sender's item appears in the output, and whether the run completes, does not depend on which honest sender it is. Guaranteed output delivery gives this. ("Whoever can make one client's item fail, alone and unobserved, can deanonymise it" `[READ via limits.md §7, L24 §5.1]`.)
- **S4 Correctness.** The output is a permutation of the valid inputs. Either anyone can check it, or it follows from at most t servers misbehaving.
- **S5 Post-quantum** in every assumption.
- **S6 Cost.** Per server, work and bandwidth O(M·L) up to polylog factors, and few rounds, at n = 100, t = 33, M = 4,096, L = 32 B to 1.5 kB.
- **S7 Input validity.** A malformed submission is rejected or harmless, and rejecting it reveals nothing about other senders.

"Fair" is used here in two senses that the literature separates: an unbiased permutation (S2, the sense of mental-poker shuffles `[MEMORY: Shamir–Rivest–Adleman 1979; Barnett–Smart 2003]`), and nobody singled out (S3). Intersection across rounds is outside the question; no paper surveyed defends against it `[READ via L24 §2.2 item 5]`.

### C.2 What the classical standard demands

- t = f < n/3 among the instance's servers, all counted. No sampled hop set.
- S3 by guaranteed output delivery, not by abort-and-retry: retries are linkable `[READ via L24 §2.2 item 4]`.
- Ideally partial synchrony; a synchronous sub-protocol is acceptable if its synchrony assumption is stated and its failure is visible and attributable.
- An adaptive adversary within f, if the shuffle is to hold keys that outlive one epoch.

### C.3 What is known

**Verifiable shuffles in the discrete-log world (the line ember remembers).**
- Chaum's mix (1981): layered decryption, one honest mix suffices for unlinkability `[READ via Karuta 2026/3154 §1.3]`.
- Neff (CCS 2001), Furukawa–Sako (CRYPTO 2001): verifiable shuffles; Neff's argument proves that two lists of committed values are permutations by comparing ∏(mᵢ − ρ) at a random ρ `[READ via Karuta §1.2–1.3]`.
- Wikström (2009), Terelius–Wikström (2010): commitment-consistent proofs of a shuffle, implemented in Verificatum and used in Estonia `[READ via Karuta §1.3]`.
- Bayer–Groth (EUROCRYPT 2012): sublinear-size arguments of a shuffle, implemented in the Swiss Post system `[READ via Karuta §1.3]`. A machine-checked Bayer–Groth exists (ePrint 2025/461, in the paper library, not opened).
- All of these rest on discrete logarithms `[MEMORY for the assumptions]`.

**Post-quantum verifiable shuffles.**
- Costa, Martínez, Morillo (FC 2019): Bayer–Groth on lattices; implemented by Farzaliyev et al. at about 14 MB of proof per voter `[READ via Karuta §1.3]`.
- Aranha, Baum, Gjøsteen, Silde, Tunge (CT-RSA 2021): Neff's approach on lattices; used by Aranha et al. (CCS 2023) and Hough et al. (CiC 2025) for re-encryption mix-nets with threshold decryption by noise flooding `[READ via Karuta §1.2–1.3]`.
- That shuffle argument is unsound: Neff's identity needs a unique factorization domain, which lattice rings are not, and Bootle, Lyubashevsky, Merino-Gallardo (PKC 2025) show a malicious server can manipulate ciphertexts and still pass `[READ Karuta §1.2]`. They return to a decryption mix-net instead.
- **Karuta** (ePrint 2026/3154): a lattice re-encryption mix-net without noise flooding; threshold decryption by honest-majority MPC modulus conversion with a joint proof of short preimage (1.6 kB per ballot); a corrected shuffle proof on LNP (23.0 kB per ballot); 153 kB of ciphertexts and proofs per ballot with four mix servers and four trustees; shuffling and proving 0.13 s per ballot per mix server; 1,000 ballots in 22 minutes on one core. Correctness and verifiability need no honest party; "Vote privacy requires one honest mix server and an honest majority of trustees" `[READ 2026/3154, abstract, §1.1, §2 trust assumptions]`.
- A lattice verifiable mix-net with under 3 kB of ciphertext per layer and about 110 kB of proof per user per server with four servers (ePrint 2025/658) `[READ via L24 §2.1]`.
- Outfox: a post-quantum layered packet format (ML-KEM-768), 1,088 B per layer, 244 µs per hop `[READ via L24 §2.1]`.

**Secret-shared shuffles (information-theoretic, so post-quantum without further assumptions).**
- AsynchroMix's switching network: n servers, t < n/3, asynchronous, robust online; M·log²M multiplications and log²M rounds (144 at M = 4,096); at n = 100, 4,096 items of 32 B in about 2 minutes `[READ via L24 §2.1]`.
- RPM: t < n/2, robust at t < n/3, O(M²) local work; DumboMix: t < n/3, asynchronous, robust, O(M²) local, not post-quantum as built; Blinder: t < n/4 `[READ via L24 §2.1]`.
- **SLIDE** (arXiv 2608.27129): uniform shuffles of Shamir-shared data with guaranteed output delivery and O(nml) online communication in O(n) rounds, via a "permute-in-turn" structure (each party applies its own secret permutation) and a shuffle correlation prepared offline; malicious t < n/2 for the base protocols, "unconditional security against static adversaries"; secure pairwise channels and broadcast assumed `[READ 2608.27129, abstract, contributions, §3.2]`. It is the closest published match to S1–S5 at the classical standard; its gaps are O(n) online rounds, a static adversary, synchrony, and offline cost `[INFERRED]`.
- Gyges: four servers, one corruption, a silent shuffle with guaranteed output `[READ 2025 Gyges, abstract]`.
- A 2025 survey compares 26 secure shufflers under unified definitions `[READ arXiv 2507.01487, abstract only]`.

**Limits.**
- Anonymity trilemma: strong anonymity against a global observer, low latency overhead and low bandwidth overhead, any two `[READ via limits.md §7, SNIPPET there]`.
- Every DPF-style anonymous write system makes each server expand each write over all slots; a server that can invalidate one client's write unobserved is a deanonymization oracle (Spectrum appendix A; Clarion's k-server version broken in ePrint 2023/1794) `[READ via L24 §2.2]`.
- L24's gap statement: no published shuffle is "at once post-quantum, linear in M·L, constant-round, robust, and secure against a third of 100 servers" `[READ via L24 §0.4]`. SLIDE (August 2026, after L24's survey) narrows it to the rounds and the adversary model `[INFERRED]`.

**Our results.** L24's admission-key design (one-time hash keys shuffled once per epoch, off the hot path; a cell admitted with a one-time signature under an unspent shuffled key) `[READ via L24 §0.3]`; ticketed lanes, which make inclusion and non-inclusion indistinguishable to the keys' holders after the fact (TK); function release, which makes the venue's output reveal only a price (FR). The any-trust chains of 26–69 sampled hops are withdrawn (`retired-sampling.md`).

### C.4 Candidate approaches

`[INFERRED]`

1. **Shamir shuffle among the widest instance's validators.** SLIDE or the switching network, run once per epoch on admission keys (M in the thousands, L = 32 B), where minutes of latency do not matter. Meets S1, S2, S3, S5 at t < n/3; S4 by the f < n/3 premise; S7 by a fully linear validity proof dealt with each submission, as function release already does `[READ via FR §0, found item 1]`. Open: adaptive security, partial synchrony, and the offline cost at n = 100.
2. **Sender-chosen chains of instances.** A sender routes its item through instances I₁, …, I_h it names (construction A's policy language over mix authorities). Each instance runs a threshold shuffle of its batch; unlinkability needs one instance in the chain to be safe. This is an any-trust chain whose hops are classical instances, chosen by the sender rather than sampled. Liveness needs every instance live.
3. **Lattice re-encryption mix-net with the validators as mix servers** (Karuta's shape). Publicly verifiable (S4 for outsiders), privacy with one honest mixer of n; but n sequential hops, threshold decryption at honest majority, and per-item proofs of tens of kB. A fit for a slow, public, auditable mint; not for per-transaction anonymity.
4. **Packed sharing across the validator set.** Pack several items per sharing to divide the online cost, as PK packs keys; privacy falls by the packing width, as it does for keys `[READ via architecture-v2.md §2.5]`.
5. **Shuffle less.** Make most anonymity come from things that need no shuffle per transaction: admission keys (shuffled once per epoch), uniform cells, tickets, function release. The per-transaction shuffle is then needed only for network-origin anonymity, which the trilemma prices anyway.

### C.5 The first experiment

**A Shamir shuffle of one epoch's admission keys, at n = 100, t = 33, in a single-process simulator, with three adversarial tests.** `[INFERRED design]`

1. Implement SLIDE's permute-in-turn protocol with guaranteed output delivery over GF(p), p > n, in the shape of the function-release Rust simulator: actual message counts, every party's work, private delivery and broadcast ideal.
2. Measure, for M = 1,024, 4,096 and 16,384 keys of 32 B: offline and online bytes per validator, rounds, and single-core time; compare with AsynchroMix's 2 minutes for 4,096 at n = 100.
3. Tests:
   - *Uniformity, exactly*: at n = 4, t = 1, M = 3, enumerate the honest parties' randomness and check that π is uniform conditioned on the corrupt party's view.
   - *Selective failure*: t corrupt validators try to remove one chosen honest key (send wrong shares, withhold, equivocate); the test passes if the output contains every valid input or the run fails in a way that does not depend on the target.
   - *Validity*: a sender deals an inconsistent sharing; it is rejected and the rejection reveals nothing about others.
4. Record what the static-adversary and synchrony assumptions cost, by listing each step that would leak under adaptive corruption or late delivery.

What it decides: whether the once-per-epoch key mint is affordable at the classical standard today, and which of the three gaps (rounds, adaptivity, synchrony) is the one to work on.

---

## D. How the three meet

`[INFERRED]`
- (a) and (b) meet at the arbiter: the instance everyone accepts for cross-instance steps is the instance whose membership most relying parties credit, so the widest arbiter is where B-relying-party matters most.
- (b) and (c) meet at the mint: admission keys shuffled by an instance give an anonymity set as large as the set of parties who credit that instance.
- (a) and (c) meet at sealed delivery: a step whose payload is sealed to the arbiter's commit atom hides content; who took part is hidden only if the participants' submissions were themselves shuffled.

---

## (d) Signature-free agreement with crash faults on top (added 2026-12-21)

Stated in full in `core-v3.md` §2. Find a deterministic, partially synchronous SMR protocol over pairwise-authenticated channels only, at n ≥ 3f + 2c + 1. It must tolerate f Byzantine and c permanently crashed processes (a crash may cut a broadcast short), decide in 3δ in the good case (optimal for n ≤ 5f + 3c − 2), have views of bounded length, and keep O(1) or O(n) persistent words. Its decision must be a local event that a ratify step can compose over.
- **Known:** the c = 0 cases (Forget-IT, UAC, 1/3-VA, Floor-IT); signed hybrid protocols (Hydrangea, Orcaella, Hydrozoan); and UpRight's MAC-based system at n = 2u + r + 1, which has no IT-model proof.
- **Found here:** UAC's exclusion rule needs q > 2n/3, which forces n ≥ 3(f + c) + 1. Forget-IT's absence inference survives with one correct member to spare. Totality under permanent crashes has to be re-proved step by step.
- **First experiment:** state the protocol in Lean over abstract thresholds with named intersection and totality hypotheses, then instantiate it at 3f + 1 and at 3f + 2c + 1 (core-v3 §2.4 item 2).
- **Fallback until then:** count crashes as Byzantine. That costs c more members for the same budget, or ⌈c/3⌉ fewer silent members tolerated at the same n.
