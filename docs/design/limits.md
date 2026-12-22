# pqois limits ledger

2026-12-21. Design lane. Nothing here is built or proved. Companion files: `variables.md`, `architectures.md`, `questions.md`, `scripts/costs.py` with `scripts/costs.out`.

## The brief, in ember's words

> "considering all the concepts as ... concepts, that can be decompiled into their actual physical/mathematical limits, and see what we can't do towards some scale-free mesh of joining and leaving flexibly"
>
> "we can talk that through if you like, making some back and forths"
>
> "deeply subquadratic ... the human brain pulls it off somehow"
>
> "every piece needs to be considered a variable as we continue doing more design & analysis."

The long-run aim ember named is to dissolve why chains are expensive. One constraint is fixed: no design stakes the $DREGG token.

This file takes each function a chain performs and writes down the bound, the model the bound holds in, and what gets out from under it. A bound is only as wide as its model, so the model column matters more than the bound column.

## Tags

- `[READ src, extent]`: I read it in this lane; the extent says how much.
- `[READ via X]`: a lane report or sub-lane note that I read says so, with its own READ tag; I did not open the paper. X names the note (D1, D2, E, F, C = the files in `../prior-art/`; L12, L13, L14, L16, L18, L19, L24 = the consensus-release lane reports; NR = the negatives-revisited report; TA = the transcript audit); LS-nn = file nn of the landscape lane in `../landscape/`, which appeared while I was writing and of which I read only the sections named).
- `[SNIPPET]`: a search-result excerpt fetched in this lane, nothing more.
- `[RAN]`: `scripts/costs.py`, output in `scripts/costs.out`.
- `[INFERRED]`: my reasoning. `[MEMORY]` means it rests on a paper I did not open in this lane; treat it as a pointer to check.

The audit of the earlier lanes found that several sub-lane reads were partial (D1's successor papers at 10–15%, D2's Pastro at abstract level). Where I rely on one of those I say so.

---

## 0. Six ways out of a bound

Every escape in the tables below is one of these. They are listed once so the tables can name them by letter.

| | Way out | What it costs |
|---|---|---|
| W | **Weaker problem.** Ask for less: uniqueness instead of order, comparable cuts instead of a sequence, eventual instead of immediate. | Some applications need the stronger thing. |
| M | **Stronger model.** Assume more: synchrony, synchronized clocks, a PKI, erasures, a static or slow adversary. | The guarantee is void when the assumption is. |
| P | **Probabilistic guarantee.** Accept failure probability 2⁻λ, usually by sampling. | Needs unpredictable sampling; fails against an adversary that corrupts after seeing the sample. |
| S | **Scoping.** Make the set of parties that must agree, hold, or execute smaller than "everyone". | Guarantees hold per scope; atomicity across scopes is a separate job. |
| E | **Evidence instead of prevention (accountability).** Let the bad thing be possible and make it provable and costly. | Needs transferable evidence, a judge, and something to take from the culprit. |
| T | **Batching and time-shifting: moving work off the critical path.** Pay an n² term once per epoch or per batch instead of per item. | Latency for the batched thing; a burst cost. |

---

## 1. Ordering (total order of transactions)

| Bound | Model it holds in | Source | Ways out |
|---|---|---|---|
| No deterministic protocol solves consensus with one crash fault. | Asynchronous, deterministic. | FLP 1985 `[MEMORY]` | M: partial synchrony. P: a common coin (the release layer can supply one, §11). W: lattice agreement and broadcast are solvable asynchronously (§2). |
| Byzantine consensus needs n ≥ 3f+1. | Partial synchrony; also asynchrony; holds with signatures. | DLS 1988 `[MEMORY]`; used as the standing assumption in every protocol table in E §1 `[READ via E]` | M: synchrony with signatures gives f < n/2 `[MEMORY]`. E: keep 3f+1 for prevention and add evidence for what happens above f (§9). W: tunable supermajority σ = (n+f)/2n gives "safety with any f < n and liveness if f < n/3" `[READ via D1 §2.1, Constitutional Consensus §2]`. |
| Good-case commit latency without signatures: 3δ at n ≥ 3f+1, 2δ at n ≥ 5f+1. For n/4 < f < n/3, a view agreement with prepare delay δ must sometimes prepare two values. | Eventual synchrony, authenticated channels. | arXiv 2609.32985 Table 1, Thm C.10 `[READ via E §1–2]` | M: signatures remove the two-value case and shorten timeouts (a crashed leader costs 6–7Δ unsigned against about 3Δ signed `[READ via E]`). Synchronized clocks let a deadline do part of the agreement (Cadence family). |
| Any deterministic Byzantine agreement sends Ω(f²) messages. | Synchronous, deterministic, even against a static adversary; holds with signatures. | Dolev–Reischuk 1982 Thm 1, 2 `[READ via L14 §2]` | P, below. S: run it among fewer parties. T: one agreement per block covers every item in the block. |
| Any Byzantine agreement, randomized or not, sends Ω(f²) messages in expectation. | Strongly adaptive adversary that can remove a message after seeing it ("after-the-fact removal"); holds with any setup, proof of work, random oracles, and for omission faults only. | Abraham et al. PODC 2019, Thm 1.1 `[SNIPPET arXiv 1805.03391; READ via L14 §2]` | M: rule out after-the-fact removal (erasures plus secret self-selection). This bound is the reason every subquadratic protocol assumes something about adaptivity. |
| Õ(√n) bits per processor suffice against an adaptive adversary. | Synchronous, rushing, private channels, memory erasures, no other cryptography, 1/3 − ε corrupt, succeeds with high probability, polylog rounds. The tree of committees survives adaptive corruption because what is elected is secret-shared random arrays that are re-shared upward and erased below. | King–Saia 2010 `[READ arXiv 1002.4561 abstract and §1–1.1, about 75 of 923 lines; the erasure and re-sharing mechanism READ via LS-02 §3]` | This is an upper bound: the constructive side of P. Unconditionally post-quantum given post-quantum private channels. Never deployed; polylog factors as high as log⁹ n `[READ via LS-02 §0]`. |
| polylog(n) bits per party suffice. | Static adversary, β < 1/3, PKI, and a "succinctly reconstructed distributed signature": from one-way functions with a trusted PKI, or from collision-resistant hashing plus SNARKs with a bare PKI. Built on a polylog-degree tree of polylog-size committees whose root committee is 2/3 honest and reaches almost all parties. | Boyle–Cohen–Goel, Thm 1.1, 1.3, 1.4 `[READ arXiv 2002.02516 §1.1–1.2, about 200 of 4,044 lines]` | The tree of small committees is the skeleton of architecture C. Both instantiations are hash-based in principle; nobody has sized one. |
| With only public setup (a common reference string), no single-round protocol goes from almost-everywhere to everywhere agreement with o(n) messages per party. | CRS model. | Boyle–Cohen–Goel Thm 1.5 `[READ, same extent]` | M: a PKI (registered keys) is necessary for the cheap last step. A chain has one. |
| With only a public random string and public channels, a synchronous broadcast protocol whose honest parties send at most (εt)² messages succeeds with probability at most 1/2 + 8ε. In partial synchrony with a plain reference string, authenticated channels and signatures that cannot be compressed, agreement needs Ω(n·t) transmissions even in fault-free synchronous runs. | Ordinary adaptive adversary (no message removal), erasures allowed. | Ducros–Loss–Rambaud, eprint 2026/479, Thm 1, 13 `[READ via LS-02 §2]` | The landscape lane's reading, which I adopt: "a design whose only tools are hashes, MACs and ordinary signatures … cannot be subquadratic. Subquadratic needs at least one of: private per-node setup used for secret self-selection, private channels plus erasures, succinct proofs that compress a set of signatures, a static adversary, or giving up agreement or termination for a small fraction of honest nodes." |
| The tree-of-committees protocol that the polylog results stand on had an incomplete analysis for nineteen years, repaired in 2025. | Static, full information. | eprint 2025/1016 `[READ via LS-02 §0, §3]` | A warning about how much weight the tree can bear, not a bound. |
| Sampled-voting protocols (Avalanche's Snow family) use O(k) messages per node per round, but the published proofs give fast termination only against O(√n) Byzantine nodes, and the consistency proof assumes f < n/5 and a static adversary. | — | `[READ via LS-02 §0]` | Suitable for soft state (V-K10), not for finality. |
| A sharded ledger cannot scale under a fully adaptive adversary; under an epoch-adaptive one it scales to m shards with n = c₀·m·log m, and "only if the sharded ledgers create succinct proofs of the valid state updates at every epoch". | Sharding. | Avarikioti–Kokoris-Kogias–Wattenhofer, arXiv 1910.10434 `[READ via LS-10 §1.3, abstract-level]` | Applies to any design that splits state among small groups drawn from one population (architecture C-mesh). |
| In deployment nobody runs a subquadratic protocol with every validator counted; at 100 to 1,000 known validators nothing in the literature beats all-to-all with small unsigned messages. | — | LS-02 §0, that lane's conclusion `[READ via LS-02]` | So sparse designs earn their place above several thousand participants, or for reasons other than agreement cost: locality of joining and leaving, and scoping of who sees and executes what. |
| Generic Simplex with 1/3-VA sends at most 13·n·(n−1) messages per view. | As that protocol. | 2609.32985 Thm C.9 `[READ via E]` | 128,700 messages at n = 100, 1.3·10⁷ at n = 1,000 `[RAN §2]`. |
| Fair ordering by receive time cannot be defined consistently (preference cycles); the batch version needs n > 4f. | Byzantine, asynchronous. | Kelkar et al. `[MEMORY]` | W: hide content until the order is fixed, so that order carries no content-dependent advantage. This is what sealing is for. |
| In DAG protocols, short-term inclusion and hiding conflict with optimistic responsiveness. | Uncertified DAGs. | Garimidi–Neu–Resnick, as quoted in Cadence and the Anza paper `[READ via E §4.1]` | M: slot deadlines with synchronized clocks. |
| Latency floor: one network delay per protocol step; an antipodal fibre path is about 100 ms one way. | Physics. | `[INFERRED]` | S: agreement among nearby parties is faster. Nothing else. |

What this section of the ledger says `[INFERRED]`: n² per decision is the price of deterministic agreement among all n against an adversary that can react to who speaks. There are exactly three ways to pay less: agree among fewer parties (S), accept a probability and restrict adaptivity (P+M), or amortize one agreement over many items (T). A chain already does T. The designs in `architectures.md` differ in how much S and P they add.

## 2. Agreement on state (what needs agreement at all)

| Bound | Model | Source | Ways out |
|---|---|---|---|
| Asset transfer with one owner per account has consensus number 1. With k owners it has consensus number exactly k. | Shared memory, crash faults, wait-free. | Guerraoui et al. PODC 2019, Thm 1, 2 `[READ via D2 §1.1]` | S: an object with one sequential writer needs no consensus, only a rule of one message per (object, sequence number). |
| A set of transactions can run without coordination and stay inside an invariant iff it is invariant-confluent. Decrement under a floor, choosing a specific unique value, and sequential ids are not. | Replicas that merge; honest servers; partitions. Not a Byzantine result. | Bailis et al. VLDB 2015, Thm 1, Table 2 `[READ via D2 §1.2]` | S: give each non-confluent operation one writer (that is the previous row). W: escrow: split a floor into per-party budgets (Stingray: certified decrements cannot exceed the balance, Thm 4.10 `[READ via TA findings-D §6]`). |
| Proving a negative about shared state (not revoked, not spent, never opened) has consensus number equal to the number of provers. An anonymous spender has consensus number equal to the anonymity set. | Shared memory, crash faults. | Frey–Gestin–Raynal DISC 2023, Cor. 9, 14 `[READ via D2 §1.4]` | None that removes it. It decides *which* operations must reach a sequencing point: revocation, nullifiers, expiry, timeouts. |
| A k-owner object needs consensus among the owners, and the wider system must still enforce one message per (account, sequence number) so that a failed owner group cannot double spend. | Byzantine, message passing. | Guerraoui et al. §6 `[READ via D2 §1.1]` | S: the owners' consensus can be anything they choose ("a phone call"), provided the output is notarized by a replica quorum; consensus is needed only when there is a real overspend attempt. Assumes owners trust each other. CryptoConcurrency Thm 1 `[READ via D2 §1.3]` |
| Asymmetric (per-party) trust assumptions add tolerated failure patterns only for tasks of "depth one", such as consistent broadcast. For reliable broadcast and consensus, every solvable failure pattern is already solvable with one symmetric quorum system. | Asynchronous, unauthenticated, Byzantine. | Amores-Sesar, Cachin, Kamp, Villacis 2026 `[READ arXiv 2607.04887 abstract and §1, 150 of 855 lines]` | A sharp line `[INFERRED]`: letting each party choose its own witnesses is worth something for uniqueness (consensus number 1 work) and nothing for ordering among a group. A group that needs consensus needs one shared quorum system. |
| A single state root over everything does not require a total order of transactions. It requires agreement on a sequence of comparable cuts, which is lattice agreement and is solvable asynchronously. Deployed systems use consensus for it anyway. | Asynchronous. | D2 §1.6 row 4, D2's own inference `[READ via D2]`; Pastro builds exactly this for stake distributions `[READ arXiv 2105.04966 §1–5, about 640 of 1,690 lines; proofs and appendices not read]` | W. Lattice agreement removes leaders, view changes and the FLP obstacle. It does not remove quorums: every output still carries a certificate from more than 2/3 of weight. |
| An atomic step across parties that each control their own state blocks if a participant fails after others have committed to wait. Timelocks fix this only under synchrony; under partial synchrony the parties need a shared log that certifies commit or abort. | Asynchrony or partial synchrony. | Two-phase commit folklore `[MEMORY]`; Herlihy–Liskov–Shrira: timelock protocol under synchrony, certified-blockchain commit otherwise `[SNIPPET arXiv 1905.09743]`; Shapiro: a faulty offerer leaves the accepter "in limbo", and k-ary transactions among "dynamically-changing, partially-overlapping sets of agents" are "not previously addressed in a principled way" `[READ via D1 §1.3, D2 §1.5]` | S+M: a notarizing base that all participants accept is the shared log. minidregg already implements the participant side: one Simplex instance per joint-decision slot, each participant domain votes yes or no, and the last required domain keeps its abort until the others are ready `[READ minidregg Kernel/JointSimplexBinding.lean:1–80; Kernel/JointDecisionRecovery.lean, declarations and doc comments only]`. |
| Every decision about an absence (timeout, expiry, "never arrived") needs consensus or a synchrony assumption. | — | D2 §1.6 row 6, assembled from several results `[READ via D2]` | M or a sequencing point. A proof of absence can be gathered without consensus; making it win against a racing certificate cannot. |

What must be global, by these rows `[INFERRED]`:

| Function | Smallest agreement that does it | Smallest set that must take part |
|---|---|---|
| No double use of a single-owner object | one message per (object, seq): consistent broadcast | a quorum system every relying party accepts; it may differ per object |
| A step on a k-writer object | consensus | a group the k writers and later readers accept |
| A step across several objects | all-yes atomic commit, plus an arbiter for timeouts | the objects' groups, plus one log they all accept |
| Revocation, nullifier, expiry | sequencing against racing claims | everyone who can prove the negative |
| "The state as of now" for an outsider | comparable cuts | everyone who wants one notion of now |
| Membership of a group | lattice agreement or an amendment rule | the group |

Nothing in this table says "all validators, total order". A total order over everything is one sufficient implementation, and it is the one that makes every operation conflict with every other.

## 3. Membership, joining, leaving

| Bound | Model | Source | Ways out |
|---|---|---|---|
| Without a scarce resource or an identity authority, one party can present any number of identities. | Open membership. | Douceur 2002 `[MEMORY]` | Every option is a choice of scarce thing: bonded capital, work, storage, vouching along a social graph, an admission fee, an operator allowlist, per-user choice of whom to trust. $DREGG stake is excluded by ember. See `variables.md` R4, and the landscape lane's survey of deployed systems without a staked token, which finds that sortition, subsampling, trusted hardware and reputation "are layers, not bases": each needs one of the others underneath to supply a weight function `[READ LS-01 §0 only]`. |
| No protocol solves Byzantine agreement when participants may be offline without notice and the network is only partially synchronous, even with zero Byzantine players. | Dynamically available + partially synchronous. | Lewis-Pye–Roughgarden Thm 7.2 `[READ via D2 §1.6 row 5]` | M: announced departure (their Thm 9.1: deterministic, responsive protocol when under 1/3 of stake is Byzantine and stakeholders are assumed active). Or synchrony (sleepy-model protocols, f < 1/2 of those awake `[MEMORY]`). |
| Agreement and atomic broadcast under unannounced sleeping need Ω(N²·L) bits for N eligible parties and inputs of length L. | Sleepy model. | Tang–Ye, eprint 2026/960 `[READ via LS-02 §2, abstract-level]` | Tolerating silent leaving does not come with cheap agreement. |
| No protocol has both positive accountable-safety resilience and positive liveness resilience under dynamic participation. | Dynamic availability. | Neu–Tas–Tse, Thm 1 `[SNIPPET arXiv 2105.06075]` | S across layers: a layer that tolerates silent leaving cannot also produce slashing evidence; a finality layer on top can. |
| A reconfiguration is only as safe as the weakest configuration in the chain, and a former member's keys can sign an alternative history later. | Any protocol with membership change. | Constitutional Consensus Lemma H.2 is two sentences and assumes every constitution in the sequence is safe `[READ via D1 §2.3]` | Forward-secure keys with old keys destroyed: holders of more than 2/3 of old weight advance their keys before a new configuration is installed `[READ Pastro §1, §5]`. A per-epoch tree of one-time vote keys whose seed is ratcheted and erased is such a key (TA synthesis S8) `[INFERRED]`. |
| Votes must be tallied against a committed roster, never the live view; a joiner must not count before it holds state; at most two changes per step at threshold ⌊2n/3⌋+1. | From breadstuffs' own forks and the dynamic-BFT literature. | Install discipline D0–D8; `ConfigBoundary.lean` `[READ via prior-art report §3.3]` | These are rules, not escapes. They apply to every group in every architecture. |
| Changing the holders of a threshold key costs about one key generation per key per change; refresh against a mobile adversary is impossible without erasures; packed resharing allows the party count to change by at most a factor of 2 per step. | Secret sharing. | L9 via L13 §2.6; eprint 2026/1072 Thm 1; Baron et al. 2015/304 `[READ via L13, L14 §1.1, §1.6]` | S: keys that are local to one operator (construction A) need no resharing; a new member registers a new schedule. This is why fluid membership favours construction A (`architectures.md` §2). |
| In a sparse network, a vanishing fraction of honest parties can be cut off by their corrupt neighbours; protocols on sparse graphs give almost-everywhere agreement. | Bounded-degree networks, Byzantine. | Dwork–Peleg–Pippenger–Upfal 1988 `[MEMORY]`; "all parties agree … aside from a o(n)-size set of isolated parties" `[READ Boyle–Cohen–Goel §1.1]` | P+M: a PKI and a certificate let an isolated party verify the result from anyone (the boost of §1). S: let the isolated party leave and re-home, which requires that its state not be held hostage by its neighbours (§4). |
| "Grassroots": a group can operate alone and later join others, with no global resource. Anything with one global replicated structure is not grassroots. | Shapiro's definitions. | Grassroots Systems Def. 9; Atomic Transactions §1, §4.1 `[READ via D1 §1.1–1.2]` | A chain with one validator set is the named non-example. Architectures B and C are attempts to keep a chain's guarantees for those who want them without making the global structure mandatory. |
| Human-scale groups are small. | Social, not mathematical. | Grassroots Federation: communities that outgrow "a manageable size for direct governance (say, 100 members)" select a rotating assembly by sortition; communities federate into a directed acyclic graph by mutual consent and leave unilaterally `[READ arXiv 2505.02208 abstract and §1, about 140 of 1,622 lines, plus the theorem list]`. Its results are fairness of representation; it has no Byzantine model. | It supplies the membership skeleton for recursion; the fault tolerance has to come from elsewhere. |

## 4. Data availability

| Bound | Model | Source | Ways out |
|---|---|---|---|
| To survive f of n holders withholding or lying, coded storage needs total size about n/(n−2f) times the data: three times at n = 3f+1. | Byzantine holders, asynchronous. | Cachin–Tessaro dispersal `[MEMORY]`; rate about 1/3 at n ≈ 3f `[READ via E §3.1]` | S: fewer holders. P: sampled holders. |
| A light client that samples s random shares of a 2-dimensional Reed–Solomon extension misses a withheld block with probability about (3/4)^s. "Available" means at least one honest full node can get the whole block. | The producer must withhold at least (k+1)² of 4k² shares; clients' requests must not be answerable selectively; enough clients must sample to reconstruct. | Al-Bassam–Sonnino–Buterin `[READ paperbin text, lines 2268–2270, 2467, 2633–2703 only]`; 15 samples give 99% there; 73 give 2⁻³⁰ `[RAN §7]` | The selective-answering condition is the same shape as L24's principle 4 (§7 below). |
| Proving that the coded shares are a correct encoding needs either a fraud proof (one honest watcher and a synchronous challenge window) or a polynomial commitment. The compact commitments in deployment are pairing-based. | — | Al-Bassam (fraud proofs) `[MEMORY for the window]`; FRIDA: sampling from the FRI proximity test, no trusted setup, hash-based `[SNIPPET eprint 2024/248]` | Post-quantum sampling exists in the literature; I did not read its sizes. |
| A committee in which one honest member suffices needs 26 members at one third corrupt for 2⁻⁴¹, and degrades slowly: 2⁻²⁶ at one half. A committee that needs fewer than one third corrupt needs 120 members at 10% corrupt, 504 at 20%, 1,426 at 25%, and cannot exist at one third. | Static corruption, sampling from the whole population. | `[RAN §1]`; any-trust figures agree with NR §4 `[READ NR]` | Use any-trust samples for jobs where one honest party suffices: holding data, watching for fraud, mixing. |
| Block synchronisation is the measured weak point of uncertified DAGs: 1% loss on 5 of 100 nodes raised latency tenfold. | Mysticeti. | Shoal++ §8.3 `[READ via D1, prior-art report §5.1]` | Not a bound; a warning about where availability bites in practice. |

Who needs the data `[INFERRED]`: only parties that must re-derive a result. minidregg's ruling is that followers re-derive every turn from the signed request `[READ via prior-art report §3.1]`. If the parties to a joint decision are the only ones who re-derive it, they are the only ones who must hold its data, plus an any-trust backup so that the state survives the group.

## 5. Execution

| Bound | Model | Source | Ways out |
|---|---|---|---|
| The computation must be done at least once. Every further copy is a trust choice. | — | `[INFERRED]` | S+E: a few re-executors and a fraud proof (any-trust: 26). Validity proofs: one prover, cheap verifiers, large prover overhead `[MEMORY]`. Client-side: each party checks only the history it relies on. |
| Parallel speed-up is bounded by the conflict graph. If every transaction writes one global cell (a fee well, a journal head), every transaction conflicts with every other. | — | breadstuffs fee well; minidregg system cell `[READ via prior-art report §3.4–3.5]` | Remove global cells from the data model. |
| Executing after ordering requires that ordering never admit a transaction that cannot pay. Fee solvency is a chain-halting invariant. | Order-then-execute. | Monad's Rocq proof found design bugs; Sui halted three times in May 2026 `[READ via D2 §6, prior-art report §5.5]` | A fee envelope outside the sealed part, charged from a balance the payload cannot spend. |
| A state root computed after ordering lags it; a divergence is detected k blocks after the order is final. | Asynchronous execution. | D2 §6.3 `[READ via prior-art report §5.5]` | State the lag; sign the post-execution root. |
| Per-operation cost must not grow with history. A verified decider that recomputed from history stalled finality. | — | breadstuffs N3 root cause; ATLAS law 17 `[READ via prior-art report §3.1, §3.12]` | Incremental folds; recursive proofs for outsiders. |
| A party that holds only a commitment to state must have its witnesses updated when the state changes. | Stateless designs. | Christ–Bonneau `[MEMORY]` | Someone holds state. The choice is who. |

## 6. Fees

| Bound | Model | Source | Ways out |
|---|---|---|---|
| With finite block size there is no non-trivial fee mechanism that is incentive compatible for users and also resistant to collusion between the block producer and one user. | Single-parameter bids, deterministic or randomized. | Chung–Shi `[SNIPPET eprint 2021/1474]` | Burning the base fee achieves the properties when blocks are not congested `[MEMORY: Roughgarden 2021]`. Cryptography (sealed bids) removes some of the producer's moves. Removing the congestion removes the auction. |
| When the block producer can extract value from transaction content, no non-trivial mechanism is incentive compatible for both sides. | "Active block producers". | Bahrani–Garimidi–Roughgarden `[MEMORY; paper is in paperbin, not opened]` | Hide content until ordering is fixed (§7, §8). |
| A validator can charge only what it can see. Every deployed sealed system leaves the payer and the fee in the clear. | Sealed transactions. | D2 §5; L16 lesson "metadata" `[READ D2 §5; READ L16 §22]` | Admission keys: one-time hash keys bought in public and shuffled by the validators, 0.3–2.1 kB per spend against 29–38 kB for a membership proof `[READ L24 §5.2]`. |
| Nothing cryptographic makes abuse cost more than use; the price is the only defence. | Anonymous admission. | L24 §0.1 `[READ]` | Rate limits along relationships instead of prices (a party serves only those it has a credit or trust line with). This is the grassroots answer and it is unexamined here `[INFERRED]`. |

A fee does three separate jobs `[INFERRED]`: it prices real resource use (bandwidth, storage, computation, release shares), it admits or rejects traffic (denial-of-service control), and it allocates a scarce shared thing (a position in the one global order). The first is a cost. The second needs something scarce, not necessarily money. The third is a rent on a bottleneck, and the bottleneck exists because everything is forced through one order that the slowest validator must keep up with. "Why chains are expensive" is the replication factor in the first job plus the whole of the third.

Without $DREGG stake, a misbehaving operator has no deposit to lose. What remains is in `variables.md` V21. One caution from ember's earlier notes: any flow that ties protocol use to the value of $DREGG (for example operator commissions accruing to holders) is a legal fact pattern to flag, separately from staking.

## 7. Hiding

| Bound | Model | Source | Ways out |
|---|---|---|---|
| If release must succeed with f parties silent, secrecy can hold against at most n − f − 1 colluders: 2f of 3f+1. Packing ℓ values into one sharing costs ℓ−1 of that, in secrecy or in liveness. | Threshold release with guaranteed output. | L12 §0, §6 `[READ]`; the budget p + 2e + 2(w−1) ≤ n−1 `[READ pqtr docs/c1/v2-2f/design.md §2; TA synthesis S2]` | Detection instead of correction (verified shares turn errors into erasures). Giving up guaranteed output where an abort leaks nothing chosen by a user. |
| Information-theoretic generation of a shared key with secrecy t_s and active correctness t_c needs t_c + 2·t_s < n; with broadcast and small error, secrecy stops below n/2. | Honest-majority MPC. | Hirt et al. 2011/094 Thm 1 `[READ via L12 §4.1]` | Computational multiplication (oblivious transfer or silent correlations) reaches 2f `[READ via L12 §4.3; NR §5]`. Or avoid multiplication: keys generated locally (construction A), or linear dealing (TSKE, tested against 2f pooled views `[READ pqtr docs/reports/pqtr-tske.md §0]`). |
| "In every row the n/3 or n/4 figure is the price of *correcting* errors or of *multiplying* shares. None is a privacy limit." | — | NR §9 `[READ]` | This is the summary of the two rows above. |
| Whoever can decrypt can be paid to. For coalitions at or above the threshold no share format stops a briber; evidence helps only when the bought shares must surface. | Any threshold scheme. | L19 §0 item 5, citing eprint 2026/1826 `[READ L19]` | Threshold equal to the consensus quorum; short windows; erasure of unrealized branches; value caps. For ciphertexts that are tuples of encapsulations to independent keys, the briber's cost is at most one key holder per 1.1 kB `[READ NR §7]`. |
| A key named by slot opens everything sealed to the slot, included or not. | Sealing rule 1. | Aptos AIP-144, as quoted in L16 §0 `[READ L16]` | The other four sealing rules (L16 §0.1): name yourself, name nothing, share the payload, seal to hardware or yourself. Ticketed lanes turn rule 1 parts into rule 2. Secret-sharing the batch gives non-inclusion privacy with no keys (L24 §5.5; NR §1). |
| Releasing the sum of sealed orders on a price grid is safe in one dimension and equals the anonymous order book in two or more. | Linear release. | L18 §0, §3.1 `[READ L18 §0]`; TA synthesis S11 | Release a checked price instead of the aggregate (L18 design d). |
| A sealed transaction gains nothing from a consensus-free path: validators cannot lock what they cannot name or check what they cannot see, and the result is unknown until the release event anyway. | Owned-object fast paths. | D2 §5, D2's inference `[READ D2 §5]` | — |
| Strong anonymity against a global observer, low latency overhead and low bandwidth overhead: any two. | Anonymous communication. | Das et al., "Anonymity Trilemma" `[SNIPPET eprint 2017/954]` | None. L24 found the same from the constructive side: nothing gives threshold-strength network anonymity at second-scale latency `[READ L24 §0.4]`. |
| If the sender chooses its own write position among S slots, every server does work proportional to S·L per write. Private reads without preprocessing scan the table. | Oblivious writes and reads. | L24 §0.2; NR §1 `[READ both]` | Shuffle instead of self-placing; shrink the anonymity set; any-trust chains of 26–69 hops with linear work (NR §1, §8.4). |
| "Whoever can make one client's item fail, alone and unobserved, can deanonymise it." | Every anonymity mechanism examined. | L24 §5.1 principle 4 `[READ]` | Make each failure impossible below the threshold, or attributable, or handled identically whoever fails. |
| A party that never receives a value cannot leak it. | — | `[INFERRED]` | S: a layer that sees only commitments needs no sealing against that layer. This moves most of the hiding problem from the global set to the small group that actually decides (`architectures.md` §2). |

## 8. Release (opening what was sealed, on a decision)

| Bound | Model | Source | Ways out |
|---|---|---|---|
| A share may ride on a vote only if (1) an honest validator sends that vote for at most one binding per context, (2) f+1 honest such votes make the binding univalent, (3) the binding names the whole decision unit, (4) the release threshold equals the finalization quorum, (5) a slow path releases after local decision. | BFT with locks. | L19 §2.1 `[READ]` | Otherwise release after local decision. |
| In Tendermint, six rounds suffice for every honest validator to precommit a value that loses; a key named (height, outcome) then survives no threshold. | Tendermint, f Byzantine, asynchronous before GST. | L19 §0 item 2, with a replayed script `[READ L19]` | Bind to (height, round, value); or the two-layer variant: an outcome-independent round key at 2f+1 wrapping the outcome share (L19 §2.1). |
| With ramp thresholds (secrecy below reconstruction, as stake weighting forces) no fast path is safe at the slow path's thresholds. | — | Xiang et al. Thm 1 `[READ via L19 §2 notes]` | A second sharing for the fast path; or no ramp. |
| In Generic Simplex with 1/3-VA the share can ride on COMMIT at threshold n−f, bound to the view alone. In the one-vote n ≥ 5f+1 protocols it must be bound to the digest, so it cannot be a pre-registered preimage. | As those protocols. | E §4.3, E's inference from Lemma C.2(a) and C.5; the lemma "n−2f correct COMMITs make the value permanent" is in neither the paper nor the Lean tree `[READ E §3.2, §4.3; TA findings-D §5 checked the engine's premise]` | Prove the lemma. It is stated per committee, so it serves a chain-wide set and a four-member joint instance alike `[INFERRED]`. |
| A release cannot be undone. Evidence from a source that can reorganize, or from signers who sign two outcomes, is admitted once and stays admitted. | Release on external evidence. | L13 §2.6 `[READ]` | One-shot admission plus erasure bounds the forgery window to the lane's open time. |
| The system is only as post-quantum as its evidence. | — | L13 §2.6 observation 1 `[READ]` | Classical evidence is acceptable only while it cannot be forged during the open window. |
| Key supply: per-operator calendars must be enumerated and committed in advance (construction A); jointly held exact ML-KEM keys cost an MPC per key (38.5 kB per validator per key as built, unpacked `[READ pqtr docs/reports/pqtr-mpc-fix.md §0]`); a key for an arbitrary identity is research (C1). | — | L13 §1.2; L16 §24 `[READ both]` | Lazy calendars; key pools; slot-bound identities; the nonce-matrix route to one-message C1 (NR §6, §8.1, unchecked). |
| One master seed opens every slot of an operator's calendar, in both time directions. | Construction A before puncturing. | L13 §0 `[READ]` | The puncturable master in pqtr-sched (`Master::resolve`) `[READ pqtr docs/reports/pqtr-a-2.md summary]`. |
| Standard hash-based signatures cannot be threshold-signed with only black-box access to the hash. | — | Kondi–Kumar eprint 2026/2194, as cited by Deterministic QUASI `[READ via F §6; the paper is not local]` | Do not look for a threshold hash signature as the unique released value; use a released key instead (§11). |

The general object behind all of these is L13's definition `[READ L13 §1.1]`: encryption to a monotone access structure over atoms, where an atom is a pair (authority, event) with a public key that exists before the event and a secret the authority releases once, for everyone, when its own evidence rule accepts the event. The definition already has many authorities. That matters for scoping: a small group is an authority, a base layer is an authority, and a sender can require both.

## 9. Accountability

| Bound | Model | Source | Ways out |
|---|---|---|---|
| Votes authenticated only by MACs give zero provable culprits. Threshold signatures do not show who signed. | n = 3t+1, more than t faults. | Sheng et al., BFT Protocol Forensics, Thm 4.2 and §3 `[READ via F §4.1, §4.3]` | Sign the messages whose conflict is the proof. One-time hash signatures make equivocation self-incriminating at 952 B `[READ via F §1.3]`. |
| Two conflicting certificates convict t+1 only when both decisions are in the same view. Across views a third object held by an honest witness is needed, and one extra vote field decides whether it exists. | Same. | Thm 4.1, 5.1–5.3 `[READ via F §4.1]` | Design the protocol so that disagreement requires double-signing at one well-defined step (the ABC++ ratifier idea `[READ via F §4.2]`). |
| No forensic support beyond 2t faults: with more, the faulty form quorums alone. | Same. | §7 of that paper `[READ via F §4.1]` | None. |
| An evidence predicate is sound only against the exact voting rule; a loose rule lets the judge blame an honest replica. | HotStuff's original rule. | Appendix D.1 `[READ via F §4.1]` | Prove that the judge never fires on a rule-following validator. |
| An honest validator that recovers without its vote log can land in the culprit set; with one-time keys it has also made a leaf forgeable. | n = 3f+1, one stateless recovery. | Mallick–Chebolu Thm 5.1 `[READ via F §4.1, §6]` | Votes written to durable storage before release. minidregg's "no fsync anywhere" ruling removed this for a single-host demo and has to be re-decided `[READ via prior-art report §3.12]`. |
| No published forensic theorem covers Simplex, DAG or Alpenglow-style protocols. With only COMMIT signed in Generic Simplex, a cross-view violation convicts nobody. | — | F §4.2; E §3.2 item 3 `[READ both]` | Decide which fallback messages are signed, and prove the theorem. |
| Liveness faults can be attributed only under synchrony. | — | BlueBottle: a synchronous guard layer names f_c+1 culprits within 13Δ `[READ via D1 §0; the audit notes D1 read this paper at 10–15%]` | M. |
| Early decryption by a coalition at or above the threshold leaves no evidence. | Every committee design. | L16 lesson 3; L19 §5 `[READ both]` | Evidence types for what *is* visible: releasing a losing outcome, releasing before the admitting block (L19 §6). |
| Deterrence needs something to take. | — | `[INFERRED]` | Without stake: exclusion, loss of future and unvested income, bonds in another asset, legal agreements with known operators, reputation along the social graph. |

## 10. Light-client proofs

| Bound | Model | Source | Ways out |
|---|---|---|---|
| "No constant-size post-quantum quorum signature is known." | — | DQS abstract `[READ via E §3.1, prior-art report §5.2]` | T: produce certificates per checkpoint, off the vote path. |
| Sizes at a 2n/3 threshold: list of one-time hash signatures 64 kB at n = 100 and 635 kB at n = 1,000; hash-based SNARK aggregate 185–230 KiB, about 5 ms to verify, 0.4–2.6 s to prove; compact certificates pay off only at 10⁴–10⁶ signers; QUASI attestations are unforgeable only when honest signers cannot split. | — | F §2, §3, §7 `[READ via prior-art report §5.2]`; list sizes `[RAN §2]` | S: small groups have small lists (20 kB at 30 members). A chain of d+1 small lists up a hierarchy is 60–320 kB at d = 2–4 `[RAN §4]`, with no SNARK. |
| Signature-free consensus produces nothing a third party can check. | — | E §2 `[READ]` | Sign the commit. |
| A client that follows membership changes must check one hand-off per change, back to a trusted starting point; old keys can forge old hand-offs. | Any reconfiguring system. | `[INFERRED]` from §3 | Forward-secure keys; recursive proofs that fold the whole chain of hand-offs into one object (the same proof-carrying recursion as Boyle–Cohen–Goel Thm 1.4). |
| Proving that something has *not* happened (unspent, unrevoked, latest) needs a cut the client accepts as current. | — | `[INFERRED]` from Frey et al. | This is the one thing a per-object certificate cannot give, and the reason a common cut is worth having. |

## 11. Randomness

| Bound | Model | Source | Ways out |
|---|---|---|---|
| A coin-flip protocol with a dishonest majority has bias at least inversely proportional to its number of rounds. | Any r-round protocol. | Cleve 1986 `[MEMORY]` | Threshold assumptions; delay functions. |
| Commit-and-reveal gives each withholder a choice among outcomes. In TSKE's dealing each corrupt dealer keeps one bit of influence: at most 2^f candidate keys. | — | pqtr-tske report §0 "Residual bias" `[READ]` | Recoverable commitments (a quorum can open a withheld contribution). |
| A common coin needs one value that a quorum can produce and nobody can predict or choose. Per-validator seeds are unique per validator and do not give one. A decapsulation key is determined by its encapsulation key, so a released jointly held key is such a value; but an abort after the public key is visible lets the adversary choose among candidate keys, which matters for a beacon and not for encryption. | — | L13 §1.2 (committed schedule as a unique signature on an enumerated domain); NR §5 `[READ both]` | Fix the key before anyone can see it; or draw the beacon from keys generated in an earlier epoch. |
| A beacon that the chain depends on must degrade without blocking: Sui's third halt in May 2026 was a key generation that disabled itself. | — | D2 §6.3 `[READ via prior-art report §5.8]` | Fallbacks that do not need the beacon. |
| Sampling a committee privately needs a value only the sampled party can compute and everyone can later check. | Sortition against an adaptive adversary. | `[INFERRED]` | A committed per-slot seed, hashed with a beacon value that did not exist when the seed was committed, is a post-quantum private lottery ticket: the reveal is the seed and its Merkle path. The commitment-before-beacon order is what stops grinding. Unbuilt. |

---

## 12. The brain, read as a ledger entry

ember's remark is that the brain is deeply subquadratic. As numbers `[RAN §6, constants from memory]`: about 8.6·10¹⁰ neurons and of the order of 10¹⁴ synapses, so a mean degree in the low thousands, edges growing like N^1.3, and about one possible pair in 10⁷ connected.

What it does and does not do, mapped to this ledger `[INFERRED throughout; the neuroscience is from memory and is used as a source of design shapes, not as evidence]`:

| The brain | Ledger terms | Design shape |
|---|---|---|
| Sparse wiring, small-world, with a few long links | S and P | An overlay of bounded degree; most interaction is local; a few sampled long-range links |
| No global agreement on a sequence. Populations settle into one of several stable patterns by local competition | W | Sampled voting that converges with high probability, for state where convergence is enough |
| Only a small serial stream is broadcast widely at any time | S and T | A small global channel for the few things that are global; everything else stays local |
| Higher areas send predictions down; lower areas send up only what was not predicted | E | Children escalate only conflicts and disputes; parents send down only summaries |
| Any one neuron is unreliable; information is in populations | P | Redundant, coded state held by samples in which one good member suffices |
| Cost follows activity: few units are active at once | T | Idle groups send nothing; calendars and keys are produced on demand |
| Fast episodic memory is replayed into slow compressed storage | T | Fast local finality, periodic compaction by recursive proofs |
| Oscillations coordinate timing | M | Clock slots do part of agreement's work |
| Neurons are not adversarial and cannot be bribed after the fact | — | The analogy gives no Byzantine tolerance. Every sampled design has a visible small set whose corruption breaks one item (NR §4 says the same) |

The mathematical content of the remark is the upper bounds of §1: Õ(√n) per party with private channels and erasures and no other cryptography against an adaptive adversary, polylog per party with a PKI against a static one, both with a probability of failure, both on sparse committee structures. The lower bound that stands in the way is the strongly adaptive one. So the brain-shaped designs are available exactly to the extent that the adversary cannot corrupt a member after learning that the member matters.

## 13. What I did not read

- Papers behind every `[MEMORY]` tag: FLP, DLS, Cleve, Douceur, Kelkar et al., Cachin–Tessaro, Christ–Bonneau, Roughgarden, Bahrani–Garimidi–Roughgarden, Dwork et al., sleepy-model papers, two-phase-commit results. None was opened.
- Papers behind `[SNIPPET]` tags: Abraham et al. PODC 2019, Chung–Shi, the Anonymity Trilemma, Neu–Tas–Tse, Herlihy–Liskov–Shrira, FRIDA, Hierarchical Consensus. Search excerpts only.
- Pastro's proofs and appendices (delegation, fees, forward-secure key practicalities); CryptoConcurrency itself (I rely on D2); Boyle–Cohen–Goel past §1.2; King–Saia past §1.1; the asymmetric-trust paper past §1; Grassroots Federation past §1; the volition-guarded transactions paper past §2.1 (about 260 of 1,212 lines).
- Al-Bassam et al. beyond the grep hits listed.
- The landscape lane's files in `../landscape/` appeared while I was writing. I read: file 02 (scalable consensus) §0 and §2–4; file 10 (scale-free) §1.2–1.3; file 07 (privacy) §0 and §6.1; the "answers in brief" of files 01, 04, 05, 06, 09. Not the rest, and file 11 (shared security and rollups) was still empty. Where that lane read a paper more fully than I did (King–Saia, Boyle–Cohen–Goel, Abraham et al.), its reading should be preferred to mine.
- The prior-art sub-lane notes: I read D2 §0–1, §2.6–2.8, §4–5; D1 §0–2; E §0–4; F §4–7; C §1 and §3.8; the parent report in full. Not A or B, and not the remaining sections.
- Lane reports: L14 in full; L13 §0–1, §2.6–5; L19 §0, §2, §6–8; L12 §0, §4–5, §8–9; L16 §0, §22–24; L24 §0, §5; L18 §0; the negatives-revisited report in full; the transcript audit and its findings-D in full.
