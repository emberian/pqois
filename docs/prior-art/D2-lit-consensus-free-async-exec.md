# D2 — which operations need no consensus, what the owned/shared split cost, and asynchronous execution after ordering

Lane D2 of the L23 survey, 2026-12-21. Literature lane; no repository was modified.

Reading copies are in `D2-work/txt/` (this directory's sibling). `X.r.txt:N` below means line N of
`<scratch>`
(pdftotext reading-order copy with blank lines removed). Web sources are saved under `D2-work/dl/web/`.

Tags: `[READ]` = I read that passage; `[READ, doc claim]` = a vendor document says so and I did not check code;
`[READ code]` = I read the source file; `[INFERRED]` = my reasoning.

---

## 0. Short answers to the six questions

1. **No consensus is needed exactly when every object has one sequential writer for its non-monotone operations.**
   Asset transfer with one owner per account has consensus number 1; with up to k owners per account it has
   consensus number exactly k (Guerraoui et al., Thm 1, Cor 1, Thm 2). The step of the proof that fails with a
   second writer is "all outgoing transfers were linearized before the owner took its snapshot". In Bailis's terms,
   decrement under a `>= 0` invariant is not I-confluent, and a single writer is the coordination that repairs it.
   For a k-owner object, agreement among the k owners is enough for *ordering*, but only if the whole replica set
   still enforces one message per (account, sequence number), and the published constructions assume the owners
   trust each other (CryptoConcurrency) or that more than 2/3 of them are correct (Guerraoui §6). A contract with an
   open set of mutually distrusting writers is the k = "everyone" case: the system's validators are the only
   committee all writers accept, which is the shared-object consensus path. `[INFERRED]` for the last sentence.
2. **The split cost Sui enough that it removed the consensus-free path from mainnet.** Since protocol version 105
   (code merged 2026-01-01; mainnet was at version 107 by 2026-01-14) every Sui transaction is sequenced by
   consensus and owned-object conflicts are resolved "first in commit order". The stated reasons: a client that
   equivocated locked its own objects until the epoch ended (about 24 h); every transaction needed a signature from
   2/3 of validators and was broadcast twice; the pre-consensus step slowed the consensus path too.
3. **Measured gain is real against a slow consensus and small against a fast one.** Sui Lutris: under 0.5 s versus
   about 3 s on Bullshark. Mysticeti-FPC: about 0.25 s at low load, against 0.65 s p50 for Mysticeti consensus on a
   137-validator production-like network. Removing the separate pre-consensus certificate step in 2025 *lowered*
   Sui's end-to-end latency by 25 to 35 %.
4. **It composes badly with post-quantum signatures if the certificate is per transfer and transferable.** 2f+1
   signatures per transfer at n = 100 is about 160 KB with ML-DSA-44 and 69 KB with a 1,036-byte hash-based
   signature, against 819 bytes for FastPay's 8-signature Ed25519 certificate. Mysticeti-FPC and Sui's Mysticeti
   v2 avoid per-transaction signatures by putting votes inside signed consensus blocks; Astro I avoids signatures
   entirely with Bracha broadcast over MAC links at O(N^2) messages.
5. **No paper puts a fully sealed transaction on the consensus-free path.** Every construction has validators check
   the sequence number or object version, the authorisation and the balance *before* signing. The privacy variants
   (Zef, quasi-anonymous asset transfer) hide amounts and recipients and keep the sender's account and sequence
   number public. If the spender is hidden inside an anonymity set of size k, the object has consensus number k
   (Frey, Gestin, Raynal). My reasoning on what that means for pqois is in §5.
6. **Deployed chains keep unpayable transactions out with one of three rules**: a fee reserve that execution may
   not spend (Monad), an up-front charge of the maximum fee checked against the pre-state (EIP-7886), or
   admit-and-skip while charging block capacity (Solana SIMD-0290). The invariant is delicate: Category Labs found
   two design bugs in Monad's rule while proving it, and a violation of the analogous rule halted Sui three times in
   May 2026.

---

## 1. Which operations need no consensus

### 1.1 Guerraoui, Kuznetsov, Monti, Pavlovič, Seredinschi, "The Consensus Number of a Cryptocurrency" (PODC 2019, arXiv 1906.05574v1)

**Object.** `[READ 1906.05574.r.txt:200-231, §2.2]` Accounts A, owner map μ : A → 2^Π. State q : A → ℕ.
`transfer(a,b,x)` by process p succeeds iff p ∈ μ(a) and q(a) ≥ x; `read(a)` returns q(a). Processes are
sequential (one operation at a time each).

**Model for the consensus-number results.** `[READ :131-156, §2.1]` N asynchronous processes, shared memory,
**crash** failures, wait-free, linearizable. Consensus number = the largest number of processes that can solve
consensus from objects of the type plus read-write registers (footnote 1).

**Theorem 1 / Corollary 1.** `[READ :264, :325-331]` "The asset-transfer object type has a wait-free implementation
in the read-write shared memory model" when |μ(a)| ≤ 1 for all a; hence consensus number 1. Construction (Fig. 1):
one atomic-snapshot slot per process holding that process's successful outgoing transfers; a transfer takes a
snapshot, checks `balance(a, S) ≥ x`, appends.

**The step that needs the single owner.** `[READ :306-312]` "as p is the owner of a and only the owner of a can
perform outgoing transfers on a, all outgoing transfers in L_ℓ were linearized before the moment p took the
snapshot within op. Thus, balance(a, L_k) ≤ balance(a, L_ℓ)." Debits are sequenced by one process; concurrent
credits only raise the balance. That monotonicity is the whole argument.

**Theorem 2.** `[READ :559-563]` "A k-shared asset-transfer object has consensus number k."
- Lower bound (Lemma 1, Fig. 2) `[READ :347-381]`: an account with balance 2k shared by k processes; process p
  writes its proposal to a register and tries `transfer(a, s, 2k − p)`. Any two such amounts sum to more than 2k,
  so exactly one transfer succeeds and the remaining balance names the winner. So a k-shared account *is* a
  k-process consensus object.
- Upper bound (Lemma 2, Fig. 3) `[READ :428-440, :530-532]`: implementable from k-consensus objects and registers;
  the owners agree, round by round, on the next transfer and its success flag.

**Byzantine message passing (single owner).** `[READ :565-623, :625-639 Def. 1, :830 Thm 3]`
- Assumptions: asynchronous, Byzantine processes, signatures, a **secure broadcast** primitive with integrity,
  agreement, validity and *source order* (messages from one source are delivered in the same order by all benign
  processes) `[READ :659-667]`. No resilience bound is stated in §5; it is inherited from the broadcast
  implementation (the account-order variant in §6 uses a quorum of more than 2/3) `[READ :910-919]`.
- Guarantee: only towards benign processes. Successful transfers are linearizable; reads and failed transfers are
  only sequentially consistent (may be stale) `[READ :586-591]`. Liveness only for a correct sender: "faulty
  processes might not be able to perform any transfers" `[READ :605-607]`.
- Algorithm (Fig. 4): one secure broadcast per transfer, carrying (a, b, x, seq) and the set of incoming transfers
  it depends on; a receiver applies it when seq is next, the balance in its local history suffices, and all
  dependencies are already applied `[READ :737-747, :795-800]`. "a transfer only depends on all previous
  transfers outgoing from the same account, and on a subset of transfers incoming to that account" `[READ :601]`.

**k-shared accounts in the Byzantine setting (§6, extended version only).** `[READ :824-869, :905-945]`
- "a purely asynchronous implementation of a k-shared asset-transfer does not exist, even in the benign
  shared-memory environment."
- Each shared account gets a BFT state-machine-replication service **run by its owners**, which assigns sequence
  numbers. "As long as more than two thirds of the owners are correct, the service is safe."
- If that fails, "different owners may be able to issue two different transfers associated with the same sequence
  number". The defence is at the *system* level: a modified secure broadcast with an **account-order** property; a
  benign process acknowledges (account, s) only after delivering (account, s−1), and the sender needs
  acknowledgements from more than two thirds of all processes. "even a compromised account is always prevented
  from double spending. Liveness of operations on a compromised account is not guaranteed, but safety and liveness
  of other operations remains unaffected."
- The decided tuple "should be signed by a quorum of owners".

So "is a k-party agreement among the owners enough?": yes for ordering and liveness of that account, and the
damage of a failed owner group is confined to the account, **because every replica still runs the per-account
one-message-per-sequence-number broadcast**. The owners' agreement does not replace the replicas' quorum.

**What the authors say they do not cover.** `[READ :877-883]` "we do not address smart contracts, for certain
forms of which consensus is indeed necessary. However, our approach allows for arbitrary operations, if those
operations affect groups of the participants that can solve consensus among themselves."

**Measured.** `[READ :608-612]` "a preliminary deployment based on a naive quadratic secure broadcast
implementation in a medium-sized system (up to 100 processes) ... outperforms a consensus-based one by 1.5x to 6x
in throughput and by up to 2x in latency." The AT2 report (arXiv 1812.10844, "AT2: Asynchronous Trustworthy
Transfers") repeats the figure against BFT-SMaRt and says of the evaluation "(Not shown in this version of the
document.)" `[READ 1812.10844.r.txt:30-33, :1466-1470]`. So AT2's numbers have no setup I could check. AT2's own
additions are a probabilistic variant "AT2_P" for thousands of nodes with logarithmic latency; I did not read its
proofs (stopped after the abstract, §1 and the conclusion: the theorems duplicate 1906.05574).

### 1.2 Bailis, Fekete, Franklin, Ghodsi, Hellerstein, Stoica, "Coordination Avoidance in Database Systems" (VLDB 2015, arXiv 1402.2237) — already in paperbin

**Model.** `[READ 1402.2237.r.txt:330-345, :390-433]` Transactions are functions on a replica's set of versions;
replicas merge by a commutative, associative, idempotent merge (set union by default). Definitions 2 to 5:
transactional availability, convergence (pairwise), global I-validity (every replica state always satisfies the
invariant), coordination-free execution (a transaction's progress depends only on its own replica state).
Failure model: none beyond partitions; servers are honest. **This is not a Byzantine result.**

**Definition 6 (I-confluence).** `[READ :496-498]` "A set of transactions T is I-confluent with respect to
invariant I if, for all I-T-reachable states D_i, D_j with a common ancestor state, D_i ⊔ D_j is I-valid."

**Theorem 1.** `[READ :514]` "A globally I-valid system can execute a set of transactions T with
coordination-freedom, transactional availability, convergence if and only if T is I-confluent with respect to I."
Necessary and sufficient. The "only if" direction is a partition argument `[READ :556-560]`.

**Table 2 (which combinations are I-confluent).** `[READ :660-700 and Appendix C claims :1690-1930]`

| Invariant | Operation | I-confluent? |
|---|---|---|
| attribute equality / inequality | any | yes |
| uniqueness | choose a *specific* value | **no** |
| uniqueness | choose *some* value (e.g. a nonce) | yes |
| AUTO_INCREMENT (sequential ids) | insert | **no** |
| foreign key | insert | yes |
| foreign key | delete | **no** |
| foreign key | cascading delete | yes |
| secondary index, materialized view | update | yes |
| counter `>` constant | increment | yes |
| counter `<` constant | increment | **no** |
| counter `>` constant | decrement | **no** |
| counter `<` constant | decrement | yes |
| [NOT] CONTAINS on set/list/map | any | yes |
| SIZE = | mutation | **no** |

"Non-negative balance under withdrawal" is the row *counter > constant, decrement: no*. The intro uses the same
example `[READ :44-46, :66-67]`.

**Measured.** `[READ :90-95, :1067]` TPC-C: 10 of 12 invariants are I-confluent; the coordination-avoiding
New-Order plan "scales linearly to over 12.7M transactions per second" on 200 servers, "25x" over prior results
(abstract). The two non-confluent invariants are sequential order-id assignment and sequential delivery.

**How the two theories fit.** `[INFERRED]` Guerraoui's Theorem 1 is the constructive answer to Bailis's "no" row:
decrement-with-floor is not I-confluent across *replicas that each accept writes*, so make one process the only
acceptor of decrements for that counter. Then the remaining concurrent operations (credits from others) are
increments under a `>` invariant, which *are* I-confluent. This is exactly the breadstuffs "coordination dial"
condition restated: a turn is coordination-free when every cell it writes has an invariant preserved under merge,
*or* the turn's author is the sole writer of the non-confluent operations on that cell.

### 1.3 Shared accounts with as little consensus as possible

**CryptoConcurrency** (Tonkikh, Ponomarev, Kuznetsov, Pignolet, arXiv 2212.04895v2; PDF in breadstuffs/pdfs).
- Model `[READ cryptoconcurrency.r.txt:230-262]`: n replicas, f < n/3 Byzantine, adaptive adversary,
  asynchronous, any number of Byzantine clients. "We assume that the owners of an account trust each other and,
  if any owner of an account is corrupted, the other owners are also considered corrupted (i.e., Byzantine) and
  thus lose any guarantees provided by the system." **This is the assumption that does not hold for a smart
  contract.**
- Consensus objects `[READ :265-276]`: one unbounded supply per account, with liveness, consistency, validity.
  "The particular implementation of consensus can be chosen by the owners of the account and does not have to be
  trusted by other participants. As an extreme example, if an account is shared by two people, they could resolve
  a conflict via a phone call." Safety for everyone else: "the consensus output must be notarized (i.e., signed)
  by a quorum of replicas" `[READ :864-866]`.
- **Theorem 1** `[READ :598-601]`: "There exists a deterministic asynchronous protocol that implements an asset
  transfer system ..., satisfies the Transfer Concurrency property and exhibits k-overspending-free latency of
  k + 4 RTTs." Transfer Concurrency `[READ :581-584]`: if there is no overspending attempt after some time, the
  owners eventually stop invoking consensus. Overspending attempt = pending debits exceed the balance.
- Cost `[READ :143-158]`: 5 round trips with no concurrency (2 of them to fetch state), against 2 for
  FastPay-style protocols; k + 4 with k concurrent non-overspending transfers.

**Stingray** bounded counters are the Byzantine "escrow" version of the same idea; see §2.4.

**Pastro** (Kuznetsov, Pignolet, Ponomarev, Tonkikh, arXiv 2105.04966v2) `[READ pastro.r.txt:1-110, abstract and
§1 only]`: consensus-free asset transfer with **stake-weighted** quorums. The membership and stake distribution
are themselves reconciled without consensus by lattice agreement over "configurations" (partially ordered sets of
transactions). Old configurations are neutralised with **forward-secure signatures**: holders of more than 2/3
of old stake advance and destroy their keys before a new configuration is installed. Adversary: less than 1/3 of
stake in every active candidate configuration. I did not read the proofs.

### 1.4 Access control and anonymity raise the consensus number

**Frey, Gestin, Raynal, "The Synchronization Power (Consensus Number) of Access-Control Objects: the Case of
AllowList and DenyList" (DISC 2023, arXiv 2302.06344).** Shared memory, crash-prone, as in Herlihy.
- Corollary 5 `[READ allowlist-denylist.r.txt:550]`: "The consensus number of the AllowList object type is 1."
- Corollary 7, Theorem 8, Corollary 9 `[READ :647, :723-727]`: "The k-DenyList object type has consensus number
  k", where k = |Π_V| is the number of processes that can run PROVE (prove non-membership) `[READ :112-116,
  :333-334]`. The reason is the anti-flickering requirement: once denied, never allowed again `[READ :98-110]`.
- Anonymous asset transfer (Appendix; Theorem 12, Theorem 13, Corollary 14) `[READ :1274, :1340-1344]`:
  "k-anon-AT object has consensus number k", where k is the number of processes that can invoke a transfer on
  behalf of a wallet, i.e. the size of the anonymity set at the process level `[READ :128-133, :1150-1180]`.
  Proofs are deferred to the full version, which I did not read.
- Frey et al. also report (their citation of Alpos et al., which I did not read) that an ERC-20 token's consensus
  number "varies over time as a result of changes in the set of processes that are approved to send tokens from
  the same account" `[READ :62-68]`.

### 1.5 Shapiro, "Grassroots Platforms with Atomic Transactions" (arXiv 2502.11299; paperbin)

Read for the transaction model only (lane D1 has the grassroots definitions).
- A transaction is "a distributed transition over its participants"; it "can still be carried out no matter what
  the non-participants do", and the participants "need not synchronize its execution with any non-participant"
  `[READ paperbin txt :289-301, Def. 4 :302-312]`. "transactions carried out by different sets of participants
  need not be synchronized with each other" `[READ :76-77]`.
- Grassroots cryptocurrencies (Def. 9) `[READ :408-417]`: unary *mint* of p-coins by p, and a **binary** atomic
  *swap* between p and q. Conservation of money is Lemma 10.
- The paper gives **no fault-tolerant implementation**. §5 `[READ :790-800]`: a binary transaction is realised by
  offer, accept, commit; "a faulty p may fail to either commit or abort following an accept by q, leaving q in
  limbo ... Solutions to this are a subject of future work." For k-ary transactions: "calls for a consensus
  protocol executed by the members of the community ... multiple dynamically-changing, partially-overlapping,
  sets of agents engaged in running partially-dependent consensus protocols. This challenge seems to have not
  been previously addressed in a principled way" `[READ :815-821]`. Liveness is explicitly left out `[READ
  :858-866]`.
- Relation to the consensus-number result `[INFERRED]`: in Shapiro's model each agent is the only writer of its
  own local state, so unary transactions are consensus-number-1 operations. A binary swap changes two agents'
  states atomically; that is atomic commit between two parties, and the "limbo" is the classical blocking of
  two-phase commit. A k-ary transaction is Guerraoui's k-shared object, and Shapiro reaches the same conclusion
  (consensus among the k participants). What Shapiro adds is that the *participants themselves* store and execute
  the state, with no validator set. What he does not supply is who prevents a participant from equivocating about
  its own state to two counterparties: in Guerraoui that is the replicas' broadcast quorum; in Grassroots Flash
  (arXiv 2309.13191, abstract and table only read) finality and "equivocation exclusion" for p-coins are provided
  by p itself, the coin's sovereign `[READ grassroots-flash.r.txt:45-58]`. That is a trust statement about each
  currency's issuer, which a global L1 cannot make.

### 1.6 Verification of the six claims in breadstuffs `docs/reference/FLUID-MEMBERSHIP-2026-08-08.md` (asked by the L23 lane)

I checked the claims against the papers, not the breadstuffs document itself (I did not open it).

| # | Claim | Verdict from the source |
|---|---|---|
| 1 | CN(AllowList) = 1 (Cor. 5); CN(DenyList) = k (Cor. 7, Thm. 8); k-anonymous AT has consensus number k (Cor. 14) | Confirmed, with one numbering fix: Cor. 7 is only the lower bound; "has consensus number k" is **Cor. 9**. Cor. 14's k is the number of *processes* that can transfer on behalf of a wallet; the proof is in the full version only. `[READ]` |
| 2 | CryptoConcurrency Thm 1: consensus only on actual overspend; per-account consensus trusted only by owners | Confirmed, with two qualifications the claim omits: owners are assumed to trust each other (one corrupt owner = all corrupt), and the consensus output must be notarized by a replica quorum. Latency k + 4 round trips. `[READ]` |
| 3 | A capability grant with a write facet turns a single-owner cell into a k-shared one | Follows from Guerraoui Thm 2 (consensus number = max over accounts of |μ(a)|) and is the ERC-20 "approve" result Frey et al. attribute to Alpos et al. `[READ for Thm 2; READ via citation for Alpos; the step to capabilities is INFERRED]` |
| 4 | A single global state root forces a total order even when operations commute; Sui figures 64 %, 98 %, 1–2 % | Figures confirmed `[READ 2310.18042.r.txt:174-179]`. The first half is **too strong as a theorem**. What the papers say: FastPay §8, checkpointing "cannot be straightforwardly implemented without consensus" `[READ 2003.11506.r.txt:1066-1073]`; Sui Lutris sequences every certificate through consensus *after* finality to build checkpoints `[READ 2310.18042.r.txt:669-685]`. But a sequence of *comparable* snapshots is a lattice-agreement problem, solvable asynchronously (Pastro does exactly this for configurations; CryptoConcurrency §2 cites Generalized Lattice Agreement). So a state root per consistent cut needs agreement on cuts, not on a total order of transactions. Deployed systems use consensus for it. `[INFERRED]` |
| 5 | Lewis-Pye and Roughgarden, Thm 7.2 and 9.1: no 0-resilient BA in the dynamically available, partially synchronous setting, so validators must announce departure | Thm 7.2 is the impossibility ("no protocol can solve the Byzantine agreement problem with high probability, even if there are no Byzantine players at all"). **Thm 9.1 is the positive result**: in the *quasi-permissionless* setting a deterministic, optimistically responsive proof-of-stake SMR protocol exists if Byzantine players hold less than 1/3 of stake. "Must announce departure" is the reading of quasi-permissionless (stake holders are assumed active), not a theorem statement. `[READ permissionless-consensus.r.txt:202-217]` |
| 6 | Every decision about an absence (timeout, expiry) needs consensus or a synchrony assumption | Not a single theorem; supported by several: DenyList (proving non-membership) has consensus number k; Stingray needs consensus to unlock ("For arbitrary transactions, we require consensus to decide which among conflicting transactions to accept" `[READ 2501.06531.r.txt, §6]`); Sui unlocks equivocated objects only at the consensus-defined epoch boundary; Lewis-Pye–Roughgarden 7.2 is the "absent or slow?" ambiguity. One refinement: a *proof* of absence can be gathered without consensus (Stingray's no-commit certificate is 2f+1 signed promises), but making it take effect against a racing certificate needs sequencing. `[INFERRED from READ sources]` |

Bearing on pqois `[INFERRED]`: claim 1 (revocation lists and nullifier sets are DenyLists: checking "not yet
spent / not revoked" needs agreement among everyone who can check); claim 6 (ticket expiry, share-release
deadlines and "sealed item never opened" are decisions about absence, so they belong on the ordered path); claim 5
(pqois validators need an explicit exit, and a threshold key makes silent departure worse because the release
threshold is also at stake).

---

## 2. What the deployed and proposed systems chose, and what it cost

### 2.1 FastPay (Baudet, Danezis, Sonnino, arXiv 2003.11506)

- Model `[READ 2003.11506.r.txt:235-243]`: 3f+1 authorities, at most f Byzantine, fully asynchronous. Authorities
  "are passive and do not communicate directly with each other" `[READ :202-203]`; the client relays everything.
- Mechanism `[READ :294-344]`: per-account Byzantine consistent broadcast (signed echo broadcast). Client sends a
  transfer order with the next sequence number; each authority checks signature, no pending order, sequence
  number, balance, then signs and records the order as pending; 2f+1 signatures form a **transfer certificate**;
  anyone submits the certificate as a confirmation order.
- Unlike Guerraoui's construction the recipient does not sequence credits; credits are applied asynchronously
  `[READ :347-353]`.
- **Equivocation**: "if a FastPay user equivocates, current operations may fail, and the funds present on the
  users account may become inaccessible" `[READ :313-315]`. No recovery.
- Solvency is Theorem 5.1; redeemability and availability are Propositions 5.2 to 5.4 `[READ :619-664]`.
- **What it could not do** (§8) `[READ :1066-1082]`: "authorities do not need to reach consensus on the state of
  their databases ... various system maintenance operations are harder to implement": checkpointing "cannot be
  straightforwardly implemented without consensus"; committee and key rotation have "no natural point that
  guarantees they all update their committees at the same logical time"; "our proofs of liveness under
  asynchrony presume that transfer orders and certificates that were once valid, will always be valid."
  Fees are not designed (§8 suggests a prepaid service account).
- Measured `[READ :740-765, :817-824, :903-915, :978-986]`: single-core shard about 4,000 tx/s; 160,000 tx/s
  with 4 authorities at 48 shards (m5d.metal, load injected over the local interface, no storage persistence);
  about 80,000 tx/s with 20 authorities at 75 shards; confirmation latency under 200 ms (US West client) and
  about 50 ms (UK client) against lightly loaded authorities. Transfer order 146 B; certificate **819 B** for 8
  Ed25519 signatures (7 authorities + sender). The authors list these as best-case laboratory numbers
  `[READ :1042-1052]`.

### 2.2 Astro (Collins, Guerraoui, et al., DSN 2020, arXiv 2004.13184)

- Per-client exclusive logs ("xlogs") replicated by Byzantine reliable broadcast, f < N/3 `[READ
  2004.13184.r.txt:192-282, :308-328]`. A client submits through one representative replica. "if the spender
  client proposes two conflicting payments (double-spending) under BRB, it is possible that no payment will ever
  execute" `[READ :303-305]`.
- **Two versions** `[READ :459-544]`: Astro I = Bracha broadcast, MAC-authenticated links, **no signatures**,
  O(N^2) messages, has totality. Astro II = signed acknowledgements gathered into a COMMIT certificate, O(N)
  messages, no totality, so it needs f+1 signed CREDIT messages as a "dependency certificate" to stop a partial
  payment attack; those certificates also carry payments across shards.
- Measured `[READ :734-800, :930-950]`: 4 EC2 regions in Europe, no sharding. At the smallest size (the axis starts at
  N = 4): BFT-SMaRt just over 10K payments/s, Astro I 13.5K, Astro II 55K. At N = 100: BFT-SMaRt 334, Astro I 2K (6x), Astro II 5K (16x).
  Astro II latency about 200 ms average before saturation; consensus baseline sub-second with p95 1.3 to 1.5 s.
  Sharded Smallbank, 4 shards of 52 replicas: Astro II about 20K payments/s at about 200 ms, baseline just above
  4K with the cross-shard step omitted. Both Astro variants under 3.5K lines of Go.
- No checkpointing or reconfiguration in the main design (an appendix sketches reconfiguration; I did not read it).

### 2.3 Sui Lutris (Blackshear et al., CCS 2024, arXiv 2310.18042) and Mysticeti-FPC (in arXiv 2310.14821)

**Model.** `[READ 2310.18042.r.txt:240-260, :782-790]` n validators per epoch, f < n/3 statically corrupted per
epoch, asynchronous links; partial synchrony only through the consensus engine (Bullshark).

**Objects.** `[READ :323-342]` Read-only, owned (one address signs; "a single transaction cannot use objects owned
by multiple addresses"), shared (anyone; "by virtue of having to support multiple writers ... require a consensus
protocol"). (ObjID, Version) is the unit that must not be equivocated `[READ :347-350]`. "transactions forgo
consensus if they only access owned objects" `[READ :379]`.

**Protocol.** `[READ :496-534, :577-609]`
1. Client signs; 2. every validator prevalidates, **locks all owned inputs** in its `OwnedLock` table, signs;
3. client aggregates 2f+1 signatures into a certificate; 4. client sends the certificate back; 2f+1
acknowledgements = finality; owned-only transactions execute immediately; 5. all certificates go to consensus;
shared-object transactions execute after sequencing; 6-7. effects certificate; 8. checkpoint.
- Finality within 2 network round trips `[READ :294]`. "the result of execution is only known a-priori for owned
  object transactions" `[READ :292-293]`.
- The prevalidation step doubles as the **spam and fee filter**: "This prevalidation step makes sure that only
  transactions with gas are forwarded to the resource-heavy consensus protocol"; "Sui Lutris leverages this
  mechanism to force clients to lock gas objects" `[READ :502-526]`. DAG protocols "simply order bytes" and
  cannot do this themselves `[READ :503-505; and §8]`.

**The equivocation lock.** `[READ :112-117, :139-147, :624-631]` "consensusless protocols are sensitive to client
bugs as equivocations lock the assets forever"; "A misconfigured client (e.g., underestimating the gas fee or
crash-recovering) risks deadlocking its account"; "equivocation is often the result of a misconfigured wallet due
to poor synchronization between gateways or poor gas predictions, leading to re-submissions." Sui's mitigation:
the lock lasts until the end of the epoch; "The current epoch length for our production system is 24h."
Theorem 6 (client-perceived starvation freedom) is exactly "a correct user can eventually obtain an effect
certificate ... at epoch e' > e" `[READ :1167-1178]`. The current Sui documentation still describes the
mechanism: if F+1 validators sign one transaction and another F+1 sign a conflicting one, the object "and all the
other inputs to both transactions" are equivocated for the epoch `[READ, doc claim: Sui docs
object-package-versions.md excerpt, dl/web/search-sui2.txt]`.

**Protocol complexity from two paths.**
- Two paths touching the same object need a shared lock table on every validator `[READ :535-541, :577-585]`.
- Checkpoints must be built after the fact from consensus output, waiting until the set is causally complete
  `[READ :669-685]`.
- Reconfiguration is the hard part `[READ :701-729]`: "The main challenge ... is the race between committing
  transactions and constructing checkpoints"; "it is hard to establish a set of committed transactions on the
  consensus-less path." Solution: four steps; the old committee **stops signing and locking**, then stops
  accepting certificates, each validator sends End-of-Epoch when everything it processed is sequenced, the epoch
  closes after 2f+1 such messages plus one checkpoint; validators then "(i) drop the temporary lock stores, and
  (ii) roll back the execution of any transaction that did not appear in any checkpoint so far" `[READ
  :743-774]`. Client-perceived safety across this is Theorem 2 `[READ :986-1002]`; system safety Theorem 1
  `[READ :968-973]`.
- Mysticeti-FPC has the same race and solves it with an epoch-change bit that pauses the fast path `[READ
  2310.14821.r.txt, §IV-D]`. Fast-path execution there can be reverted at epoch change if only one validator saw
  enough votes (Fig. 6) `[READ §IV-B]`.

**Usage.** `[READ 2310.18042.r.txt:161-189]` 107 validators, May 2024. "about 64% of transactions used the fast
path, with peaks reaching 98% ... in some rare days where traffic is dominated by more traditional DeFi and Oracle
applications, the rate ... drops to 1%-2%." The peak day (65 M certificates, 27 July 2023) was an on-chain game.
A 2026 study of 2025 mainnet data finds that 10 to 50 % of USD-denominated value flows through sequentially
constrained (shared-object) paths, and that DeepBook participates in 87.3 % of application-level write conflicts
`[READ 2607.26691.r.txt: abstract and :84-88, :537, :624]` (I read the abstract and the findings lines, not the
method).

**Measured.** `[READ 2310.18042.r.txt:1228-1257, :1340-1365]` AWS m5d.8xlarge, 13 regions. Sui Lutris: 5,000
cert/s at 10 or 50 validators and 4,000 cert/s at 100, latency under 0.5 s. Bullshark baseline in the same
codebase: 4,000 / 4,000 / 3,500 cert/s at about 3 s. With 100-transaction bundles: 150,000 ops/s under 0.5 s at
100 validators. With 1 or 3 crashed validators of 10: Bullshark about 5 s and 7.5 s; fast path still under 0.5 s
("up to 15x").

**Mysticeti-FPC.** `[READ 2310.14821.r.txt, §III end, §IV, §VII-D]` Validators vote for owned-object transactions
*inside their consensus blocks*; "This eliminates the need for additional protocol messages and for validators to
individually sign each fast-path transaction." Execution after one round of 2f+1 votes; finality after 2f+1
certificate patterns or a commit. Measured against Zef (no privacy), fault-free: both about 0.25 s at low load;
Zef tops out at 20K TPS (small network) and 7K (larger) at 0.5 s; Mysticeti-FPC 175K and 80K under 0.5 s.
Mysticeti-C (the consensus) in a 137-validator production-like deployment at 5,000 TPS: p50 650 ms, p95 975 ms,
against Bullshark's 2.89 s and 4.6 s (Table I) `[READ :1808-1814, :1883-1885]`. The paper also records that "no
Byzantine faults involving equivocation have been observed on the Sui mainnet" by validators `[READ §VIII]`.

### 2.4 What Sui did in production in 2025 and 2026: merged the fast path into consensus, then turned it off

Sources are Mysten's own blog, pull requests, release notes, source and documentation.

1. **July 2024**: Mysticeti-C replaced Bullshark on mainnet `[READ 2310.14821.r.txt:1827-1828; READ, doc claim:
   sui-mysticeti-v2.md]`. The consensus-less path remained the Sui Lutris one (client-collected BLS certificates,
   "Quorum Driver").
2. **November 2025, "Mysticeti v2"** `[READ, doc claim: dl/web/sui-mysticeti-v2.md, published 2025-11-06]`:
   "This version integrates transaction validation directly into the consensus process." The pre-consensus vote
   "also supports the 'fastpath' ... The downside, however, is that this pre-consensus step adds significant
   compute cost for the validation of each transaction and increases latency for non-fastpath transactions as
   well." Quorum Driver "was necessary for the original, consensus-less fastpath, [and] came with a high CPU
   cost—at least two-thirds of validators (by stake) had to sign every transaction—and heavy bandwidth usage, as
   each transaction was broadcast twice." Replacement: the client submits to **one** validator; validators "sign
   transaction validity as part of consensus block signing, batching multiple transactions together"; explicit
   votes only for rejections. Measured on Mysten's and partners' full nodes: about 1.00 s → 0.65 s (Asia) and
   0.55 s → 0.40 s (Europe). Listed as future work: "prevent owned-object 'deadlocks' at the protocol level."
3. **24 November to 30 December 2025**: PR #24420 "Use TransactionDriver 100%" (merged 2025-11-24) and PR #24742
   "Remove Quorum Driver and migrate to Transaction Driver" (merged 2025-12-30): "Disable validator RPC handlers
   for signing transactions and submitting transactions with aggregated validator signatures. Transaction
   submission using Quorum Driver or similar logic will no longer work." `[READ: GitHub API, dl/web/pr-24420.json,
   pr-24742.json]`. Shipped in release mainnet-v1.63.3 (2026-01-14, protocol version 107) `[READ:
   rel-mainnet-v1.63.3.json]`.
4. **1 January 2026**: PR #24676 "Disable Owned Object Locking" merged. Release note: "Protocol: Move owned object
   locking from pre-consensus to post-consensus. This will prevent owned objects from getting locked until epoch
   change. **Fastpath execution gets disabled along with this change as well.**" `[READ: pr-24676.json]`.
   In source: `disable_preconsensus_locking: bool` with the comment "If true, disable pre-consensus locking for
   owned objects. All transactions go through consensus, and owned object conflict detection happens
   post-consensus via lock acquisition", set to `true` in the `105 =>` arm for all chains (the neighbouring
   Nitro flag is the only thing gated on `chain != Mainnet`) `[READ code:
   dl/web/sui-protocol-config-lib.rs:953-957, :4831-4833; fetched from MystenLabs/sui main today]`. Mainnet ran
   protocol 107 by 2026-01-14, so the flag was live on mainnet by then `[INFERRED from the two READs; I did not
   find the release note for the exact 105 activation date]`.
5. **Current documentation** `[READ, doc claim: dl/web/sui-for-eth.md:127-129]`: "Consensus sequences every
   transaction on Sui before execution, including transactions that use only address-owned objects. **Sui has no
   separate fast path that skips consensus.** ... If 2 transactions use the same version of an address-owned
   object, only the first in commit order acquires the lock and executes." The word "fastpath" survives in the
   object-versioning page for inputs whose version the sender names instead of consensus assigning it
   `[READ, doc claim: sui-versioning.md]`.
6. **2026 follow-ups**: PRs #27200 and #27302 (July 2026, unmerged when fetched) delete the owned-object lock
   tables altogether and resolve conflicts from the objects table, because "at high TPS the lock table is the
   largest epoch-DB keyspace" `[READ: pr-27302.json]`. SIP-58 **address balances** (merged December 2025; shipped
   in release 1.72) replace UTXO-style coin objects with a per-address accumulator: "Deposits merge automatically
   ... No coin selection is required" `[READ, doc claim: Sui docs excerpt in dl/web/search-sui2.txt]`.
7. **A contradiction to flag**: a Sui marketing post of 2026-10-27 says "The fast path for owned objects still
   exists, and Mysticeti v2 narrowed the gap it was closing. Consensus-path latency dropped enough that most
   workloads no longer depend on bypassing consensus to feel fast" `[READ, doc claim: dl/web/sui-vs-solana.md:43]`.
   The code and the developer documentation say otherwise; I trust the code. The second sentence of the quote is
   nonetheless Mysten's own statement of why the path stopped mattering.

**Reading of the sequence** `[INFERRED]`: the deployed owned/shared split went through three stages in thirty
months: separate certificate path (2023) → votes inside consensus blocks (2025) → owned-object conflicts decided
by commit order (2026). What survives is the *object model* (declared inputs, sender-named versions for owned
objects, parallel execution, no version assignment for owned inputs), not the consensus bypass.

### 2.5 Stingray (Sridhar, Sonnino, Kokoris-Kogias, arXiv 2501.06531v1) — a proposal, built on the Mysticeti research codebase

- Motivation, in the authors' words `[READ 2501.06531.r.txt:239-246, :357-364]`: with Sui's fast path, conflicting
  transactions leave the object "locked until the end of the epoch"; "To avoid mistrusting users from locking
  each other's objects for a day, Sui restricts transactions to only contain objects from a single owner";
  "users on Sui frequently make mistakes, causing contention, which results in losing access for an entire day."
- Model `[READ :279-292]`: n = 3f+1, adaptive corruption, asynchronous. Safety is stated over the *union* of
  transactions executed by honest validators (Def. 3.3); liveness only for certified transactions whose owner
  does not equivocate (Def. 3.4).
- **Bounded counter** (Def. 4.1; Theorems 4.2, 4.3, 4.10) `[READ :406-488, :876-877]`: each validator may sign
  decrements up to a local budget η·Bal with η = (f+1)/(2f+1); because every certificate carries f+1 honest
  signatures, certified decrements cannot exceed the balance even if the owner and f validators are malicious.
  When budgets run out the owner sends a *version update* listing the certified transactions and each validator
  resets its budget to η of the remainder. So about half the balance can be spent concurrently per version, and
  the whole balance in O(log Bal) sequential points. The reason a CRDT is not enough: "any transaction in a
  blockchain system must pay for gas. This gas payment ... has a non-commutative comparison with zero" `[READ
  :abstract/intro]`.
- Multi-owner transactions and collective objects on the fast path can lock `[READ §5.3]`: owners overspending
  the budget, or two conflicting version updates. Recovery without consensus only "in optimistic cases"
  (version merge); otherwise **FastUnlock** `[READ §6]`: the owner collects 2f+1 UnlockVotes (each validator
  stops fast-path processing of that object and reports any certificate it holds), the resulting UnlockCert is
  **sequenced by consensus**, and whichever of the transaction certificate or the unlock certificate is sequenced
  first wins. Theorems C.1 to C.7 in the appendix (not read line by line). With an in-DAG fast path, validators
  can trigger the unlock themselves on seeing conflicting transactions ("Auto-Unlock").
- Measured `[READ :94-101, :1296-1332]`: AWS, 10 and 50 validators, 512-byte transactions, pings 50 to 250 ms.
  For a commutative load on one account: "20,000 tps in 0.5 seconds instead of 2 tps". For non-contended loads
  Stingray and Sui are the same: under 500 ms at 10–20K tx/s (50 validators) or 100K tx/s (10 validators).
- Stingray was not adopted. Sui's production answer to concurrent debits is SIP-58 address balances, implemented
  through consensus, a scheduler and a per-checkpoint settlement transaction `[READ, doc claim: Sui post-mortem,
  §4.3 below]`, not a consensus-free bounded counter `[INFERRED]`.

### 2.6 pod (Alpos, David, Mitrovski, Sofikitis, Zindros, arXiv 2501.14931v5, 2 January 2026)

- A different primitive, not a fast path. Replicas never talk to each other; each timestamps and sequence-numbers
  what it receives and signs (tx, ts, sn); clients read all logs and derive r_min, r_max, r_conf (median
  timestamp) and a past-perfect round `[READ 2501.14931.r.txt:intro and Defs 7-11]`.
- **Theorem 1** `[READ :743-750]`: partially synchronous network, β Byzantine and γ omission-faulty replicas,
  **n ≥ 5β + 3γ + 1**, EUF-CMA signatures: pod-core is a responsive secure pod with confirmation within 2δ,
  past-perfection within δ, and β-accountable safety. No total order ("Necessarily, this construction achieves
  weaker properties than a total-order broadcast protocol").
- Payments are a conjecture in the paper: "we conjecture that consensusless payment systems, such as Fastpay, can
  also be easily realized over pod" `[READ :related-work paragraph]`.
- Measured `[READ §5]`: Schnorr over secp256k1, t2.medium replicas in 7 AWS regions, writer in N. Virginia, reader
  in London (RTT 76 ms). With 1,000 replicas: 138 ms (reader assumes γ = n/3 omissions) and 375 ms (reader
  assumes β = n/5 Byzantine). Latency only; no throughput figure.
- The pod network's documentation (not the paper) says payments are ordered per account by nonce, that "at most
  one transaction can collect n − f attestations" per (account, nonce), that conflicting transactions at one
  nonce **lock the account**, and that a `recover(txHash, nonce)` precompile unlocks it `[READ, doc claim: Kagi
  excerpts of docs.v2.pod.network "Local Ordering" and "Recovery", dl/web/search-followups.txt and the search in
  my transcript; the pages themselves I could not fetch in full]`. I could not establish from a primary source
  whether that recovery uses consensus.

### 2.7 Linera and Zef

- Zef (Baudet, Sonnino, Kelkar, Danezis, arXiv 2201.05671): FastPay's model plus account lifecycle and opaque,
  unlinkable coins (commitments, NIZK, Coconut threshold credentials). Measured (abstract and evaluation excerpts
  only) `[READ: Kagi excerpt of the arXiv HTML in my transcript; not the full paper]`: regular transfers 20,000
  tx/s at 10 authorities and up to 6,000 at 50; anonymous payments about 50 tx/s under 1 s regardless of
  committee size, "3 orders of magnitude lower". Spending an opaque coin "reveals that a coin is spent from" an
  account `[READ 2201.05671.r.txt:477]`: the account stays public.
- Linera `[READ, doc claim: dl/web/linera-block-creation.txt]`: single-owner microchains use the FastPay round
  (propose block, validators vote "only if they have not voted for a different block on the same height", client
  forms a certificate). "clients must be carefully implemented so that they never propose multiple blocks at the
  same height. Otherwise, the chain may be stuck." And: "In the future, we anticipate that most users will use
  multi-user chains even if they are the only owners of their chains. Multi-user chains have two confirmation
  steps instead of one, but it is not possible to accidentally make a chain unextendable." I did not read the
  Linera whitepaper.

### 2.8 Summary of choices

| System | Owned-object path | What a self-conflicting client suffers | Reconfiguration / checkpoints | Status |
|---|---|---|---|---|
| Guerraoui / AT2 | secure broadcast per transfer | no liveness for that account, forever | not treated | paper |
| FastPay | consistent broadcast, client-held certificate, 1 round trip to finality | funds "may become inaccessible" | listed as open (needs consensus or synchrony) | paper + prototype |
| Astro | reliable broadcast via a representative replica | "possible that no payment will ever execute" | appendix only | paper + prototype |
| Sui Lutris (2023–2025) | certificate, 2 round trips | object locked until epoch end (24 h) | consensus sequences everything after the fact; four-step epoch change that pauses the fast path | **removed from mainnet, early 2026** |
| Mysticeti-FPC / Sui v2 (2025) | votes inside consensus blocks | same lock until epoch end | epoch-change bit pauses fast path | superseded by post-consensus locking |
| Sui (2026) | none: commit order decides | the later transaction simply fails | ordinary | production |
| Stingray | Sui's path + bounded counters + multi-owner | unlock in one consensus latency via FastUnlock | inherits Sui's | paper + research prototype |
| Linera | FastPay round per single-owner chain | chain "may be stuck" | delegated; steering users to 2-step multi-user chains | production (doc claim) |
| pod | no total order at all; per-account nonce | account locked; recovery precompile | not studied here | paper; network docs |
| CryptoConcurrency | 5 round trips; consensus only on real overspend | per-account consensus among owners | not treated | paper |

---

## 3. Latency and throughput: consensus-free versus consensus in the same system

| Source | Setup | Consensus-free | Consensus path | Tag |
|---|---|---|---|---|
| Guerraoui et al. §5 / AT2 | up to 100 processes, naive quadratic broadcast vs BFT-SMaRt | 1.5x–6x throughput, up to 2x lower latency | baseline | `[READ]`, no setup details published |
| Astro, Fig. 3–4 | 4 EU regions, N = 100 | Astro I 2K pps, Astro II 5K pps, ~200 ms | BFT-SMaRt 334 pps, sub-second | `[READ]` |
| Sui Lutris §7.2 | 13 AWS regions, 10/50/100 validators | 5,000/5,000/4,000 cert/s, < 0.5 s | Bullshark 4,000/4,000/3,500 cert/s, ~3 s | `[READ]` |
| Sui Lutris §7.3 | 10 validators, 1 or 3 crashed | > 4,000 cert/s, < 0.5 s | 3,500 cert/s at ~5 s; 3,000 at ~7.5 s | `[READ]` |
| Mysticeti §VII | fault-free WAN | FPC ~0.25 s at low load; 175K/80K TPS < 0.5 s | Mysticeti-C p50 650 ms, p95 975 ms at 137 validators, 5K TPS | `[READ]` (different experiments) |
| Sui Mysticeti v2 blog | Mysten and partner full nodes, mainnet | old path (pre-consensus certificate): ~1.00 s Asia, ~0.55 s Europe | new path (validation inside consensus): ~0.65 s, ~0.40 s | `[READ, doc claim]` |
| Stingray §8 | 10 and 50 validators | one-account commutative load: 20K tps at 0.5 s | Sui on the same load: 2 tps | `[READ]` |

The pattern `[INFERRED]`: the fast path's advantage is the consensus latency it skips. Against Bullshark (3 s) it
was 6x. Against an uncertified-DAG consensus that commits in three message rounds it is roughly 0.25 s against
0.4–0.65 s, and the separate certificate round trip that the fast path required made the *common* path slower.

---

## 4. Post-quantum signatures and the consensus-free path

What the papers say:
- Every client-driven design ships a **transferable certificate of 2f+1 signatures per transfer**: FastPay
  (819 B for 8 Ed25519 signatures; "For deployments using many authorities we can compress certificates by using
  an aggregate signature scheme (such as BLS)" `[READ 2003.11506.r.txt:754-760, :912-915]`), Astro II (COMMIT and
  CREDIT certificates), Sui Lutris (BLS-aggregated transaction certificate and effects certificate), Stingray
  (certificates, UnlockCert, EffectCert), Linera, CryptoConcurrency (commit certificate), pod (the reader
  collects α signed votes).
- The cost of signatures was already the binding constraint classically: Zef "has to verify and produce an
  increasing number of signatures, proportional to the throughput times the number of validators" and tops out at
  7K–20K TPS `[READ 2310.14821.r.txt §VII-D]`; Sui's Quorum Driver "came with a high CPU cost" `[READ, doc
  claim]`.
- Designs that avoid a per-transfer certificate:
  - **Astro I**: Bracha echo/ready over MAC-authenticated links, no signatures, O(N^2) messages `[READ
    2004.13184.r.txt:517-533, :473-476]`. No transferable proof, so no cross-shard transfer of trust.
  - **Mysticeti-FPC / Sui Mysticeti v2**: fast-path votes are fields of consensus blocks; one block signature
    covers all the votes in it `[READ]`.
  - **Guerraoui Fig. 4** is stated over an abstract secure broadcast and needs no certificate in the algorithm.
- Pastro additionally needs **forward-secure signatures** for reconfiguration without consensus `[READ]`.

Sizes `[INFERRED: arithmetic on the FIPS 204 / FIPS 205 parameter tables, which I did not re-read in this lane,
and on L10's 1,036-byte hash-based vote, READ L10-quantumglow/report.md:55]`. At n = 100, 2f+1 = 67:

| Signature | Per signature | 67-signature certificate |
|---|---|---|
| Ed25519 (FastPay) | 64 B | 4.3 KB |
| BLS aggregate (Sui Lutris) | 48 B total + bitmap | ~60 B |
| ML-DSA-44 | 2,420 B | **162 KB** |
| ML-DSA-65 | 3,309 B | 222 KB |
| Hash-based vote as in Quantumglow (L10) | 1,036 B | 69 KB |
| SLH-DSA-128s | 7,856 B | 526 KB |

A Sui-Lutris-style transfer needs two such certificates (transaction and effects) and each is rebroadcast to all
validators. There is no post-quantum aggregate signature without a SNARK over the signatures, and a per-transfer
proof would cost more than the consensus round it avoids `[INFERRED]`.

Conclusion `[INFERRED]`: with hash-based or lattice signatures the only fast-path shape that is affordable is the
one where votes ride inside consensus blocks. That shape is not "no consensus"; it is "early finality for
non-conflicting transactions inside the consensus DAG", and it is the shape Sui abandoned in favour of plain
commit order once consensus itself was fast. pqois's "hash-based votes and compact certificates" therefore
argues *against* a certificate-carrying owned-object path.

---

## 5. Sealed transactions and the consensus-free path

What the papers say:
- Validators validate **before** they sign or lock. FastPay: signature, no pending order, sequence number,
  balance `[READ 2003.11506.r.txt:319-325 and Fig. 2]`. Sui Lutris: objects exist, authorisation, no concurrent
  transaction on the same inputs, lock; and gas `[READ 2310.18042.r.txt:1053-1063, :502-526]`. Stingray: the
  validator needs δ to charge its budget. Guerraoui Fig. 4: `Valid` checks owner, sequence number, balance and
  dependencies.
- Privacy on the consensus-free path exists only as *partial* hiding with zero-knowledge proofs of validity:
  Zef hides coin values and unlinks coins but a spend "reveals that a coin is spent from" an account; the
  quasi-anonymous asset transfer of Albouy et al. (arXiv 2405.18072v2; abstract and §1 only read) leaks "no
  information ... regarding the receivers and amounts", i.e. the sender is public `[READ quasi-anon-at.r.txt:
  abstract]`.
- Hiding the spender has a price in synchronization: k-anon-AT has consensus number k (§1.4).
- The encrypted-mempool literature keeps the payer public for the same reason: TrX footnote 7, "some information
  about the transaction, such as the sender account, may need to stay public to ensure that the account has
  sufficient funds to pay the gas fees for the decryption" `[READ L16-landscape/txt/2025-2032.txt:718-719]`; L16
  found that "Every deployed system leaves the sender and the fee in the clear" `[READ L16-landscape/report.md:460]`.
- No paper I read combines a consensus-free owned-object path with transactions that stay sealed until a release
  event. I searched (Kagi, four queries on consensusless payments 2025–2026) and found none; that is an absence
  of evidence in a small search, not a proof.

My reasoning `[INFERRED]`, in four steps:
1. **A validator can lock only what it can name.** To lock an owned object for a sealed transfer, the conflict key
   (object id and version, or account and nonce) and the owner's signature over the envelope must be in the
   clear. That already reveals who is spending and which object; the seal hides only recipient, amount and
   payload.
2. **It cannot check what it cannot see.** Balance sufficiency, type rules and authorisation of the *content* are
   unknown at lock time. Either the sender attaches a zero-knowledge proof of validity against the object's
   current state (Zef's route, three orders of magnitude slower in Zef's own measurement), or the lock is taken
   on an unvalidated ciphertext and the object can end up locked for a transaction that opens as garbage. The
   second case is the equivocation lock in a new form: self-inflicted, but now also reachable by a wallet that
   merely encrypted the wrong thing.
3. **The latency argument disappears.** The fast path's benefit is finality *and* a known execution result before
   consensus. In pqois a sealed item opens when consensus on its round is reached. So the earliest moment the
   result of a sealed owned-object transfer is known is a consensus commit. All a fast path could give earlier is
   "this ciphertext will be included", which nobody downstream can act on.
4. **A fully hidden spender is on the ordered path by theorem.** If the design ever wants shielded transfers
   (nullifiers), the double-spend check is a DenyList non-membership proof, consensus number k.

So sealed lanes and a consensus-free owned-object path do not compose in any way that keeps the benefit of
either. Cleartext owned-object transfers could have a fast path; sealed ones gain nothing from it.

---

## 6. Asynchronous execution after ordering

### 6.1 The rules deployed chains use so that ordering does not admit a transaction that cannot pay

**Monad** (mainnet; primary sources: Category Labs "Monad Initial Specification Proposal" v2.0.1, 19 November
2025, and the Monad documentation).
- Asynchronous execution: "consensus block n includes the state root obtained by executing block n − k ...
  validity checks performed by consensus for block n must only depend on state_{n−k} and the static data of
  block n − k + 1 through block n" `[READ monad-initial-spec.txt:25-29, §1.2]`. k = 3 `[READ :133]`.
- **Reserve balance** `[READ §2.1.1 :55-63, §6 Algorithms 1–3 :262-390]`: a default 10 MON per account is
  reserved for fees. Consensus side: for each sender, the sum of `gas_limit × gas_bid` over its transactions in
  the last k blocks must not exceed min(reserve, balance at state n−k). Execution side: a transaction *reverts*
  if it would take any non-contract account below its reserve other than by paying gas. An "emptying" exception
  lets an undelegated account with no pending transactions in the last k blocks spend everything.
- **Fees are charged on the gas limit, not gas used** `[READ §5.2 :223-243]`: "Due to delayed execution, and to
  prevent denial of service speculative attacks ..., the fees have to be charged on the transaction's gas limit";
  payment on gas used "would have been a conditional payment under delayed execution".
- User-visible consequences `[READ §5.3 :245-257]`: a transaction can be "invalid for inclusion in a consensus
  block depending on the set of pending transactions", or "revert in execution if an account balance decreases
  beneath the reserve balance outside of gas payments"; for delegated (EIP-7702) accounts "all transactions are
  potentially affected".
- **Formal verification and the bugs it found** `[READ, doc claim: Category Labs formal-verification pages,
  dl/web/catlabs-frontier.txt and the reserve-balance proof page]`: the property proved in Rocq is *fee
  solvency*: "Any transaction accepted by consensus must be able to pay at least its gas fees when the
  transaction gets executed" (lemma `fullBlockStep`); 4 person-weeks in July 2025; the C++ execution-side check
  was later proved equivalent to the model; the Rust consensus-side check "has not been proven equivalent".
  Bugs found while proving: (1) the execution check looked only at the *sender's* balance, but a transaction from
  Bob can call a delegated account Alice and drain her below reserve, after consensus already admitted Alice's
  next transaction; (2) the emptying exception was too permissive around undelegation; (3) a design for a
  user-configurable reserve had a window between blocks n+K and n+2K in which consensus admits an unpayable
  transaction. And the stakes: "as of June 2026, if the sender's balance is found to be insufficient at the
  beginning of transaction execution, block execution aborts, thus halting the chain."
- Delayed Merkle root `[READ, doc claim: dl/web/monad-async-exec.txt:81-88]`: proposals carry the state root from
  D = 3 blocks ago; "Light clients can then query full nodes for merkle proofs of state variable values at block
  N−D"; "Any node with an error in execution at block N−D will fall out of consensus starting at block N."

**Ethereum EIP-7886 "Delayed execution"** (D'Amato, Wahrstätter; created 2025-02-18; status **Stagnant**)
`[READ dl/web/eip-7886.md]`: the header carries the pre-state root and the *parent's* execution outputs. Static
validation against the pre-state: signatures, nonces sequential per sender, and "Senders MUST have sufficient
balance to cover maximum possible gas fees plus transaction value", tracked across the block. Execution
**pre-charges the maximum fee** to every sender up front. If the declared `gas_used` does not match, the block
stays valid but its execution is reverted wholesale and the proposer loses execution rewards. The EIP names the
resulting hazard: a reverted block's data is still stored by everyone, "a potential attack vector where malicious
actors could attempt to place large amounts of data on-chain at a reduced cost"; the answer given is that it
costs the proposer its rewards.

**Solana SIMD-0290 "Relax Fee-Payer Constraint"** (Fitzgerald, Mumei, Anza; created 2025-05-29; status
**Accepted**, feature key assigned) `[READ dl/web/simd-0290.md]`. Today "if a transaction with an invalid
fee-payer is included in a block, the entire block is rejected", which "forces block-validation to be
synchronous". The change: such a transaction "may be included in a block, but it must not be executed" and
"will count [its] requested, or default, cost units towards block limits", so that it is "strictly cheaper to
process invalid fee-payer transactions". The considered alternative, "some sort of fee-payer lock up/bonding
mechanism", was rejected as "more complex". Acknowledged cost: "Transactions that are unable to pay fees may be
included in blocks"; a malicious leader can fill a block with them. Companion SIMD-0083 removes the rule that
conflicting transactions in one entry invalidate the block `[READ: Kagi excerpt]`. I did not verify whether
either feature is activated on mainnet.

**Sui** `[READ, doc claim: sui-tx-lifecycle.md, sui-consensus.md, sui-mysticeti-v2.md]`: execution is after
commit. The filter is a validity vote by every validator on each transaction as blocks are referenced
(signature, inputs exist and are usable by the sender, gas budget covered); "more than one-third of votes by
stake can deny a transaction"; a committed block's transaction executes only if it gathered enough accept votes.
Before 2026 the same filter was the pre-consensus certificate with the gas object locked (§2.3).

**Aptos** `[READ: Kagi excerpts of aptos-core aptos-vm/README.md and AIP-123, not the files]`: each transaction
runs a prologue at execution time (sequence number, authenticator, balance for gas); "If prologue checks fail,
transaction is discarded and there are no updates to the blockchain state." So an ordered transaction that cannot
pay occupies block space for free. Block-STM (arXiv 2203.06871v3) is the engine: optimistic parallel execution
against the block's preset order; up to 110K tps (Diem benchmarks) and 170K tps (Aptos benchmarks), "20x and 17x
improvement over the sequential baseline with 32 threads"; 50K and 80K tps on a contended workload `[READ
2203.06871.r.txt: abstract; I did not read the algorithm sections closely, they do not bear on admission]`.
Zaptos (arXiv 2501.10612) executes optimistically on proposal and piggybacks state certification on consensus
`[READ: Kagi excerpt of the arXiv HTML only]`.

### 6.2 Measured benefit

- Monad's argument is a budget, not a measurement: interleaved execution gets "roughly 100ms" of a 12 s Ethereum
  slot ("1% of the block time"); asynchronous execution gets the whole block time `[READ, doc claim:
  monad-async-exec.txt:53-73]`.
- Ethereum researchers' estimate: "stateRoot calculation itself accounts for approximately half of time spent by
  all consensus participants working at the tip" `[READ: Kagi excerpt of ethresear.ch "Delay stateRoot
  Reference"]`.
- Sui: moving validation into consensus and executing after commit cut end-to-end latency 25–35 % (§2.4).
- Block-STM: 17–20x over sequential execution on 32 threads, which only matters once execution is off the
  consensus critical path `[INFERRED]`.
- I found no controlled before/after measurement of asynchronous execution alone on one chain.

### 6.3 Known problems

1. **Fee solvency under a lagged view is a subtle invariant, and violating it stops the chain.** Monad's three
   design bugs (above). Sui, 28–29 May 2026: three mainnet halts `[READ, doc claim: Sui Foundation post-mortem,
   dl/web/sui-halts-may2026.md]`. Release 1.72 introduced address balances. Two transactions "that hit the
   scheduler at the same time ... competing to spend the same funds from an address balance that cannot cover
   both": the scheduler cancels one with `InsufficientFundsForWithdraw`, but gas "smashing" then debited the
   same funds anyway; the per-checkpoint settlement transaction underflowed and every validator crashed. First
   outage about 6.5 h. The interim fix missed the case where another cancellation reason masks the error; second
   halt. Third halt: validators restarted, DKG for the random beacon lacked participation and "disabled itself as
   designed", but the failure was not persisted, the randomness-dependent queue never drained and the epoch could
   not close. Lessons in Sui's words: "gas charging deserves the same care ... as the Move VM or Mysticeti
   consensus", and "the system lacks a defense-in-depth layer ... that would let a validator skip or restart any
   input that has caused it to crash".
   Note what the first bug is: **concurrent debits against one balance, admitted before execution**. That is the
   non-I-confluent operation of §1.2, on the consensus path.
2. **Invalid transactions occupy ordered space.** Solana accepts this and prices it in block capacity; Aptos
   discards them unpaid; EIP-7886 can revert a whole block and keep its data; Sui Lutris built its pre-consensus
   step specifically to avoid it. With multiple concurrent proposers the same transaction can also be ordered
   several times; Sui Lutris counts "goodput" for that reason `[READ 2310.18042.r.txt:1219-1227]`.
3. **Fees must be charged on declared limits.** Monad §5.2; EIP-7886 pre-charges the maximum. Users overpay for
   over-estimated limits, and refunds are constrained.
4. **State-root lag.** Monad: light clients and bridges see verified state D = 3 blocks behind; the docs
   distinguish "finalized" from "verified" block states and tell developers "with significant off-chain financial
   logic (e.g. exchanges, bridges ...)" to mind the difference `[READ, doc claim: Kagi excerpt of Monad
   "Deployment Summary"]`. Ethereum's delayed-stateRoot proposal lists light clients, SPV and bridges as the
   affected parties `[READ: excerpt]`. An execution divergence is detected only k blocks later, by which time the
   ordering is final: the node "will fall out of consensus".
5. **Execution bugs become liveness failures, not rejected blocks.** Once ordering is final, a block cannot be
   refused for what its execution does. Deterministic crashes halt everyone (Sui, May 2026; Monad's statement).
6. **Encrypted transactions that open as invalid.** What the sources say: the envelope pays in the clear
   (Shutter's envelope "burns gas"; LUCID's ticket; EIP-8105's envelope) `[READ L16 report:70, :105, :114-117]`;
   TrX keeps the sender public for gas (footnote 7); FairyRing marks queued transactions expired if no key
   exists for the height `[READ L16 report:148]`. I found no formal treatment of "ordered, decrypted, then found
   invalid" as a property with a theorem; the nearest machine-checked statement is Monad's fee solvency, which is
   about cleartext transactions.

### 6.4 What this implies for a sealed, asynchronously executed chain `[INFERRED]`

- The fee for a sealed transaction must be payable from information outside the seal: fee payer, maximum fee and
  a nonce in a clear envelope, debited at ordering time (EIP-7886's pre-charge), from a balance that sealed
  payloads cannot spend. Monad's reserve balance is the general version of "a balance execution may not touch";
  a *separate* fee balance debited only by envelopes makes the consensus-side check exact with no lag analysis,
  because nothing inside a not-yet-executed payload can reduce it. That is simpler than the reserve rule and
  avoids the EIP-7702-style bug class entirely. It is a design suggestion, not something a source proposes in
  this form; SIMD-0290 lists "fee-payer lock up/bonding" as the rejected-for-complexity alternative.
- A payload that opens as invalid executes as a paid no-op. It still consumed a ticketed lane, so tickets must be
  priced for that.
- pqois's ticketed lanes are already a pre-ordering admission step. Sui's history says such a step should be
  folded into consensus blocks (one signature per block), not run as a separate client-driven certificate round.

---

## 7. What pqois should adopt, with the theorem or number that justifies it

| # | Adopt / avoid | Justification |
|---|---|---|
| 1 | **No consensus-free fast path in version 1.** Order everything; decide owned-object conflicts by commit order. | Sui removed its fast path: `disable_preconsensus_locking` at protocol 105 `[READ code]`; docs: "Sui has no separate fast path that skips consensus". Mysticeti-C p50 650 ms vs FPC ~250 ms; removing the pre-consensus round cut latency 25–35 %. |
| 2 | **Keep the object model and static conflict declaration** (owned / shared / immutable inputs, sender-named versions for owned inputs). Use it for parallel execution and for needing no version assignment, not for skipping agreement. | Sui Lutris §3.1; what survived in Sui 2026. 64 % of Sui transactions touched only owned objects (peaks 98 %, troughs 1–2 %). |
| 3 | **Use I-confluence as the executor's and lane scheduler's rule, not as a consensus bypass.** A cell whose invariant is preserved under merge can be written by many transactions in one commit without serialising them. | Bailis Thm 1 (iff); Table 2 for which invariants qualify. This is where breadstuffs' coordination dial belongs. |
| 4 | **Balances and fees: single sequential debitor per balance, or reservations decided in commit order.** Never admit two debits against one balance on a pre-execution view without a rule that is proved. | Counter-decrement with a floor is not I-confluent (Bailis Table 2); Guerraoui Thm 1's single-owner step; Sui's May 2026 halts were exactly two concurrent withdrawals admitted before execution. |
| 5 | **Fee solvency as a stated, machine-checked invariant**: "any transaction accepted by ordering can pay at least its fee when executed". Charge on declared limits. | Monad's `fullBlockStep`; three design bugs caught by the proof; "block execution aborts, thus halting the chain". |
| 6 | **Fee envelope outside the seal, pre-charged at ordering, from a balance payloads cannot spend.** | TrX fn 7; L16 (every deployed system leaves sender and fee in the clear); EIP-7886 pre-charge; §6.4. |
| 7 | **Per-transaction failure containment**: an ordered transaction whose execution faults becomes a deterministic paid no-op; it never aborts the block. | Sui post-mortem "What we learned"; Monad's halt-on-insolvency statement. |
| 8 | **State root lagging by a small fixed k, with a separate "verified" status** that bridges and light clients wait for. | Monad §1.2, k = 3; docs on block states. |
| 9 | **Avoid per-transaction 2f+1 certificates.** If early finality is ever added, put votes in consensus blocks. | 67 × 2,420 B = 162 KB per ML-DSA-44 certificate vs FastPay's 819 B; Mysticeti-FPC §III; Sui Quorum Driver's CPU and bandwidth cost. |
| 10 | **If a k-owner (multi-sig, shared-account) object type is wanted, let the owners order among themselves but keep the validators' one-per-sequence-number check.** | Guerraoui Thm 2 and §6 (account-order broadcast); CryptoConcurrency Thm 1 and its notarisation requirement. |
| 11 | **Treat revocation, nullifiers, ticket expiry and "never opened" as ordered-path operations.** | Frey–Gestin–Raynal Cor. 9 and Cor. 14; §1.6 claim 6. |
| 12 | **DKG and beacon must degrade without blocking epoch change**, and the degraded state must be persisted. | Sui's third halt (29 May 2026): DKG needs more participation than consensus; the unpersisted failure verdict stalled the epoch. |
| 13 | **Avoid any state where a client's own mistake locks its assets until a slow global event.** | Sui Lutris §3.5 and Thm 6 (24 h); Stingray §2 ("users on Sui frequently make mistakes"); Linera steering users to two-step chains; pod's recovery precompile. |
| 14 | If a later version wants concurrent spends from one account without ordering, the known construction is Stingray's bounded counter (budget (f+1)/(2f+1) of the balance per validator, O(log Bal) sync points), with an unlock that goes through consensus. | Stingray Def. 4.1, Thm 4.10, §6. Unadopted so far. |

---

## 8. Answer to the cold question

*Which operations provably need no consensus, what did the deployed systems that split owned from shared objects
pay for the split, and how do deployed chains make execution asynchronous after ordering without admitting
transactions that cannot pay; and given those costs, should a first version of pqois have a consensus-free fast
path at all?*

**Which operations.** Operations on objects whose non-monotone updates have a single sequential author: transfers
from single-owner accounts (consensus number 1, Guerraoui Thm 1), and more generally any transaction set that is
invariant-confluent (Bailis Thm 1): inserts, increments under lower bounds, unique-id generation by nonce,
set additions. The moment an object has k writers of a floor-bounded decrement it is a k-process consensus object
(Thm 2); the moment anyone must prove a negative about shared state (not revoked, not yet spent) it is a DenyList
with consensus number equal to the number of provers. The Byzantine constructions add two conditions the
shared-memory theorems do not show: a replica quorum must still enforce one message per (object, sequence
number), and liveness is promised only to an owner who never issues two.

**What the split cost.** Sui is the only system that ran it in production. It paid: a lock on the user's own
objects until the 24-hour epoch boundary whenever a wallet double-submitted; a signature from two thirds of
validators and two broadcasts for every transaction; a pre-consensus round that slowed shared-object transactions
too; a shared lock table between two paths; an after-the-fact checkpoint builder; and a four-step epoch change
whose proof exists because the fast path races the checkpoint. In 2025 it moved the votes into consensus blocks,
and at protocol version 105 (January 2026) it moved owned-object locking after consensus and disabled fast-path
execution. Linera is steering users from one-step to two-step chains for the same reason, and pod's network has
an account-recovery precompile. Stingray, the paper that fixes the lock, does so by calling consensus.

**How asynchronous execution keeps unpayable transactions out.** By making payability checkable from an old or
pre-state view: Monad reserves a fee-only slice of each balance, bounds in-flight fees against it at consensus
time and makes execution revert anything that would spend it, charging on gas limit, with the state root k = 3
blocks behind; EIP-7886 pre-charges the maximum fee against the pre-state; Solana's accepted SIMD-0290 gives up
and admits them unexecuted while charging block capacity; Sui has every validator vote on validity inside
consensus. The invariant is fragile enough that Monad proved it in Rocq and found three design bugs on the way,
and Sui's version of it failed in May 2026 and halted mainnet three times.

**Should pqois v1 have a fast path.** No.
1. The one deployment removed it, and said why.
2. With a three-round uncertified-DAG consensus the gain is about a quarter of a second, and the machinery made
   the common path slower.
3. Per-transfer certificates are 160 KB at ML-DSA-44; pqois has no aggregate signature.
4. A sealed transaction's result cannot be known before the consensus round that releases it, so sealed lanes get
   nothing from an earlier lock, and the lock needs the conflict key in the clear.
5. It doubles the surface that reconfiguration, the threshold key hand-off and the accountability evidence have
   to cover.

Keep what the split was *for*: declared owned/shared inputs so that execution is parallel and conflicts are
decided by commit order, and invariant-confluence as the rule for which shared cells need serialising. If
sub-consensus latency for cleartext owned-object transfers is wanted later, the only form compatible with
hash-based votes is early finality inside consensus blocks (Mysticeti-FPC), and that should wait until there is a
measured need.

---

## 9. What contradicts the pqois sketch

1. *"agreement only where operations conflict: owned objects need no total order"*. True as a theorem; abandoned
   in practice by the system that inspired the wording. The costs are in §2.3–2.4.
2. *"hash-based votes and compact certificates"* versus a certificate per owned-object transfer (§4).
3. *"ticketed lanes for user-level sealing"* versus consensus-free locking: a validator cannot lock or validate
   what is sealed, and the result is not known before release (§5).
4. *"asynchronous execution after ordering"* is not free: it needs a proved fee-solvency rule, fees outside the
   seal, per-transaction failure containment, and a stated state-root lag (§6).
5. *"a randomness beacon derived from the released keys" and "chain-owned threshold keys"*: Sui's third halt was a
   DKG/beacon failure at epoch change that blocked reconfiguration (§6.3 item 1).
6. *"Shapiro's grassroots protocols are the inspiration"*: the atomic-transactions paper has no fault-tolerant
   implementation; it leaves binary transactions "in limbo" under a faulty party and says k-ary ones need
   consensus among participants (§1.5). The inspiration supports "participants order their own state", not
   "validators can skip ordering".

---

## 10. What I did not read

- AT2 (1812.10844) beyond abstract, introduction and conclusion; its evaluation is "not shown" in the arXiv
  version.
- Astro's appendices (reconfiguration, pseudocode).
- Sui Lutris extended version (the algorithms and the reconfiguration contract); proofs of Lemmas 1–16 only
  skimmed for statements.
- Mysticeti outside the fast-path sections and the production table (lane D1 has the rest).
- Stingray's appendices (proofs of Theorems C.1–C.7, FastUnlock with a new transaction, gas handling in App. D.1).
- pod's proofs and the bidset protocol; pod network's "Local Ordering" page in full (excerpts only).
- Zef in full (abstract, evaluation excerpts and one leakage sentence).
- Linera whitepaper; Consensus on Demand (arXiv 2202.03756, downloaded, unread); FastSet (arXiv 2506.23395,
  abstract only: FastPay generalised to arbitrary "claims" with a weak-independence relation); "Breaking the f+1
  barrier" (arXiv 2301.10149, title only); ABC (Sliwinski–Wattenhofer).
- Alpos et al. on ERC-20 synchronization power (known only through Frey et al.'s citation).
- The full version of Frey–Gestin–Raynal (proofs of Thm 12, 13, Cor. 14).
- Lewis-Pye–Roughgarden beyond the statements of Theorems 7.2, 7.4 and 9.1.
- Pastro's protocol and proofs; Grassroots Flash beyond the abstract and comparison table; the quasi-anonymous
  asset-transfer paper beyond abstract and §1.
- Block-STM's algorithm and proofs (abstract and §1); Zaptos (excerpt); Aptos source (excerpts).
- Solana: SIMD-0083/0082/0159/0191/0297 texts (0290 read in full); activation status not checked; Alpenglow's
  treatment of execution (lane L10).
- Sui: the Notion design note linked from PR #24676 (private); `docs/objects_locking.md`; SIP-58 in full.
- Monad: the Rocq development itself (I read the prose summaries and the spec's algorithms); MonadBFT paper.
- The breadstuffs FLUID-MEMBERSHIP document itself (I verified its claims against the papers only).
- I did not use the semantic-scholar connector (it failed to connect in this session).

---

## 11. Files added to paperbin / WANTED

Added to `~/paperbin/` (each with a `pdftotext -layout` `.txt` beside it; none was present before, checked by arXiv id and by title words):

- `2019-guerraoui-kuznetsov-monti-pavlovic-seredinschi-consensus-number-of-a-cryptocurrency-1906.05574.pdf`
- `2018-guerraoui-kuznetsov-monti-pavlovic-seredinschi-at2-asynchronous-trustworthy-transfers-1812.10844.pdf`
- `2020-collins-guerraoui-et-al-astro-online-payments-merely-broadcasting-messages-2004.13184.pdf`
- `2020-baudet-danezis-sonnino-fastpay-bft-settlement-2003.11506.pdf`
- `2022-baudet-sonnino-kelkar-danezis-zef-low-latency-scalable-private-payments-2201.05671.pdf`
- `2024-blackshear-et-al-sui-lutris-broadcast-and-consensus-2310.18042.pdf`
- `2025-sridhar-sonnino-kokoris-kogias-stingray-fast-concurrent-transactions-without-consensus-2501.06531.pdf`
- `2026-alpos-david-mitrovski-sofikitis-zindros-pod-optimal-latency-generalized-consensus-2501.14931.pdf` (v5, 2 January 2026)
- `2022-gelashvili-spiegelman-xiang-et-al-block-stm-2203.06871.pdf`
- `2026-tsoi-sonnino-jovanovic-not-all-reads-are-conflicts-sui-write-only-2607.26691.pdf`
- `2022-sliwinski-vonlanthen-wattenhofer-consensus-on-demand-2202.03756.pdf` (unread)
- `2025-category-labs-monad-initial-specification-proposal-v2.0.1.pdf`
- `2023-tonkikh-ponomarev-kuznetsov-pignolet-cryptoconcurrency-shared-accounts-2212.04895.pdf` (copied from breadstuffs/pdfs)
- `2023-frey-gestin-raynal-consensus-number-allowlist-denylist-disc2023-2302.06344.pdf` (copied from breadstuffs/pdfs)
- `2021-kuznetsov-pignolet-ponomarev-tonkikh-pastro-permissionless-asynchronous-asset-transfer-2105.04966.pdf` (copied from breadstuffs/pdfs)

Not added: Mysticeti 2310.14821 (already in paperbin as `2025-babel-et-al-mysticeti-uncertified-dags-2310.14821.pdf`, added by another lane while I worked); Bailis (already there as `bailis2014-coordination-avoidance-database-systems.pdf`).

WANTED.md: nothing appended (no ePrint paper was needed).

Web captures kept in `D2-work/dl/web/`: Sui blog posts (`sui-mysticeti-v2.md`, `sui-vs-solana.md`,
`sui-halts-may2026.md`), Sui docs (`sui-tx-lifecycle.md`, `sui-for-eth.md`, `sui-versioning.md`,
`sui-consensus.md`), Sui PR and release JSON (`pr-24420.json`, `pr-24676.json`, `pr-24742.json`, `pr-27200.json`,
`pr-27302.json`, `rel-mainnet-v1.63.3.json`), `sui-protocol-config-lib.rs`, `simd-0290.md`, `eip-7886.md`, Monad
docs and Category Labs pages (`monad-async-exec.txt`, `monad-reserve-balance.txt`, `catlabs-frontier.txt`,
`catlabs-reservebal.txt`), `linera-block-creation.txt`, and the Kagi result files (`search-*.txt`).
