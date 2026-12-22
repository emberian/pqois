# 03. State and execution models

Survey lane C, written 2026-12-21. Scope: the data model, parallel execution, execution sharding, the
virtual machine, state growth, authenticated state structures and storage engines, the account and
key model, and incidents caused by the execution or state layer.

Already covered elsewhere, cited here and not redone:
`~/dev/pqois/docs/prior-art/D2-lit-consensus-free-async-exec.md` (consensus number of
asset transfer, the owned/shared split, Sui removing its fast path at protocol version 105, Linera,
Stingray, and the fee-solvency rules for asynchronous execution) and
`~/dev/pqois/docs/prior-art/report.md` sections 3.5, 5.4 and 5.5.

Tags: `[READ <source>, <where>]` I read the text; `[READ excerpt]` I read the passage a search
returned from the primary page, not the whole page; `[SEARCH]` a snippet of a secondary page;
`[RECALL]` from memory, not checked today; `[INFERRED]` my reasoning. Downloaded sources are in
`<scratch>` (written `dl/` below).

## 0. Answers in brief

1. **Data model.** Ten models are deployed or were built. They differ in what a transaction
   declares (nothing: Ethereum, Aptos, actors; everything: Solana, UTXO, cells, objects, notes),
   and in whether a contract call is synchronous (accounts, objects) or a later message (actors,
   microchains, notes across the private/public line). Declared exact inputs buy parallelism,
   determinism and easy deletion, and cost synchronous access to shared state.
2. **Parallel execution** has three working forms: client-declared access (Solana, Sui),
   optimistic re-execution (Aptos, Monad, Sei), and since 2026 a block-level access list published
   by the block builder (Ethereum EIP-7928, on testnets, mainnet tentatively 2027-01-26). All stop
   at state I/O, Merkleisation and hot shared state, including the chain's own fee cells.
3. **Execution sharding** in production means asynchronous messages and single-digit shard counts
   (NEAR 9; TON capped at 4 after a July 2026 incident). Atomic cross-shard commit (Radix Cerberus)
   has never run sharded and its successor drops it. Ethereum abandoned execution shards. Linera
   closed in 2026 before mainnet.
4. **Virtual machines.** EOF was removed from Ethereum's roadmap in April 2025; replacing the EVM
   with RISC-V is a forum proposal. RISC-V is the common target of provable VMs (CKB-VM, PolkaVM,
   zkVMs). The EVM has the best formal semantics. The failures of 2023 to 2026 were in code around
   the VM (caches, schedulers, decoders, fee charging), not in instruction semantics.
5. **State growth.** Ethereum's state was about 390 GiB in January 2026 and grows about 116 GiB a
   year; it is repricing state creation and has still not shipped expiry. Deposits per byte
   (Solana, Aptos, Sui, NEAR) put a price on state; only CKB's capacity-as-token gives a bound.
6. **State commitments.** Ethereum set Verkle trees aside for a binary hash tree (EIP-7864, Draft,
   hash undecided), citing post-quantum security. Solana moved to a lattice set hash that gives no
   per-account proofs. New storage engines (MonadDb, NOMT, QMDB, Firewood) all separate flat reads
   from Merkle pages.
7. **Accounts.** Every 2026 proposal separates address from key and tags the scheme. Ethereum's
   next headliner (EIP-8141) includes a hash-based verifier with 6,772-byte signatures; Aptos
   accepted SLH-DSA (7,856 bytes); Solana proposes ML-DSA-44 (2,420 bytes plus a 1,312-byte key).
8. **Incidents.** Sui halted in November 2024, January 2026 and three times in May 2026; Cardano
   split in November 2025; Radix halted for 254 hours in 2026 over a VM authorisation flaw; TON's
   shard test failed in July 2026. One implementation gives halts, several give splits.
9. **Post-quantum.** State commitments are cheap to make hash-only. The cost is signature bytes
   per transaction (2.4 to 7.9 kB), which favours stored keys, few signers per transaction, and
   later aggregation into hash-based proofs. Miden is the only system found that is hash-based
   end to end, and it is not yet public.
10. **The cold question** (section 11): no deployed chain executes in parallel, proves state with
    hashes only and bounds growth. The nearest design is cells or objects with declared inputs
    under a binary hash tree with a per-byte deposit; it gives up synchronous calls into shared
    state. A block-level access list from the first executor is the 2026 addition worth taking.

## 1. The data model

Each model fixes four things: what a transaction must declare before it is ordered, where two
transactions collide, whether one contract can call another and see the result inside the same
transaction, and what object a light client or a prover checks.

### 1.1 Global accounts with undeclared access (Ethereum)

How it works. State is a map from address to (nonce, balance, code, storage). A transaction names a
sender (by signature), a nonce, a gas limit and a call target. What it reads and writes is decided
by running it. Calls between contracts are synchronous and atomic. `[RECALL]`

- Declared: nothing about state. EIP-2930 access lists exist but "are not enforced"
  `[READ dl/eip-7928.md:20]`.
- Contention: discovered at run time; any transaction can touch any slot. The per-sender nonce
  makes one account a sequential writer.
- Composability: free and synchronous. This is the property every other model gives up part of.
- Light client: a Merkle-Patricia branch per account, "in the average case, close to 3 kB"
  `[READ dl/eip-6800.md:20]`, against a state root that a sync committee (BLS12-381) signs `[RECALL]`.
- 2026 state: Glamsterdam adds a block-level access list computed by the block builder after
  execution (section 2.3), so the declaration moves from the user to the block. State tree change
  (binary tree, EIP-7864) is still a draft with no fork assigned (section 6).
- Post-quantum: one secp256k1 signature per transaction today (65 bytes, key recovered). The
  account model itself is neutral; the cost is in the authorisation layer (section 7).

### 1.2 Accounts as files with declared access (Solana)

How it works. An account is a byte buffer with an owner program; programs hold no state of their
own. A transaction lists every account it will touch, each flagged read-only or writable, and the
runtime takes read and write locks from that list. Cross-program invocation is synchronous. `[RECALL]`

- Declared: every account, with mode. Costs: address bytes in the transaction (32 bytes each inline;
  a proposal of 2026-11-30 raises the v1 transaction limit from 4,096 to 8,192 bytes "to make room
  for up to 128 accounts", because "128 addresses alone consume the entire 4096-byte limit"
  `[READ dl/simd-0742.md, Summary and Motivation; status Draft]`), and a lock limit (proposals to
  raise it to 96 and 128 exist `[READ SIMD index: 0596, 0743 file names only]`).
- Contention: write locks on popular accounts. The runtime caps compute units per writable account
  per block so that one hot account cannot fill a block, which gives per-account fee markets
  `[RECALL; SIMD-0306 "raise account CU limits" exists, file name only]`.
- Composability: synchronous and atomic inside one transaction, bounded by call depth and by the
  account list fixed at signing time. A program cannot touch an account the signer did not list.
- Light client: weak. Since SIMD-0215 (status Activated) the "hash of all accounts" is a
  homomorphic lattice hash: BLAKE3 XOF to 2,048 bytes, read as 1,024 16-bit words, added and
  subtracted with wrap-around, then compressed to 32 bytes with BLAKE3
  `[READ dl/simd-0215.md:55-89, :215-219, read sections "Detailed design" and "Security
  considerations"]`. It replaced two Merkle-based hashes `[READ :32-37]`. A set hash of this kind
  supports incremental update, not a membership proof for one account `[INFERRED]`. So Solana chose
  cheap state commitment over provable state.
- Post-quantum: Ed25519 today. SIMD-0759 "Typed Transaction Signers" (created 2026-12-08, status
  Idea) proposes a v2 transaction format with typed signatures and ML-DSA-44 as the first extra
  scheme: 1,312-byte public key and 2,420-byte signature carried inline, address derived from
  scheme, key and bump `[READ dl/simd-0759.md, Summary, Motivation and the scheme table at :100]`.
  The lattice hash rests on a short-integer-solution style assumption plus BLAKE3, so it is not
  broken by Shor; the SIMD claims "128-bit collision security" classically `[READ dl/simd-0215.md:219]`
  and I did not find a quantum analysis.

### 1.3 UTXO and extended UTXO (Bitcoin, Cardano, Ergo, Fuel)

How it works. State is a set of unspent outputs. A transaction names the exact outputs it consumes
and creates new ones. In the extended form an output carries data and a validator script, and the
script sees the whole transaction. `[RECALL]`

- Declared: everything. Inputs are exact, so validation is a pure function of the transaction and
  the outputs it names, and the outcome and fee are known before submission (Cardano's two-phase
  validation charges only collateral on a script failure) `[RECALL]`.
- Contention: two transactions collide only when they spend the same output, and then exactly one
  wins and the other is invalid, not delayed. A shared contract state living in one output can be
  spent once per block per chain of transactions. This was Cardano's 2021–2022 "concurrency"
  problem for order-book and AMM designs; the workarounds are batchers (an off-chain party
  aggregates many users' orders into one spend) and, since the Vasil upgrade of 2022, reference
  inputs that let many transactions read an output without spending it `[RECALL: CIP-31, CIP-32,
  CIP-33]`.
- Composability: there are no calls. Composition is done by building one transaction that satisfies
  several validators at once, which is atomic but must be assembled off-chain against outputs that
  may be gone by the time it lands.
- Light client: Bitcoin commits to transactions per block and not to the output set, so a light
  client can check inclusion and not unspentness `[RECALL]`. Ergo commits to the output set in every
  header with an authenticated AVL+ tree and lets nodes validate from proofs without holding the
  set `[RECALL]`. Fuel adds "predicates", stateless scripts that guard an output and can be checked
  without touching state, and treats a contract as an output that a transaction must list as an
  input `[READ excerpt: Fuel docs, "Transactions on Fuel"; rest RECALL]`. Fuel Ignition is an
  Ethereum layer 2 `[READ excerpt: Fuel docs, "Fuel and Ethereum"]`; I did not establish its 2026
  usage.
- Post-quantum: the model is the friendliest to hash-only signatures, because an output is spent
  once, so a one-time or few-time signature key per output is natural, and because a "predicate"
  can be any verification program. The cost is that each input carries its own witness; a
  transaction with k inputs under k keys carries k signatures.
- Strongest version: Cardano's eUTXO with reference inputs and deterministic fees
  (Chakravarty et al., "The Extended UTXO Model", 2020 `[RECALL]`), and Ergo's committed output
  set with storage rent (section 5).

### 1.4 Objects (Sui) and typed resources (Aptos), both under Move

Sui. State is a set of objects with an identifier, a version and an owner (an address, another
object, shared, or immutable). A transaction lists its input objects; owned inputs are named with
their version, shared inputs by identifier. D2 §2.3–2.4 has the detail and the 2026 change: all
transactions are sequenced, owned-object conflicts are settled "first in commit order", and what
survives is declared inputs and parallel execution. `[READ D2 §2.4]`. Composability is synchronous
inside a programmable transaction block. Light clients check a committee-signed checkpoint and an
effects digest `[RECALL]`. In 2025–2026 Sui replaced coin objects for balances with per-address
accumulators (SIP-58), and the first version of that change caused the May 2026 halts
`[READ D2 §2.4 item 6, §6.3]`: the pure object model was inconvenient for money, and the repair
reintroduced an account-like shared balance with a concurrency bug.

Aptos. State is typed Move resources stored under addresses. A transaction declares nothing about
state; Block-STM finds conflicts at run time (section 2.2). To make that pay, Aptos had to redesign
its own hot data: improvement proposals titled "Parallelize Digital Assets (Token V2) minting"
(AIP-43) and "Parallelize Fungible Assets" (AIP-70) exist for that purpose `[READ AIP index, file
names; texts not read]`, and "aggregators" give a counter that many transactions can add to
without a read-write conflict `[RECALL: AIP-47]`.

- Contention in both: on shared objects or hot resources. Sui knows it before execution; Aptos
  learns it by aborting.
- Post-quantum: neutral in the data model. Aptos accepted AIP-137 (created 2025-12-09) adding
  SLH-DSA-SHA2-128s accounts with 7,856-byte signatures `[READ dl/aip-137.md: header, :70, :212]`.

### 1.5 Cells (Nervos CKB)

How it works. A cell is an output with four fields: capacity, lock script, type script, data. The
design splits "generation" from "verification": new state is computed off-chain by the client and
"packaged into transactions"; the chain only runs verification scripts over the proposed
transition `[READ dl/ckb-rfc0002.md:111-117]`. A cell's capacity is both its value in the native
token and the upper bound on the bytes it may occupy `[READ dl/ckb-rfc0002.md §5.1]`.

- Declared: inputs, outputs, and the code cells the scripts need (as dependencies) `[RECALL]`.
- Contention and composability: as in 1.3. Scripts of several cells run over one transaction; there
  are no calls into shared state.
- Light client: proof-of-work headers with a Merkle mountain range for sampled verification
  `[RECALL: RFC 0044]`. I found no committed live-cell set comparable to Ergo's.
- 2026 state: I confirmed only that the second hard fork ("Meepo", RFC 0051) and CKB-VM version 2
  with a `spawn` call exist `[SEARCH: nervosnetwork/rfcs 0049, 0050, 0051]`.
- Post-quantum: the lock script is arbitrary RISC-V code, so any signature scheme can be deployed
  as a lock without a fork. This is the cleanest scheme agility among deployed base layers
  `[INFERRED from the model; I did not verify a deployed hash-based lock today]`.

### 1.6 Records and notes with client-side proving (Aleo, Aztec, Miden)

How it works. Private state is a set of commitments ("records" in Aleo, "notes" in Aztec and
Miden). Spending one reveals a nullifier. The user executes the private part of a transaction on
their own device and sends a proof; the chain checks the proof, appends commitments and
nullifiers, and runs any public part itself. `[RECALL]`

- Declared: the proof fixes exactly which notes are consumed and created. Public parts declare
  nothing in advance.
- Contention: a proof is made against a snapshot. If the state it read has changed, the proof is
  stale. For single-owner private state this cannot happen; for shared public state it happens
  constantly, which is why these systems have two worlds (private, client-proved, single-writer;
  public, sequencer-executed) and one-way or deferred calls between them `[RECALL for Aztec's
  private-to-public enqueued calls and Aleo's finalize step]`.
- Composability: synchronous inside the private world for one user, asynchronous or one-directional
  across the boundary.
- State growth: the nullifier set can never be pruned, because spending must be checked against
  all past spends `[INFERRED; standard]`.
- Light client and prover: the chain is a proof-verifier; a light client checks one proof.
- 2026 state. Miden: an invite-only "partner mainnet" is live; "the network is temporary" and will
  be reset for public mainnet; during this phase "encrypted transaction data is shared with
  network validators" under threshold encryption `[READ excerpt: miden.xyz, "Miden Partner Mainnet
  Is Live"]`. Aztec (an Ethereum layer 2): transactions switched on 2026-03-31; "Alpha V5"
  2026-07-21; a critical proving-system vulnerability disclosed 2026-08-07 and fixed in "Tierra"
  v6.0.0 `[READ excerpt: aztec.network roadmap and network-status pages]`.
- Post-quantum: Miden is the relevant case, because its proofs are hash-based STARKs and its
  default account signature has been a Falcon-512 variant verified inside the VM `[RECALL; not
  checked today]`. Aleo and Aztec proofs use pairing-based commitments `[RECALL]`.

### 1.7 Actors: canisters (Internet Computer), contracts-as-actors (TON), promises (NEAR)

How it works. Each contract is an actor with private state. Contracts interact only by messages
that are delivered later: in a later round on the Internet Computer, in a later block and possibly
another shard on TON and NEAR. A call's result arrives as a callback. `[RECALL]`

- Declared: nothing; the receiving actor is the unit of isolation, so the scheduler needs no access
  list. Messages to one actor are processed one at a time.
- Contention: per actor. A popular contract is a sequential bottleneck by construction; TON's answer
  is to shard the contract itself (one wallet contract per token holder), and NEAR added "sharded
  smart contract support" in late 2025 (NEP-616) `[READ dl/near-dynresh.txt:29]`.
- Composability: asynchronous. There is no atomicity across calls; state is committed at each
  message boundary, so a failed downstream call must be undone by hand in the callback. This is the
  main developer cost and a recurring source of application bugs (re-entrancy across awaits)
  `[RECALL]`.
- Light client: the Internet Computer signs certified state with a threshold BLS key per subnet, so
  a client checks one signature against one public key and needs no headers `[RECALL]`. TON and
  NEAR give Merkle proofs against shard and block headers `[RECALL]`.
- Numbers (Internet Computer, 2026 docs): 4 GiB (wasm32) or 6 GiB (wasm64) heap and 500 GiB stable
  memory per canister; 2 TiB per subnet; subnets of 13 to 40 nodes; a cross-subnet call needs "an
  extra consensus round" `[READ excerpt: ICP developer docs, "Network overview" and "Resource
  limits"]`.
- Post-quantum: the actor model is neutral. The Internet Computer's light-client story depends on
  threshold BLS (pairings); replacing it with hash-based signatures loses the single-signature
  certificate (lane F of the prior-art report covers certificates).

### 1.8 Microchains (Linera)

One chain per user, with the user as sole block proposer and the validators as certifiers; shared
applications run on multi-owner or public chains and talk by asynchronous messages. D2 §2.7 covers
the protocol. New fact: **Linera ceased operations in 2026 before mainnet.** "We're very sad to
share that Linera has ceased operations. This comes down to funding." `[READ dl/linera-home.txt:6-7,
fetched 2026-12-21]`; a secondary source dates the announcement to mid-September 2026 `[SEARCH]`.
This is a funding failure and says nothing about the design. The design's own cost is the same as
1.7 (asynchronous composition) plus the single-owner lock-out risk D2 §2.7 records.

### 1.9 Agent-centric source chains with a validating DHT (Holochain)

Each agent keeps a private hash chain of its own signed actions and publishes entries to a
distributed hash table; the peers responsible for an address re-run the application's validation
rules and issue warrants against invalid authors. There is no global order and no global state.
`[RECALL]` Double-spend prevention needs an added countersigning step with chosen witnesses, which
is a consensus-number-k object in D2 §1 terms `[INFERRED]`. Holochain 0.7.x was released in 2026
`[SEARCH: holochain.org roadmap, "Latest: 0.7.2 (03 Dec 2026)"]`. It is the scale-free end of the
design space (cost per agent independent of total size) and it buys that by not offering a total
order, which pqois's ordered log needs for sealed transactions and shared state.

### 1.10 State as a recursive proof (Mina)

The chain is a constant-size recursive proof that some valid history leads to the current ledger
root; a verifier needs the proof and the root, about 22 kB `[RECALL]`. Application ("zkApp")
transactions are proved by the user against preconditions on account state, so concurrent users of
one account invalidate each other's proofs, the same staleness as 1.6; on-chain state per zkApp
account was 8 field elements and became 32 with the Mesa hard fork `[READ excerpt:
minaprotocol.com "Q1 2026 Mina Ecosystem Update"]`, which activated on mainnet on 2026-09-03
`[READ excerpt: Mina docs, "Mesa Fork Schedule"]`. Block producers still hold the full ledger and
archive nodes hold history; the constant size is the verifier's. Mina's proof system is recursive
over the Pasta curves with an inner-product argument, so it has no trusted setup and is not
post-quantum (discrete log) `[RECALL]`.

### 1.11 Data-model summary

| Model | Transaction declares | Collision | Cross-contract call | What a light client checks |
|---|---|---|---|---|
| Accounts (Ethereum) | nothing | any slot, found at run time | synchronous, atomic | Merkle branch (about 3 kB per account) under a signed root |
| Declared accounts (Solana) | every account, read or write | write lock on a listed account | synchronous within the listed accounts | no per-account proof (lattice set hash) |
| UTXO / eUTXO / cells | exact inputs and outputs | same output: one wins, other invalid | none; one transaction satisfies many validators | inclusion; unspentness only where the set is committed (Ergo) |
| Objects (Sui) | input objects, owned ones with version | shared object | synchronous in a transaction block | committee-signed checkpoint and effects |
| Resources (Aptos) | nothing | hot resource, found by abort | synchronous | Merkle proof (Jellyfish tree) under signed ledger info |
| Notes / records | consumed and created notes, by proof | stale proof on shared state | synchronous privately, deferred into public | one succinct proof |
| Actors | nothing | one actor at a time | asynchronous, no atomicity | subnet signature (IC) or shard Merkle proof |
| Microchains | chain owner signs its own blocks | none on single-owner chains | asynchronous | certificate per chain |
| Source chains + DHT | nothing global | not detected globally | none | none global |
| Recursive proof | preconditions on account state | stale precondition | limited | one constant-size proof |

## 2. Parallel execution

Three ways to run an ordered block on many cores are deployed. They differ in who supplies the
dependency information and when.

### 2.1 The transaction declares its access (Solana, Sui, Fuel, UTXO chains)

The scheduler builds a conflict graph from declarations before running anything.

- What it buys: no wasted work, deterministic scheduling, and admission control per contended
  object (Solana's per-account compute caps; Sui's shared-object congestion control). It also lets a
  validator refuse a transaction for a declaration fault without executing it.
- What it costs: bytes per transaction and a client that must know its footprint. A transaction
  whose footprint depends on state (a router choosing a pool) must over-declare or be simulated
  and may fail when the state moves.
- Pain observed. Solana's block format forbade conflicting transactions inside one entry, a rule
  that makes replay depend on the leader's scheduling; SIMD-0083 "Relax Entry Constraints" removes
  it (status Accepted, feature key assigned) `[READ dl/simd-0083.md, header and Summary]`. Sui's
  scheduler was the site of a mainnet halt on 2024-11-21 `[RECALL; see section 8]` and of the May
  2026 halts `[READ D2 §6.3]`. Write-lock contention on a few accounts has repeatedly produced fee
  spikes and failed-transaction spam on Solana `[RECALL]`.
- Inherent or implementation: the byte cost and the "must know your footprint" cost are inherent.
  The scheduler bugs are implementation.

### 2.2 Optimistic concurrency (Block-STM in Aptos; Monad; Sei)

Run everything speculatively against a multi-version store, validate each transaction's read set
in the preset block order, and re-execute on conflict.

- Block-STM `[READ ~/paperbin/2022-gelashvili-spiegelman-xiang-et-al-block-stm-2203.06871.txt:
  abstract, §1, §2 overview; not the algorithm listings or proofs]`: needs no declared write sets;
  uses the write set of an aborted run as the estimate for the next; "at most 30% overhead when
  the workload is completely sequential" `[:107]`; up to 20x and 17x over sequential at 32 threads
  on Diem and Aptos benchmarks (D2 §6.1 has the throughput figures). Block-STM v2 is the default
  engine on Aptos mainnet in 2026 `[SEARCH: Aptos Labs and Aptos Foundation posts]`.
- Monad `[READ dl/monad-parallel.txt:39-53]`: "tracking the inputs used while executing transaction
  2 and comparing them to the outputs of transaction 1"; results are "merged sequentially"; a
  re-execution usually finds its state already cached. The Monad specification itself says
  nothing about the parallel engine `[READ: grep of
  ~/paperbin/2025-category-labs-monad-initial-specification-proposal-v2.0.1.txt for
  "parallel", "optimistic"; only gas-table hits]`, so the engine is an implementation detail outside
  consensus, which is the point: optimistic execution does not change the transaction format.
- Sei: "the Giga executor ... runs EVM transactions ... in parallel with optimistic concurrency
  control", "on by default since v6.6" (2026-08-04); "under sustained contention, the engine may
  fall back to sequential execution with unchanged semantics"; the new consensus ("Autobahn") "is
  not active on Sei Mainnet" `[READ excerpt: docs.sei.io "What Is Sei Giga?", "Sei Giga for Node
  Operators", "Technical Specification", status dated December 2026]`.
- What it buys: unchanged transaction format and full synchronous composability.
- What it costs: wasted work under contention, a worst case equal to sequential plus overhead, and
  a gas limit that must be set for the sequential worst case because an adversary can build a
  fully dependent block `[INFERRED]`. It also pushes the chain's own bookkeeping into the conflict
  set: every transaction that pays a fee to one account or bumps one counter conflicts with every
  other. Aptos's aggregator and "parallelize" proposals (section 1.4) are the repair. The same
  problem is recorded for ember's own repositories in report.md §3.4 ("every turn writes a global
  system cell") and §3.5 ("every fee writes one global fee-well cell").

### 2.3 The block declares its access after the fact (Ethereum EIP-7928)

The block builder executes first and publishes, with the block, a block-level access list: every
account and storage slot touched and the post-transaction values, indexed by position in the block.
The header commits to its hash. Every other node can then load state in parallel, execute
transactions in parallel (each has its exact pre-state from earlier diffs), compute the state root
in parallel, or skip execution and apply the diffs.

- Source `[READ dl/eip-7928.md: abstract, motivation, size-constraint section, rationale and "BAL
  size considerations"; status Last Call, deadline 2026-11-01]`: "BALs enable parallel disk reads,
  parallel transaction validation, parallel state root computation and executionless state
  updates" `[:16]`. Average size "~92.1 KiB (compressed)" at a 60M gas limit, from "1000 mainnet
  blocks from October 2026" `[:546-559]`. "60-80% of transactions access disjoint storage slots ...
  The remaining 20-40% can be parallelized by having post-transaction state diffs" `[:540]`.
- Status: scheduled in Glamsterdam `[READ dl/eip-7773.md]`; live on Sepolia since 2026-10-06, Hoodi
  on 2026-12-15, mainnet tentatively 2027-01-26 and not confirmed `[READ excerpt: Ethereum
  Foundation blog 2026-09-17, 2026-12-01; ethereum.org Glamsterdam page updated 2026-12-02]`.
- What it buys: the user declares nothing, composability is unchanged, and validators (not the
  builder) get perfect parallelism. It also yields the state diff a prover or a stateless client
  needs.
- What it costs: about 90 KiB per block, and the builder itself gets no help. With
  proposer-builder separation that asymmetry is accepted.
- Fit with order-then-execute `[INFERRED]`: if execution lags ordering by k blocks, the first node
  to execute block n can publish its access list and diff, and the commitment to it can ride in
  block n+k next to the lagged state root. Everyone else verifies in parallel. This gets the
  benefit of 2.1 without asking the client to declare, at the price of one sequential-or-optimistic
  execution somewhere.

### 2.4 Where the speedups stop

- State access, not arithmetic. Monad built a database for this reason (section 6) and makes reads
  asynchronous so that parallel transactions do not block on disk `[READ dl/monad-db.txt:45-46]`.
  EIP-7928 lists "parallel disk reads" first. EIP-8037 splits gas into execution gas, which "meters
  all resources that benefit from parallelization" (including the disk write), and state gas, which
  meters only "the long term effect of growing the state" `[READ dl/eip-8037.md:411]`.
- Merkleisation. Ethereum researchers estimate state-root computation at about half of tip
  processing time (D2 §6.2).
- Hot contracts. Dependency chains through one pool or one token cap the useful parallelism; on
  Ethereum history the gain from parallel execution alone is small multiples, not tens `[RECALL:
  published analyses by execution-client teams; not re-read]`. EIP-7928's own figure is that
  20–40 % of transactions are not independent `[READ]`.
- The chain's own shared cells (fee sink, sequence counters, supply totals): see 2.2.

### 2.5 Post-quantum cost of each

None of the three depends on a cryptographic assumption. The relevant interaction is with
signature verification, which is itself embarrassingly parallel and for hash-based or lattice
signatures becomes a larger share of per-transaction work; and with declared access, where each
declared 32-byte identifier is small beside a 2.4–7.9 kB signature, so the byte argument against
declared access lists weakens on a post-quantum chain `[INFERRED]`.

## 3. Sharding and horizontal scale of execution

Three answers to "what does a transaction that touches two shards cost" are in the field:
asynchronous messages with no atomicity; an atomic commit across shards; and no execution
sharding at all (scale one machine, or move execution off the chain).

### 3.1 NEAR: Nightshade with stateless validation

One block per height carries one chunk per shard. A cross-contract call is a receipt executed in a
later block, whether or not the callee is in the same shard, so the programming model is the actor
model of 1.7 and there is no cross-shard atomicity to pay for. The original design relied on fraud
proofs and state rollback for validators that do not track every shard; that part was never
deployed. NEP-509 replaced it: "stateless validation, instead of the traditionally proposed
approach of fraud proof and state rollback. The fundamental idea is that validators do not need to
have state locally" `[READ excerpt: near/NEPs nep-0509.md abstract]`. Chunk producers hold the
shard's state and send validators a Merkle witness for each chunk `[RECALL]`.

- 2026 state `[READ dl/near-dynresh.txt:13-34, Near blog of 2026-05-20]`: shard count went 1 (2020)
  → 4 (2022) → 6 (2024, with stateless validation) → 8 (early 2025) → 9 "today", plus one private
  shard. Each increase needed a protocol upgrade. "Dynamic resharding", which splits a shard
  automatically "when it reaches a certain state size" in "1.5 epochs on average", was announced
  for the end of Q2 2026; I did not confirm that it shipped. An experimental fork "scaled well up
  until approximately thirty shards", and after changes "at least 70 shards ... not perfectly
  linear scaling, but close".
- Cost: every call is asynchronous; the witness for each chunk travels to its validators, so
  witness size bounds what a chunk may touch (NEP-584 exists to limit it further
  `[SEARCH: nep-0584 text snippet]`).
- Post-quantum: the witness is a hash-based Merkle proof, so stateless validation carries over
  unchanged. Signatures are Ed25519 `[RECALL]`.

### 3.2 TON: split-and-merge shardchains under a masterchain

Each contract is an actor; a workchain splits into shardchains by address prefix when load exceeds
a threshold and merges back when it falls `[READ excerpt: docs.ton.org "Blockchain sharding"]`.
Messages between shards are routed asynchronously and the masterchain commits shard block hashes
`[RECALL]`.

- 2026 state: a consensus upgrade on 2026-04-09 cut the block interval from about 2.5 s to about
  400 ms `[READ excerpt: docs.ton.org "How to adopt sub-second finality"]`.
- Pain. 2026-07-13: a scheduled mainnet benchmark meant to "split the network into 16 shardchains"
  degraded the network "after mainnet expanded beyond four shardchains"; root cause: "with four or
  more shardchains, inter-validator traffic ... exceeded 1 Gbit/s"; "a validator vote temporarily
  reduced the maximum number of shardchains from 16 to 4" `[READ dl/ton-2026-07.txt:7-14, TON
  post-mortem]`. So the system whose design promises unbounded dynamic sharding runs capped at four
  shards. 2025-06-01: masterchain block production stopped for 67 minutes from a bug in message
  queue handling introduced in August 2024 `[READ excerpt: TON incident report of 2025-06-02]`.
- Inherent or implementation: the traffic blow-up is an implementation and topology limit (every
  validator participating in every shard). The lesson that survives is that the shard count is set
  by validator networking long before it is set by the state model `[INFERRED]`.

### 3.3 MultiversX: state shards plus a metachain

A cross-shard transaction executes half in the sender's shard and half in the receiver's after
the metachain notarises the first half `[RECALL]`. The "Supernova" release reorders the pipeline:
"Validators first agree on the content of a block, then execute it"; rounds go from 6 s to 600 ms;
"the results are included in the header of a later block" `[READ excerpt: multiversx.com release
notes for Supernova v2.0.6]`. Patch releases "active from epoch 2238 (15 September 2026)" and
"epoch 2313 (3 December 2026)" show it live on mainnet by September 2026 `[READ excerpt:
multiversx.com releases; activation INFERRED]`. The project states cross-shard settlement "in about
2.4 seconds" `[SEARCH: multiversx.com front page]`. This is one more chain that moved to
order-then-execute in 2026 (add to D2 §6).

### 3.4 Internet Computer: subnets

Each subnet is its own replicated state machine of 13 to 40 nodes; a call to a canister on another
subnet is an asynchronous message that costs "an extra consensus round" `[READ excerpt: ICP docs,
"Network overview"]`. Capacity is 2 TiB of state per subnet, with a reservation charge above 750
GiB `[READ excerpt: ICP docs, "Resource limits", "Subnet selection"]`. Trust is per subnet: a
canister is as safe as the 13 nodes of its subnet, which is the price of this kind of horizontal
scale `[INFERRED]`.

### 3.5 Polkadot: from parachains to JAM

Parachains are separate state machines that exchange asynchronous messages. JAM replaces them
with "services" whose work is split into a stateless stage run off-chain by a small set of
validators and audited ("refine") and a short stateful stage run by everyone ("accumulate"), in
which services can interact synchronously `[RECALL of the Gray Paper's model; I did not re-read
it]`. Gray Paper v0.8.1 was released on 2026-11-16 `[READ excerpt: graypaper.com news]`; JAM has no
mainnet date as of November 2026 `[SEARCH]`. Smart contracts on the existing relay-chain system
("Revive", with both EVM and PolkaVM execution) went live on Polkadot on 2026-01-27 `[READ excerpt:
forum.polkadot.network, "Release of smart contracts on Polkadot"]`. JAM's split is the published
design closest to "do the heavy, parallel, stateless part off the critical path and keep only a
small sequential integration on-chain"; it is unproven in production. Its cryptography (Ed25519,
a Bandersnatch ring VRF, BLS) is not post-quantum `[RECALL]`.

### 3.6 Radix: Cerberus on paper, one shard in production

Cerberus commits a multi-shard transaction atomically by "braiding" the BFT instances of the
shards involved. It has never run sharded: "Radix mainnet runs Babylon, which a single, unsharded
instance of Cerberus secures" `[READ excerpt: radix.wiki, a community wiki]`. Current plan
`[READ dl/radix-hs.txt:83-125; community wiki quoting the developer and linking the RFC]`: the
foundation's 2024 roadmap put a sharded release ("Xi'an") in 2027; "that plan was dropped in
August 2026". The candidate implementation is a community project, hyperscale-rs, proposed in an
RFC of 2026-04-20; it "does not implement Cerberus", uses a HotStuff-2-style chain per shard, and
commits across shards in three steps without joint consensus: each source shard commits and sends
the destination "the state it needs, with a proof against the source block's certified state
root"; "a batch not fully provisioned before its deadline aborts everywhere". The developer's
stated reason for dropping braiding: it "makes shards co-dependent on each other". Two costs are
named: "every shard owning declared state runs the same transaction", and "cross-shard commitment
needs every transaction to declare up front which objects it reads and writes", for which the
project replaced the Radix Engine with its own virtual machine in August 2026. No release date.
Radix mainnet itself halted for 254 hours in 2026 (section 8).

### 3.7 Ethereum: execution sharding abandoned

Ethereum dropped execution shards in favour of data availability for rollups (the "rollup-centric
roadmap" of 2020; blobs in 2024; data-availability sampling in the Fusaka upgrade of December
2025) `[RECALL]`. Execution scale on the base layer is now pursued by raising the gas limit
(Hoodi's limit rises to 200 million with Glamsterdam `[READ excerpt: ethereum.org Glamsterdam
page]`), block-level access lists, repricing state creation (EIP-8037), and execution proofs
(EIP-8025 "optional execution proofs" is proposed for the fork after Glamsterdam `[SEARCH: Ethereum
Foundation zkEVM blog]`). Composition across rollups is asynchronous and has no base-layer
atomicity.

### 3.8 What cross-shard atomicity costs, and what failed

| Approach | Systems | Cost of a two-shard transaction | Outcome so far |
|---|---|---|---|
| Asynchronous messages, no atomicity | NEAR, TON, MultiversX, Internet Computer, Polkadot parachains, Linera | one extra block or round per hop; application-level rollback | deployed; shard counts stay small (NEAR 9, TON capped at 4 in July 2026) |
| Atomic commit across shards | Cerberus (paper), hyperscale-rs (in development) | declared read and write sets; every involved shard executes; abort on deadline | never deployed at scale |
| Stateless parallel stage plus small stateful stage | JAM | audit and data-availability machinery | specified, not live |
| No execution sharding | Ethereum, Solana, Sui, Aptos, Monad | none | the deployed high-throughput chains are all here |

What failed or was withdrawn: Ethereum's execution shards (never built); NEAR's fraud-proof
sharding (replaced before deployment); Cerberus as a sharded production system (unsharded for its
whole life; successor drops it); TON at more than four shards (July 2026); Linera (company closed
before mainnet). None of these refutes the idea of horizontal scale; together they say that every
team that tried protocol-level execution shards found the cost in a different place than the
state model: validator networking, witness size, tooling for asynchronous programs, or money.

## 4. The virtual machine and language

| VM | Shape | Used by | Formal semantics and verification available | 2026 state and pain |
|---|---|---|---|---|
| EVM | 256-bit stack machine, per-opcode gas | Ethereum, Monad, Sei, many others | The most studied: KEVM in K `[RECALL]`; an executable Lean 4 semantics of the EVM and block processing that "passes all 34,205 blockchain-test cases" of fixture release v20.0.2, with proofs about deployed bytecode at exact gas `[READ ~/paperbin/2026-baek-blanc-jaune-verifying-deployed-evm-bytecode-exact-gas-2610.19764.txt, abstract only]`; EquiVM `[paperbin 2607.26306, title only]` | EOF was removed from the Fusaka upgrade on 2025-04-28 `[READ excerpt: ethereum/EIPs PR #9703]`; its meta-EIP is Stagnant `[READ dl/eip-7692.md]`. A proposal to replace the EVM with RISC-V (Buterin, April 2025) is a forum post, in neither the Glamsterdam nor the next fork's list `[READ excerpt: ethereum-magicians thread; READ dl/eip-7773.md]` |
| sBPF | register machine derived from eBPF, JIT-compiled, compute-unit metering | Solana | formal models of the interpreter exist in the literature `[RECALL, not located today]` | version churn: a proposal of 2026-03-17 would disable deployment of versions 0 to 2 `[READ dl/simd-0500.md header; status Idea]`; the JIT program cache caused the 2024-02-06 halt (section 8) |
| Move | typed bytecode with linear resources and a bytecode verifier | Sui, Aptos | Move Prover (specification language, SMT back end) `[RECALL]` | two dialects that have diverged; verifier and runtime bugs have been found by outside auditors `[RECALL]` |
| WebAssembly | stack machine, metering by instrumentation or fuel | CosmWasm chains, NEAR, Internet Computer | the WebAssembly specification is itself formal and has been mechanised `[RECALL]` | floating point and resource limits need care for determinism; Polkadot moved its contracts from Wasm to PolkaVM |
| RISC-V family | standard ISA, cycle or gas metering | CKB-VM (Nervos), PolkaVM (Polkadot contracts and JAM), most general zkVMs | the official Sail model of RISC-V `[~/paperbin/2019-sail-isa-semantics-armv8a-riscv-cheri-popl19.pdf, title only]`; JAM's Gray Paper defines its machine formally `[RECALL]` | PolkaVM contracts live on Polkadot since 2026-01-27 `[READ excerpt]`; CKB-VM version 2 adds `spawn` `[SEARCH]` |
| Cairo | algebraic VM designed to be proved with STARKs | Starknet | a Lean verification of Cairo's algebraic representation `[~/paperbin/avigad-verified-algebraic-representation-cairo-cpp2022-2109.14534.pdf, title only]` | Starknet had a 9-hour outage with two reorganisations on 2025-09-02 after a major upgrade `[READ excerpt: starknet.io incident report summary]` |
| Miden VM | stack machine over a small field, STARK-proved, programs as Merkle trees | Miden | not established today | "native hash function is Poseidon2"; Falcon-512 verification is a library module `[READ excerpt: Miden docs, "Authentication"]` |

Points that matter for a new design:

- **Proving-friendliness is now a first-order VM requirement for Ethereum**, and the answer it is
  converging on is "prove a RISC-V execution of the EVM interpreter", with the state tree and hash
  as the larger cost: "over 50%" of prover time "is proportional to witness sizes"; with Poseidon
  "we can prove 2 million hashes per second on a laptop (compared to ~15,000 hash/sec for keccak)"
  `[READ excerpt: Buterin, "Long-term L1 execution layer proposal: replace the EVM with RISC-V",
  ethereum-magicians, April 2025]`. The price of an algebraic hash is its youth: "an ongoing
  Ethereum Foundation cryptography initiative" is "assessing its security properties"
  `[READ dl/eip-7864.md:19]`.
- **A change of bytecode format can fail on process alone.** EOF was agreed several times and still
  removed: "Risks to Fusaka timelines", "Technical uncertainty about impact", and "failures in
  ACD's prioritization process" `[READ excerpt: PR #9703 description by Tim Beiko]`.
- **Metering errors are a denial-of-service surface that keeps reopening.** Ethereum's 2016
  attacks used under-priced opcodes `[RECALL]`. Glamsterdam still carries a "State-Access Gas Cost
  Update" (EIP-8038), a "State Creation Gas Cost Increase" (EIP-8037) and an informational "Compute
  Gas Cost Analysis" (EIP-7904) `[READ dl/eip-7773.md]`. Monad reprices cold storage access to 8,100
  gas against Ethereum's 2,100 `[READ Monad spec .txt:156-160]`.
- **Determinism failures come from the edges of the VM, not its core**: a JIT cache (Solana 2024), a
  deserialiser (Cardano 2025), configuration (Holesky 2025), a reference check before any code
  runs (Radix 2026). Section 8.
- **For pqois** `[INFERRED]`: report.md §3.5 records that a Lean executor already produces state
  for 18 kernel effects. A fixed, verified effect kernel with no general-purpose VM is a real
  option that none of the surveyed chains took; the nearest relatives are Bitcoin Script and
  Cardano's native multi-asset ledger rules, which run without user code.

## 5. State growth, rent and expiry

### 5.1 What each system does

| Mechanism | System | Rule | Source |
|---|---|---|---|
| Price creation, never expire | Ethereum | EIP-8037 adds a cost per state byte "targeting an average state growth of 120 GiB per year at a reference block gas limit of 150M", metered as separate "state gas" | `[READ dl/eip-8037.md:17, :306-352; status Last Call, scheduled in Glamsterdam]` |
| Refundable deposit per byte | Solana | every account must hold a rent-exempt minimum; periodic rent collection is disabled (SIMD-0084, Activated); proposals of 2025-12-22 would halve the per-byte price to 3,480 lamports and then cut it to 696 because the price "has made state allocation cost more expensive ... than on competitors, with no compelling justification provided by real resource costs" | `[READ dl/simd-0084.md header; dl/simd-0436.md Summary and Motivation, status Idea; dl/simd-0437.md header]` |
| Refundable deposit per slot and byte | Aptos | "4000 octas per slot and 40 octas per byte", refunded on deletion | `[READ dl/aip-065.md:18-62; status Accepted]` |
| Deposit into a fund whose yield pays validators | Sui | storage fee paid once into a storage fund; most of it rebated when the object is deleted | `[RECALL]` |
| Balance locked in proportion to bytes | NEAR | "storage staking": an account must keep tokens in proportion to its state | `[RECALL]` |
| Capacity is the token | Nervos CKB | a cell's capacity bounds its bytes and "can only be utilized by one user at a time"; holding state forgoes the yield available to idle capacity, so "users pay for storage with a cost that is proportional to both space and time" | `[READ dl/ckb-rfc0002.md §5.1]` |
| Periodic rent with freezing or collection | TON, Internet Computer, Ergo | TON charges storage fees over time and freezes contracts that cannot pay; canisters burn cycles for memory, with a reservation charge when a subnet passes 750 GiB; Ergo lets miners charge long-unmoved outputs | `[RECALL for TON and Ergo; READ excerpt: ICP docs]` |
| Constant-size verifier state | Mina | section 1.10 | |
| Nothing | Bitcoin | the unspent-output set is unpriced beyond the transaction fee | `[RECALL]` |

### 5.2 Numbers

- Ethereum state: "As of January 2026, the current database size in a Geth node dedicated to state
  is ~390 GiB. After the increase in gas limit from 30M to 60M gas units, the average size of new
  state created each day more than tripled, from ~105 MiB to ~326 MiB. This results in an annual
  growth of ~116 GiB." At a 200M limit the extrapolation is "~387 GiB" per year
  `[READ dl/eip-8037.md:23-27]`.
- Ethereum history: since "partial history expiry" in July 2025 execution clients may drop
  pre-Merge block bodies and receipts, "300-500 GB less disk space" `[READ excerpt: lightclient's
  announcement notes]`. Rolling expiry as EIP-4444 specifies (stop serving history "older than
  14,299 epochs") is still a Draft `[READ dl/eip-4444.md header and abstract]`; "weak statelessness,
  rolling history expiry and state expiry are still in the research phase" `[READ excerpt:
  ethereum.org "Statelessness, state expiry and history expiry"]`.
- Bitcoin: 173,190,861 unspent outputs and about 11 GB on disk at block 892,385 (2025-04-14); 49.1 %
  of outputs held under 1,000 satoshi, attributed mostly to data-embedding schemes `[SEARCH:
  a secondary article quoting Mempool Research's UTXO Set Report]`.
- Internet Computer: 2 TiB per subnet (section 3.4).
- I did not find primary 2026 figures for Solana, Sui, Aptos or NEAR state size.

### 5.3 What has been painful

- **Ethereum's growth responds super-linearly to capacity**: "a 2× bump (30M → 60M) produced a
  roughly 3× jump in daily new state" `[READ dl/eip-8037.md:27]`. Pricing alone was not holding
  the line, hence a fork-level repricing.
- **Expiry has been researched for six years and not shipped.** The live proposals have shifted
  from expiring state to letting most nodes hold less of it ("validity-only partial statelessness":
  a node keeps four fields per externally owned account) and to the observation that expiry
  "primarily benefits builders" `[READ excerpt: ethresear.ch "A pragmatic path towards VOPS";
  "State Expiry: In-protocol vs. Out-of-protocol"]`. A 2026 post adds that native account
  abstraction makes partial statelessness harder, because validating a transaction may read any
  contract's storage `[READ excerpt: ethresear.ch "Why Decentralized State is important for
  Ethereum"]`. That is a direct interaction between section 7 and this section.
- **Deposits denominated in a volatile token mis-price storage.** Solana's own proposal says so
  (above). CKB's version of the same problem is that state capacity is the token supply.
- **Bitcoin's unpriced output set became a governance fight.** Bitcoin Core v30 raised the default
  relay limit for data-carrying outputs to 100,000 bytes on the argument that data in prunable
  outputs is better than fake spendable outputs in the unspent set `[SEARCH]`. A counter-proposal to
  restrict data by soft fork, BIP-110, began mandatory signalling at block 961,632 in August 2026
  and its fork "stalled after two blocks" `[SEARCH: two secondary newsletters; I did not read the
  BIP or a primary account]`.
- **Who stores history is unresolved everywhere.** Ethereum points to "archives, torrents and the
  Portal Network" `[READ excerpt: ethereum.org]`; Solana and Sui rely on operators' archives
  `[RECALL]`; Mina on archive nodes. No surveyed chain has a paid, verifiable history market in
  production `[INFERRED from what I found; lane on data availability may know better]`.

### 5.4 The models compared on boundedness `[INFERRED]`

Only two mechanisms give a bound instead of a price: capacity-as-token (CKB: total state bytes
cannot exceed issued capacity) and constant-size verification (Mina, for the verifier only).
Deposits and rent give a price and a reason to delete. Notes-based privacy models add a set that
cannot shrink (nullifiers). An output or object model makes deletion a natural operation (spend
the object, get the deposit back), which account storage slots do not.

## 6. Authenticated state structures and storage engines

### 6.1 Commitments

| Structure | Used by | Assumption | Witness for one key | Post-quantum |
|---|---|---|---|---|
| Hexary Merkle-Patricia trie, Keccak | Ethereum today, Monad | hash | about 3 kB average `[READ dl/eip-6800.md:20]` | yes |
| Verkle tree (Pedersen commitments on Bandersnatch, inner-product openings) | proposed for Ethereum in EIP-6800, now Stagnant | discrete log | hundreds of bytes, aggregatable `[RECALL]` | no; this is one of the two stated reasons it was set aside `[READ dl/eip-7864.md:50-54]` |
| Unified binary tree, hash undecided (BLAKE3 in the draft; Keccak and Poseidon2 are candidates) | Ethereum EIP-7864, Draft, no fork | hash | branch is about `32 * (k-1) * log(N)/log(k)` bytes, so arity 2 minimises it `[READ dl/eip-7864.md, Rationale "Arity-2"]`; about 1 kB at 2^32 leaves `[INFERRED]` | yes |
| Sparse or Jellyfish Merkle tree | Aptos, Diem lineage, many Cosmos-style chains | hash | about 32 bytes per level with empty-subtree compression `[RECALL]` | yes |
| Trie of 128-slot pages with a BLAKE3 Merkle root per page | Monad after its MIP-8 | hash | grows "with how much of the page is occupied" `[READ dl/monad-db.txt:43-44]` | yes |
| Homomorphic lattice hash (2,048 bytes, compressed to 32) | Solana | short-integer-solution style plus BLAKE3 | none: no membership proofs `[INFERRED]` | plausibly; no proofs to give |
| Authenticated AVL+ tree over unspent outputs | Ergo | hash | logarithmic `[RECALL]` | yes |
| Note-commitment and nullifier trees | Zcash, Aztec, Aleo, Miden | hash inside the tree; the proof system on top varies | one succinct proof | tree yes; proof system only where it is hash-based (Miden) |

Ethereum's reasons for choosing a binary hash tree over Verkle, in the EIP's words: Verkle relies
"on elliptic curves that aren't post-quantum secure"; "there has been impressive progress in
proving systems ... the main advantage of Verkle Trees was having proofs that are small and fast to
generate"; and the binary tree "will probably be the final state tree" `[READ dl/eip-7864.md:50-54]`.
The decision still open there is the hash: conventional (fast natively, slow to prove) or algebraic
(fast to prove, security "analysis still ongoing") `[READ dl/eip-7864.md:17-21 and the candidate
list]`.

Succinct state proofs from hashes only. A Merkle branch under a hash-signed root is already a
hashes-only light-client proof, at about 1 kB per key. Compressing many branches, or a whole
block's execution, into one proof needs a hash-based argument (STARK family). Deployed examples
are validity rollups (Starknet) and Miden; on a base layer, Ethereum's optional execution proofs
are a proposal `[SEARCH]` and nothing is live `[INFERRED from what I found]`. Whether the final
proof a light client sees is hash-based or wrapped in a pairing-based proof to shrink it is a
per-deployment choice I did not survey.

### 6.2 Storage engines, 2024 to 2026

All of these exist because a general key-value store under a Merkle trie turns one state read
into many disk reads.

- **MonadDb** `[READ dl/monad-db.txt:39-54]`: stores Patricia trie nodes natively on disk, uses
  `io_uring` for asynchronous reads so parallel execution does not block, can bypass the file
  system and run on a raw block device, and keeps a persistent (versioned) trie written
  sequentially.
- **NOMT** `[READ dl/nomt-readme.md]`: "a novel binary Merkle Trie and DB"; two stores, a B-tree
  variant for flat key-values and an on-disk hash table of Merkle pages; "over 75K transfers per
  second ... on a single consumer SSD"; produces "Merkle multiproofs for large batches of changes"
  and has a light-client witness-verification example.
- **QMDB** `[READ abstract, arXiv 2501.05262]`: append-only "twig" design, "one SSD read per state
  access, O(1) IOs for updates, and in-memory Merkleization on a memory footprint as small as 2.3
  bytes per entry"; claims "up to 6X over ... RocksDB and 8X over NOMT", "2.28 million state
  updates per second", tested to 15 billion entries. These are the authors' numbers.
- **Firewood** `[READ dl/firewood-readme.md:1-28]`: "compaction-less", "directly uses the trie
  structure as the index on-disk", keeps only recent revisions; "beta-level software" as fetched.
- **Sei** moved mainnet EVM state into a flat key-value store ("FlatKV") in October 2026
  `[SEARCH: docs.sei.io]`.

Common shape `[INFERRED]`: (1) execution reads come from a flat store at one disk read each; (2)
Merkle pages are packed for locality (pages of 128 slots in Monad, stems of 256 values in
EIP-7864); (3) Merkleisation is batched and run off the execution path; (4) asynchronous I/O.
With order-then-execute and a lagged root (D2 §6), step 3 can lag by design.

## 7. Accounts, keys and authorisation

(Migration of existing chains is lane 08. This section is about what the account model must
provide for large signatures and scheme agility.)

### 7.1 Four designs

1. **Address is a hash of one public key; one scheme** (Bitcoin legacy, Ethereum externally owned
   accounts, Solana today). Rotation means moving every asset. A broken scheme breaks every account
   whose key is exposed.
2. **Address is stable; the authentication key is a field** (Aptos, NEAR, Algorand rekeying).
   Aptos separates address from authentication key and supports rotation, with a proposal for a
   safe on-chain mapping (AIP-101) `[READ AIP index, file name; rotation mechanics RECALL]`. NEAR
   accounts hold several access keys with different permissions `[RECALL]`.
3. **Typed signatures: a scheme tag selects a protocol-native verifier** (Sui's flag byte over
   Ed25519, secp256k1, secp256r1, multisig, zkLogin and passkeys `[RECALL]`; Aptos's authenticator
   variants; Solana's proposed typed signers). New schemes need a protocol upgrade.
4. **Programmable validation: the account's own code decides** (ERC-4337 outside the protocol;
   EIP-7702 delegation; EIP-8141 frames; Aptos AIP-104 and AIP-113; CKB lock scripts; Miden
   authentication components). New schemes need only a contract, at interpreted cost.

### 7.2 2026 state, with post-quantum detail

- **Ethereum.** EIP-7702 (set code for an externally owned account) is Final `[READ dl/eip-7702.md
  header]`. EIP-7701 (the earlier native account-abstraction design) is Withdrawn `[READ
  dl/eip-7701.md header]`. **EIP-8141 "Frame Transaction"** (created 2026-01-29, Draft) is the sole
  headliner of the fork after Glamsterdam; the consensus-layer headliner (FOCIL) was declined on
  2026-12-10 `[READ excerpt: ethereum.org Hegotá page; SEARCH: eipsinsight ACD scope]`. It
  decomposes a transaction into frames that "validate the transaction, approve gas payment, and
  execute"; its first stated motivation is "a native off-ramp from the elliptic curve based
  cryptographic system ... to post-quantum (PQ) secure systems", and "accounts are unlinked from
  their ECDSA keys, allowing native key rotation" `[READ dl/eip-8141.md:16-26]`. It defines two
  protocol verifiers: secp256k1 (65-byte signature, 3,000 gas) and **leanSPHINCS**, a stateless
  hash-based scheme with a 40-byte public key and a **6,772-byte signature**, priced at 23,500 gas,
  verified with "900 Keccak-256 calls" `[READ dl/eip-8141.md:280-281, :305, :1162-1168]`. The
  scheme is specified in Lean in the ethereum/lean-sphincs repository and "is under audit";
  signing is limited to "130,687 signing requests per standard key or 33,981,680 per automated
  key", which "neither the verifier nor the protocol enforces"; the stated bound is "159-bit ...
  in the classical random permutation model. ... This is neither a quantum bound nor a bound for
  the transaction system" `[READ dl/eip-8141.md:305, :1691-1697]`. Proof frames are designed so
  that "an aggregate can stand in for" many signatures later `[READ :1203]`. The public mempool
  admits only a restricted validation prefix (at most 100,000 execution gas) `[READ :1037-1051]`.
  I read the abstract, motivation, the verifier table, the leanSPHINCS rationale and limit
  sections and the mempool section of a 171 kB document, not the whole.
- **Solana.** SIMD-0759 (2026-12-08, Idea): ML-DSA-44 with key and signature inline, 3,732 bytes
  per signer, in a transaction format whose proposed size limit is 8,192 bytes `[READ
  dl/simd-0759.md; dl/simd-0742.md]`. Its motivation is specific to account models with a fixed
  fee-payer scheme: a post-quantum wallet built as a program-derived account "still fully
  depend[s] upon an Ed25519 fee payer for liveness", and a forger can "brick" that fee payer
  `[READ dl/simd-0759.md, Motivation]`. A precompile for secp256r1 (passkeys) exists as SIMD-0075
  `[READ SIMD index, file name]`.
- **Aptos.** AIP-137 (created 2025-12-09, Accepted): SLH-DSA-SHA2-128s accounts, "the most
  conservative choice security-wise: it relies solely on the ... security of SHA2-256"; "signature
  sizes are 7,856 bytes" `[READ dl/aip-137.md:70, :212; header]`. AIP-113 "Derivable Account
  Abstraction" is Accepted and AIP-104 "Account Abstraction" lets "any account ... be
  authenticated through move code" `[READ dl/aip-104.md:16-29, dl/aip-113.md header]`. Keyless
  accounts (AIP-61) log in with an OpenID token and a zero-knowledge proof `[READ AIP index, file
  name; proof system RECALL: pairing-based]`.
- **Sui.** zkLogin and passkey signatures are scheme variants `[RECALL]`; the zkLogin circuit has a
  public audit `[~/paperbin/audit-zksecurity-zklogin.pdf, title only]`.
- **Miden.** The standard single-signature component stores "a public-key commitment" and a scheme
  identifier, "1 = ECDSA K256 Keccak, 2 = Falcon-512 Poseidon2"; the signature is checked inside
  the client-side proof `[READ excerpt: Miden docs, "Authentication"]`. So the chain never carries
  the signature, only the proof.
- **Passkeys.** Ethereum's secp256r1 precompile (EIP-7951) is Final `[READ dl/eip-7951.md header]`.
  Passkeys and OpenID-based logins are classical-only; a post-quantum chain can keep them only as
  a convenience factor beside a post-quantum key `[INFERRED]`.

### 7.3 What the evidence says about the account model for a post-quantum chain `[INFERRED]`

- Every 2026 proposal separates the address from the key and tags the scheme. Design 1 is being
  left behind by its own chains.
- The three chains that picked a first post-quantum scheme picked three different ones:
  hash-based stateless with a reduced signing budget (Ethereum, 6.8 kB), hash-based stateless at
  the standard budget (Aptos, 7.9 kB), lattice (Solana, 2.4 kB plus a 1.3 kB key). A new chain
  should expect to carry more than one.
- The fee payer is the part that cannot be abstracted away. Solana's argument (above) and
  Ethereum's mempool restrictions on validation both come from the node needing a cheap,
  state-light check that someone will pay. D2 §6.4's clear fee envelope is the same requirement.
- Programmable validation and small node state pull against each other (section 5.3, the
  partial-statelessness post).
- A stored key means the transaction carries only a signature. An inline key (Solana's proposal,
  or any design whose address is a key hash) adds the key to every transaction: 1,312 bytes for
  ML-DSA-44, 40 bytes for leanSPHINCS, 32 for SLH-DSA-128s.
- Account sequence numbers and single-use objects give a natural index for stateful hash-based
  signatures, whose signatures are several times smaller than stateless ones. The chain can
  refuse a reused index, but cannot stop a wallet from signing twice off-chain before either
  signature lands, so this needs analysis before it is relied on.

## 8. Incidents caused by the execution or state layer

| Date | System | What happened | Class | Source |
|---|---|---|---|---|
| 2016-09 to 2016-10 | Ethereum | under-priced opcodes used for denial of service and to create millions of empty accounts; two repricing forks | gas mis-pricing, state bloat | `[RECALL]` |
| 2020-11-11, 2021-08-27 | Ethereum | consensus bugs in old Geth versions split nodes that had not upgraded | client divergence | `[RECALL]` |
| 2023-10-18 | Aptos | about five hours of stalled transactions; "non-deterministic code led to the issue"; no fork | non-determinism | `[READ excerpt: Aptos incident report]` |
| 2024-02-06 | Solana | about five hours without consensus progress; a bug in the program cache used by the JIT ("LoadedPrograms") "led to an infinite loop" | deterministic stall in the VM loader | `[READ excerpt: Solana outage report and March 2024 performance report]` |
| 2024-11-21 | Sui | about 2.5 hours; "an `assert!` in congestion control code" crashed every validator on a transaction with "a mutable shared object input" and "zero MoveCall commands" | deterministic crash in the scheduler | `[READ excerpt: sui.io "Sui Mainnet Outage Resolution"]` |
| 2025-02-24 | Ethereum Holešky testnet | Geth, Nethermind and Besu "had incorrect deposit contract addresses configured" for the Pectra upgrade; the majority followed an invalid chain | configuration divergence across clients | `[READ excerpt: ethereum/pm holesky-postmortem.md]` |
| 2025-06-01 | TON | masterchain stopped for 67 minutes; a bug in queue handling made collators build invalid blocks | block-construction bug | `[READ excerpt: TON incident report]` |
| 2025-09-01 | Ethereum (Reth) | Reth nodes stalled at block 23,272,427 on a state-root computation bug; fix required a trie repair of "up to 2 hours or longer" | state-root bug in one client | `[READ excerpt: reth issue #18205, release v1.7.0]` |
| 2025-09-02 | Starknet | 9-hour outage and two reorganisations after upgrading to v0.14.0 | upgrade | `[READ excerpt: starknet.io report summary]` |
| 2025-11-21 | Cardano | chain partition from about 08:00 UTC; "a malformed delegation transaction" with "an oversized hash" passed validation on newer node versions and was rejected by older ones; "block production continued on both chains"; convergence in about 14.5 hours | deserialisation divergence across versions | `[READ dl/cardano-incident.txt:11-35; duration from SEARCH of Intersect update #89]` |
| 2026-01-14 | Sui | about 6 hours; "an edge-case bug in consensus commit logic related to handling conflicting transactions under certain garbage collection conditions"; "more than 1/3 of stake was signing a different [checkpoint] digest", so validators stalled | divergence in the commit-to-execution boundary | `[READ excerpt: sui.io "Sui Mainnet Network Stall Resolution"]` |
| 2026-05-28 to 29 | Sui | three halts; concurrent withdrawals from one address balance, then a beacon failure | fee accounting under asynchronous execution | `[READ D2 §6.3]` |
| 2026-07-13 | TON | shard benchmark; validator traffic exceeded 1 Gbit/s beyond four shards | sharding | `[READ dl/ton-2026-07.txt]` |
| 2026-08-07 | Aztec | "critical vulnerability in the V5 proving system" disclosed; fixed in v6.0.0 | proof-system soundness | `[READ excerpt: aztec.network status]` |
| 2026-08-31 to 09-11 | Radix | assets drained through a bridge exposed a flaw "in the Radix Engine": a pre-execution reference check let a transaction name any vault as a direct-access reference without checking ownership, so "any assets, token or nft, could have been withdrawn"; validators halted the network for 254 hours 15 minutes until a protocol update | authorisation flaw in an asset-oriented VM | `[READ dl/radix-drain.txt:72-104; community wiki that cites the foundation's report and the fixing pull requests, which I did not open]` |

Not found: an execution-layer halt of Monad mainnet since its launch on 2025-11-24 `[SEARCH]` (I found only
one validator's kernel-compatibility outage `[SEARCH]`); a Solana full-cluster outage after
2024-02-06 (a secondary source reports none through August 2026 `[SEARCH]`; the 2026-08-12 near
miss was a hosting provider's routing fault `[SEARCH]`). I did not search Sei, NEAR, Internet
Computer or Avalanche incident histories.

What the list says `[INFERRED]`:

1. **A single implementation turns an execution bug into a halt; several turn it into a split or
   contain it.** Sui, Solana (2024), TON and Radix halted. Cardano and Holešky split. Reth's bug
   stopped only Reth. Neither outcome is free; the choice is which failure the chain prefers.
2. **The fatal inputs were legal transactions of an unusual shape** (zero commands with a shared
   input; an oversized hash; two withdrawals racing). Sui's stated lesson both times was
   adversarial transaction generation in testing.
3. **The code that failed was around the VM, not in it**: schedulers, caches, deserialisers, fee
   charging, reference checks. That is where a verified kernel would have to reach to matter.
4. **Order-then-execute moves these failures from "block rejected" to "chain stalled"** (D2 §6.3
   item 5). Sui's January 2026 stall shows the designed behaviour: detect divergence at checkpoint
   certification and stop.

## 9. What each model costs to make post-quantum

Signature and key sizes used below: ML-DSA-44, 2,420-byte signature and 1,312-byte key `[READ
dl/simd-0759.md:100]`; SLH-DSA-SHA2-128s, 7,856-byte signature `[READ dl/aip-137.md:212]` and
32-byte key `[RECALL]`; leanSPHINCS, 6,772-byte signature and 40-byte key `[READ dl/eip-8141.md:281]`;
Falcon-512, about 666-byte signature and 897-byte key `[RECALL]`.

| Model | Authorisation bytes per transaction | Commitment and light-client proof | Succinct hash-based state proof | Deployed or proposed post-quantum instance |
|---|---|---|---|---|
| Accounts, stored key | one signature (2.4 to 7.9 kB); key stored once | binary or Patricia Merkle tree with any hash; about 1 to 3 kB per key | possible with a STARK over the tree; nothing live on a base layer | Ethereum EIP-8141 (Draft, next fork's headliner); Aptos AIP-137 (Accepted) |
| Declared accounts, inline key | signature plus key per signer (3.7 kB for ML-DSA-44), per fee payer too | lattice set hash gives no proofs; would need a Merkle tree added | not with the current hash | Solana SIMD-0759 (Idea) |
| UTXO, eUTXO, cells | one signature per distinct input key; k inputs under k keys cost k signatures unless a single covering proof is used | Merkle tree over the output set where one exists | natural: each output is spent once | CKB lock scripts allow any scheme `[INFERRED]`; no base-layer default I verified |
| Objects | one signature per signer, as accounts | Merkle tree or signed checkpoint; checkpoint certificates become large with hash-based validator signatures (prior-art lane F) | as accounts | none found for Sui |
| Notes with client-side proving | none on chain: the signature is checked inside the proof; the chain carries one proof per transaction | note and nullifier trees over a hash | yes, by construction when the proof system is hash-based | Miden (Falcon-512 inside STARK proofs; invite-only mainnet, to be reset) |
| Actors | one signature per external message | per-shard Merkle proof; the Internet Computer's one-signature certificate needs threshold BLS and has no hash-based equivalent of that size | per shard, as accounts | none found |
| Recursive proof | as accounts or notes | one proof | needs hash-based recursion; Mina's is discrete-log based | none |

Three observations `[INFERRED]`:

1. At 2.4 to 7.9 kB per signature, authorisation is most of a simple transaction's bytes in every
   model that puts signatures on chain. The models differ in how many signatures a transaction
   needs (one per signer for accounts and objects; one per input key for UTXO) and in whether the
   key rides along.
2. The only model that removes signatures from the chain is client-side proving, and it replaces
   each with a hash-based proof that is larger still unless proofs are aggregated before
   inclusion. EIP-8141's proof frames are built so that an aggregator can later replace many
   signatures with one proof; that is the same idea applied to an account model.
3. For state, "post-quantum" is cheap: every candidate except Verkle and KZG-based structures is
   already hash-based. What is expensive is the validator certificate over the state root, which
   is lane F's subject, and the choice between a hash that executes fast and one that proves fast.

## 10. Options table

| Approach | Systems | Cost | What it buys | Pain observed | PQ status |
|---|---|---|---|---|---|
| Undeclared global accounts, sequential or optimistic execution | Ethereum, Monad, Sei, Aptos (resources) | wasted re-execution under contention; hot shared bookkeeping must be redesigned | synchronous composability, unchanged transaction format | state growth; hot-contract ceilings; Aptos's repeated "parallelize X" changes | neutral; signature scheme is the cost |
| Block-level access list published by the first executor | Ethereum EIP-7928 (testnets; mainnet tentatively 2027-01-26) | about 92 KiB per block; one node still executes without help | parallel verification, parallel state loading, sync without execution, the diff a prover needs | none yet in production | hash only |
| Client-declared access | Solana, Sui, Fuel, UTXO family, hyperscale-rs | bytes; clients must know their footprint; over-declaration | conflict-free scheduling, per-object admission control, cross-shard commit | Solana lock contention and entry rules; Sui scheduler halts (2024, 2026) | neutral; lists are small beside PQ signatures |
| UTXO, eUTXO, cells | Bitcoin, Cardano, Ergo, CKB | no shared state in a call; batchers; one writer per output per block | determinism before submission, deletion as a normal act, single-use keys | Cardano contention (2021–22); Bitcoin output-set bloat and the 2026 BIP-110 fight | most natural fit for hash-based signatures |
| Notes with client-side proofs | Aleo, Aztec, Miden | client proving; stale proofs on shared state; nullifiers never shrink | privacy; chain verifies instead of executing | Aztec's 2026 proving-system vulnerability; Miden not yet public | Miden hash-based; Aleo and Aztec not |
| Actors with asynchronous messages | Internet Computer, TON, NEAR, MultiversX | no atomicity across calls | sharding without cross-shard commit | TON capped at four shards (2026-07); asynchronous-call bugs | neutral, except the IC's threshold-BLS certificates |
| Microchains | Linera | asynchronous apps; lock-out risk | no ordering needed for single-owner chains | company closed 2026 before mainnet | neutral |
| No global order | Holochain | no shared state, no double-spend protection by default | cost independent of network size | not a ledger | neutral |
| State as recursive proof | Mina | prover cost; tiny on-chain state per app | constant-size verification | 8 field elements per app until 2026-09 | not PQ as deployed |
| Capacity or deposit for state | CKB; Solana, Aptos, Sui, NEAR | capital locked; price tied to token | bound (CKB) or price (others) on live state | Solana's price judged arbitrary by its own developers | neutral |
| Pricing only, no expiry | Ethereum | unbounded growth; 116 GiB per year at 60M gas | simplicity | 3x growth from a 2x limit increase; repricing fork | neutral |
| Binary hash Merkle state tree | Ethereum EIP-7864 (Draft) | migration; hash still undecided | 1 kB branches, provable, hash-only | Verkle abandoned after years of work | yes |
| Programmable account validation | EIP-8141, Aptos AA, CKB locks, Miden | interpreted verification; mempool restrictions; larger node state | scheme agility, rotation, sponsorship | conflicts with partial statelessness | the route every chain is taking to PQ |

## 11. The cold question

"Which state and execution model lets an ordered log be executed in parallel, proved to a light
client with hashes only, and kept from growing without bound, and what does each candidate give
up?"

No deployed chain does all three today. Taking the three requirements one at a time:

- **Parallel execution of an ordered log** is available to every model. It comes for free where
  transactions name exact inputs (UTXO, cells, objects, notes), by declaration in Solana, by
  speculation in Aptos, Monad and Sei, and by a block-level access list in Ethereum. The limit in
  all of them is shared hot state, including the chain's own fee and counter cells.
- **A hashes-only light-client proof** needs a Merkle commitment to state under a root that
  validators certify with hash-based signatures. Ethereum (after EIP-7864), Aptos, Monad, NEAR,
  Ergo and the notes chains have the commitment. Solana does not (set hash, no proofs). The
  Internet Computer and Mina have compact proofs that are not post-quantum.
- **Bounded growth** exists as a hard bound only in CKB (capacity is the token) and, for verifiers
  only, in Mina. Deposits and rent (Solana, Aptos, Sui, NEAR, TON, Ergo, Internet Computer) give a
  price and a refund for deleting. Ethereum has a price and no deletion incentive beyond gas
  refunds. Notes models have a set that cannot shrink.

Candidates that could meet all three, and what each gives up `[INFERRED]`:

| Candidate | Parallel | Hash-only proof | Bounded | Gives up |
|---|---|---|---|---|
| Cells or objects with declared inputs, binary hash Merkle tree, deposit or capacity per byte (CKB and Ergo are the nearest deployed; Sui's object model without its committee signatures) | yes, from declarations | yes, about 1 kB per object | by price, or by a hard bound if capacity is the token | synchronous calls into shared state; clients must know the footprint; one writer per shared cell per step; balances as objects are awkward (Sui's SIP-58 and its May 2026 halts) |
| Accounts with a block-level access list from the first executor, binary hash tree, state gas | yes for verifiers; the first executor speculates | yes | no, only priced, unless expiry is added | a bound on state; the first executor's work is sequential in the worst case |
| Actors with asynchronous messages and per-actor rent | yes, across actors | yes, per shard | by rent and freezing | atomic composition; applications handle partial failure |
| Notes with client-side hash-based proofs | yes, the chain only verifies | yes, one proof | no, nullifiers grow forever unless spending keys are epoch-limited | shared state without a second, public execution world; client proving time; proof bytes |
| State as a recursive hash-based proof | proving parallelises | yes, constant size | for verifiers | prover cost; producers still hold state; not deployed with a hash-based recursion |

The first row is pqois's current direction. What the 2026 evidence adds to it: (1) put a
block-level access list and state diff from the first executor next to the lagged state root, so
that declarations are checked, not trusted, and verification is parallel and proof-ready; (2)
choose the growth rule at the start, because no chain has managed to add expiry afterwards; (3)
keep the chain's own bookkeeping (fees, counters) out of every transaction's write set.

## 12. Open variables for pqois

1. **Who supplies the dependency information.** (a) The client declares inputs (current
   direction). (b) The first executor publishes a block-level access list and diff. (c) Both:
   declared inputs for scheduling, the published list for verification. Decides it: how much of
   the intended workload has a state-dependent footprint, and whether declarations sit inside or
   outside the seal. A declared input list in the clear tells an observer which cells a sealed
   transaction touches; inside the seal it cannot drive admission before ordering, and it does not
   need to, because execution is after ordering and after opening `[INFERRED]`. This interaction
   between declared access and the encrypted mempool is not treated in any source I read.
2. **Composability.** (a) Synchronous inside one transaction over declared cells (Sui's
   transaction blocks). (b) Asynchronous messages between cells or actors. (c) None, with
   multi-validator transactions as in eUTXO. Decides it: whether shared applications (markets,
   pools) are a version-1 goal; option (b) is what makes later sharding cheap and what developers
   have found hardest.
3. **Shared mutable state.** (a) Shared cells sequenced per cell with congestion control. (b)
   Invariant-confluent cell types that merge without ordering (report.md §5.4). (c) Balance
   accumulators. Decides it: a proof of the fee-solvency invariant for whichever is chosen (D2
   §6.3); Sui's 2026 halts are the cost of adding (c) late.
4. **State commitment.** (a) Binary Merkle tree with a conventional hash. (b) The same with an
   algebraic hash. (c) A cheap set hash per block plus a Merkle root at a lag or per epoch.
   Decides it: whether succinct execution proofs are wanted in version 1 (favours b or two trees),
   the state of Poseidon2 cryptanalysis, and measured Merkleisation cost at the target rate. A
   pairing-based or discrete-log vector commitment conflicts with the no-pairings direction.
5. **Growth rule.** (a) Capacity-as-deposit with a hard bound. (b) Refundable per-byte deposit.
   (c) Periodic rent with freezing and a resurrection proof. Decides it: what asset fees and
   deposits are paid in. pqois has ruled out staking its own token for membership; a storage
   deposit is not membership staking, but options (a) and (b) both presuppose a fee asset whose
   price is meaningful, and Solana's experience is that a per-byte price fixed in a volatile token
   drifts. If there is no native asset, (c) or a non-monetary quota per admitted participant are
   what remain.
6. **Account and key model.** (a) A short list of protocol-native verifiers selected by a tag,
   with the key stored in the account. (b) Programmable validation as the only mechanism. (c)
   Both, as in EIP-8141. Decides it: whether node-side validation must stay state-light (it must,
   if fees are checked from a clear envelope before opening), and how many schemes are expected in
   the first years (three chains chose three different first schemes in 2026).
7. **Signature family for clients.** (a) Lattice (2.4 kB plus stored key). (b) Stateless
   hash-based with a reduced signing budget (6.8 kB, key rotation required). (c) Stateful or
   few-time hash-based keyed to object versions or sequence numbers. Decides it: the bandwidth
   budget per transaction after sealing overhead, and an analysis of off-chain double-signing for
   (c). Lane 08 covers the schemes themselves.
8. **Virtual machine.** (a) No general VM: a fixed, verified effect kernel. (b) RISC-V, for the
   proving ecosystem and an existing formal ISA model. (c) Move, for resource typing and a prover.
   Decides it: whether third-party programs are a version-1 goal, and whether execution proofs are
   planned (favours b).
9. **Horizontal scale.** (a) One ordered log, parallel execution, scale inside each validator. (b)
   Protocol shards with asynchronous messages. (c) Per-participant chains. Decides it: ember's
   scale-free aim points to (b) or (c); the record says every team that shipped (b) stayed at
   single-digit shard counts and (c) has no production system. A measurement of where cost
   actually grows with participant count in (a) would say whether the state model is the binding
   constraint at all.
10. **Failure containment.** (a) One verified implementation that halts on divergence. (b) Two
    independent implementations with a rule for disagreement. (c) Per-transaction fault isolation
    so that a poisonous transaction becomes a paid no-op (D2 §7 item 7). Decides it: section 8's
    record that the failing code is around the executor, so (c) only helps if isolation covers
    scheduling, fee charging and decoding.

## 13. What I did not read

- **Whole documents I only sampled.** EIP-8141 (171 kB; I read the abstract, motivation, verifier
  table, leanSPHINCS sections, mempool section). EIP-7928 (abstract, motivation, sizes,
  rationale; not the edge-case rules). EIP-8037 (motivation and parameter derivation). Block-STM
  (abstract and sections 1 to 2). The Monad specification (searched for parallel execution and
  storage; found none).
- **Not opened at all.** The Gray Paper (JAM) in any version; NEP-509 and NEP-584 texts; SIP-58;
  the Sui storage-fund documentation; NEAR storage-staking documentation; TON's storage-fee
  rules; Ergo's storage-rent rules; the Cardano eUTXO paper and CIPs 31 to 33; Aleo, Aztec and
  Mina protocol specifications; Fuel's specification; Holochain's validation documentation; the
  Cerberus paper; the hyperscale-rs RFC and its atomic-commitment document (I read a community
  wiki's account of them); the Radix Foundation's own incident report for August 2026; BIP-110
  and any primary account of its failure; Mempool Research's UTXO report; the QMDB paper beyond
  its abstract; MIP-8; Sei's Giga specification beyond excerpts; EIP-8025; EIP-8038; EIP-7904.
- **Left at `[RECALL]`.** Most descriptions of how each data model works (sections 1.1 to 1.10
  mark which); Solana's per-account compute caps and lock limits; Cardano's concurrency history;
  the Internet Computer's certification scheme; Sui's and NEAR's storage rules; the 2016
  Ethereum attacks and the 2020 to 2021 Geth splits; Falcon and SLH-DSA key sizes; Verkle witness
  sizes; the claim that parallel EVM gains on Ethereum history are small multiples; formal
  semantics for sBPF, Move, WebAssembly and JAM's machine; Mina's proof size.
- **Left at `[SEARCH]`.** Bitcoin output-set figures; Bitcoin Core v30's default and BIP-110's
  outcome; JAM's lack of a mainnet date; Block-STM v2 as Aptos's default; Monad's launch date and
  absence of halts; Solana's absence of outages since 2024; Sei's storage migration; the Hegotá
  scope other than what ethereum.org states; CKB's 2026 state.
- **Thin parts.** State-size numbers outside Ethereum and Bitcoin (none found). Measured parallel
  speedups on production workloads (I have the papers' and vendors' numbers, no independent
  measurement). Formal verification per VM (a list, not an assessment). Avalanche, Cosmos-SDK
  chains, Algorand, Tezos, Stellar and Hedera are absent. Witness sizes for whole blocks under
  each tree. Zcash's and Monero's state growth. History markets and archival (one paragraph).
- The semantic-scholar connector failed to connect in this session; I did not use it.

## 14. Files

Written:
- `~/dev/pqois/docs/landscape/03-state-execution.md` (this file).
- Scratch, under `<scratch>`: helper
  scripts `k.sh`, `f.sh`, `ft.sh`, `h2t.py`; search results in `searches/`; downloads in `dl/`.

Downloaded to `dl/` (all small text): Ethereum EIPs 4444, 6800, 7692, 7701, 7702, 7708, 7732,
7773, 7778, 7825, 7864, 7886, 7918, 7928, 7935, 7951, 8037, 8141; Solana SIMDs 0083, 0084, 0215,
0436, 0437, 0500, 0742, 0759 and the proposal index; Aptos AIPs 065, 104, 113, 115, 137 and the
AIP index (plus seven empty files `aip-17.md` … `aip-55.md` from wrong URLs); CKB RFC 0002; NOMT
and Firewood READMEs; pages saved as `.html` and `.txt`: `linera-home`, `monad-parallel`,
`monad-db`, `qmdb-abs`, `near-dynresh`, `cardano-incident`, `radix-hs`, `radix-drain`,
`ton-2026-07`, `mvx-shard` (empty; the page needs JavaScript).

Added to paperbin: none. Appended to WANTED.md: nothing.
