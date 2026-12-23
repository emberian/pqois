# The chain under a ledger with validity proofs

What SolanaSquared asks of Solana, whether pqois was designed to be that chain, and what the ideal one would be.

2026-12-22. Analysis lane. Nothing in this file is built or proved by this lane. No program was run except arithmetic on numbers that other files measured; each such line is marked. Section 7 says what was read and how much of it, and section 6 lists the claims here that most need a second reader.

ember:

> "is pqois designed to be 'the best possible L1 for something like SolanaSquared'? should we investigate what our 'ideal L1' might look like? ;)"

and, a day earlier, on a design with sampled dealers that had been dismissed as cheaper to attack:

> "at least in usecases like SolanaSquared where the thing they are proposing over has a validity proof, it seems like a bad subsample can at worst impact liveness/fairness/censorship..?"

The second sentence is the starting point of section 3. It is true under one condition that today's code does not meet, and saying exactly which condition is most of the derivation.

**Tags.** `[READ x]`: I read it there in this lane. `[READ via X]`: a file I read says so and I did not open the source. `[MEASURED via X]`: a measurement that X reports; I did not repeat it. `[ARITH]`: my arithmetic on numbers with the tags beside them. `[INFERRED]`: my reasoning, checked by nobody.

**Names.** *The workshop* is the repository `dregg-winter-workshop`, where SolanaSquared lives; `ws:` prefixes a path in it. `pqtr:` prefixes a path in the pqtr repository. Unprefixed paths are in this repository. SSQ is `ws: panzk/docs/SOLANA_SQUARED.md`, QUAL is `ws: panzk/docs/SOLANA_SQUARED_QUALIFICATION.md`, AUD is `ws: docs/notes/audit-solanasquared-2026-12-22.md` (all three last changed 2026-12-22), HYP is `ws: docs/notes/hyperparameters.md` (last changed 2026-12-21). core is `core-v3.md`, v2 is `architecture-v2.md`, AG is `aggregation.md`, AC is `atomic-commit.md`, ER is `../../papers/atomic-commit/ERASURE.md`. H3a and H3b are `pqtr: docs/horizon/03-pqois-consensus.md` and `03-pqois-layer.md`.

**Words.** A *ledger* here is a state under one root with a transition relation and a proof system for it. Its *payer* is whoever holds the assets that the ledger's balances are claims on, and pays an exit: for SolanaSquared today the vault program on Solana, for a child instance its parent. A *root* is an instance with no payer above it. An asset's *home* is the place where its supply is counted.

---

## 0. Answers in brief

**The question.** No: pqois was not designed to be a base layer for ledgers with validity proofs, and its own documents show it. It was designed as a way for independent, classically safe groups of validators to compose: each participant chooses whom to trust, instances agree among themselves, release sealed things on their own decisions, and commit atomically across each other with evidence in place of stake. It has no execution model, no proof system, no data-availability rule and no fee rule; its own files list each of these as an open variable. SolanaSquared is the reverse: it has execution, proofs, a commitment to published data, fees, exits and recursion, and for agreement, rosters and release it has a small committee protocol whose hand-offs and release rule were taken from pqois and pqtr. So the two are not a chain and its tenant. They are the two halves of one design, and the ideal chain under SolanaSquared is neither Solana nor "pqois as specified": it is a SolanaSquared instance whose committee is a pqois instance and which has no payer above it. The investigation is worth doing, and most of its parts exist in one of the three repositories. What exists nowhere is small enough to list: the payer keeping the data, forced inclusion, the agreement protocol with one-time votes proved, exits for pooled and shielded value, and a light client that checks a proof instead of taking a committee's word.

**The ideal chain in ten lines.**

1. Its unit is the relation *parent and child*: the parent holds one account whose commitment is the child's state, checks the child's proof natively, keeps the child's published data, orders the child's settlements and forced requests, and times its leases. Every SolanaSquared instance can already be such a parent in all but the data and the forced requests.
2. A root is an instance that somebody chose as the home of an asset. There are several, and none is privileged. Roots that share no ancestor commit atomically through arbiter instances.
3. Only two of the jobs that guard funds need a classical validator set with every member counted: saying which of several valid histories of a ledger is the one that gets paid, and keeping the data. Both sit at the payer. Validity sits with nobody: it is a proof the payer checks.
4. Everything inside a child (ordering, pre-confirmation, the keys of sealed orders) can then be as light as its users accept, down to one sequencer and a small committee, because a failure there costs liveness, fairness or the secrecy of one batch, and no funds.
5. A root's validators sign one message per height with a one-time hash signature at a position of a committed tree, erase the position before the signature leaves, and erase the epoch before they hand over. 44 kB received per validator per height at 31 members.
6. A root executes almost nothing: it applies port movements and checks proofs, 7 to 12 ms each on one core where Solana takes 60 to 114 transactions and 50 to 75 million compute units.
7. Sealed orders are opened by the decision that orders them, by keys that exist for one ticket and are erased, under a threshold the sender chooses. Secrets that outlive a batch (a dark book, custody keys, a shuffle's permutation) are never held by a subset somebody else drew.
8. User signatures never reach the base: they are inside proofs. Validators' certificates are lists of hash signatures inside an instance, and one proof where many instances meet.
9. A light client holds one roster, follows hand-offs, and checks a proof and a sample. It trusts the roster for which history is the one, and for nothing about what the history did.
10. When everything above an account is dead, the account leaves by a path under the last settled root and a rule the payer runs alone; when the root is dead, the last certified state and its proofs are what a holder carries to wherever it chooses to go next.

**The decisions that are ember's** (section 4.3): where funds live, and with it whether anybody has to launch anything; what stands behind a promise when no token is staked; who holds the keys of sealed orders by default, now that the objection to a subset is known to be conditional; and which assumptions the base is allowed to rest on (erasure, the proof system's analysis, lattices at the joints).

---

## 1. What SolanaSquared asks of the chain under it

SolanaSquared is a ledger of Solana accounts and of accounts that belong to a verifier key, settled in a vault on Solana. The vault is an instruction family of one program (`ws: dsig-v2/crates/solana-squared-sbf/src/program/bridge.rs`); what the program and the off-chain engine agree on is `ws: dsig-v2/crates/dsig-solana-wire/src/bridge_vault.rs`. I read both, the second in full, and the module headers of the engine (`ws: panzk/crates/panzk-zkvm/src/solana_squared.rs` and its submodules). Of the node (`ws: panzk/crates/solana-squared-node`) I read what SSQ §6 says and no source.

A vault is of one of two kinds, chosen when it is opened [READ SSQ §5; `bridge_vault.rs` `V_EXECUTION`]. One that names no step ledger settles a batch on a quorum of its committee and nothing else. One that names a step ledger settles a batch only on the quorum *and* on the program's own run of the batch's items or its own check of the batch's proof. The second kind is the subject of ember's observation, and the table below is mostly about it.

### 1.1 Item by item

| What is asked | What Solana does for it today | Cost, measured in LiteSVM | Where it strains |
|---|---|---|---|
| **Hold the money** | The vault account holds the bridged lamports, with counters of what was deposited, taken in, let out and claimed. A batch that would pay out more than was taken in is refused by the program whatever anybody signed [READ `bridge.rs` `settle`]. | part of a settlement | Nothing strains. This is what a payer is for. |
| **Order** | Deposits extend a hash chain on L1; a batch settles only from the settled state and with the next sequence number, so "a second history cannot settle" [READ QUAL, "What stands in for consensus"; `bridge.rs` `settle`]. | | L1 orders deposits and batches. It does not order *requests*: I found no rule by which a user's action, or even a pending deposit, must be taken by some batch. "It can leave a user out of a batch" [SSQ §4]. |
| **Check a certificate** | A quorum of the roster's Ed25519 keys signed the header's digest: the program reads the transaction's Ed25519 instruction and counts distinct members in one 64-bit word [READ `bridge.rs` `signatures`, `certified`]. | 4,936 units; 15,482 with a deposit; 12,430 to 18,464 in QUAL's accounting | The signatures are classical. The committee votes among itself with ML-DSA-65 and "L1 sees neither: it takes the roster's Ed25519 signatures" [QUAL]. By the layout a certificate is about 372 + 32n + 110q bytes [ARITH]: 3.7 kB at 31 members, 7.2 kB at 64. The rosters I found in tests have four and seven members. |
| **Check the proof itself** | An account is made for the proof, the proof is written into it, a check is cranked call by call, and the vault settles beside the finished check (`CHECK_OPEN`, `CHECK_WRITE`, `CHECK_CRANK`, `CHECK_FLOWS`, `CHECK_SETTLE`). Or the program runs the batch's items itself (`RUN_*`), which costs work for every action. | Over GF(2^192) at the Common128 target: 50.3 M units in 60 transactions for a batch of 3 actions, 58.2 M in 74 for 21, 64.5 M in 88 for 100, **75.3 M in 114 for a span of 1,000**. Over GF(2^320): 118 to 150 M in 108 to 158 [MEASURED via QUAL, "L1"]. SSQ's own table has 94 calls and 106 M units for 3 actions with 322 kB of proof and does not name the field. | The same proof is checked natively in **7 to 12 ms on one core** [MEASURED via QUAL, "A batch of the step ledger"]. On Solana it is cut into transactions because a transaction has 1.4 M units and a few kilobytes (HYP's cost model uses 3,805 bytes of payload), and because the verifier's field arithmetic and its 12-round Keccak permutation run as the program's own bytecode there. The fee is not the problem: at a span of 1,000 it is 570 lamports an action [QUAL]. The number of transactions, the account that must live across them, and that nobody has timed it on a cluster are. |
| **Establish what the proof leaves open** | A batch's proof names by a digest the *claims* it does not check: legs under keys the step program does not read, a key's consent to its successor, a floor, what a Solana program wrote. L1 establishes each itself (`CLAIMS_*`) or the batch does not settle [READ `claim_run.rs` header]. | A treasury's `.zolean` certificate: 98.1 M units in 110 transactions, once for a circuit [QUAL] | L1 can establish only what it can run. It reads Ed25519 keys, programs' keys and Solana transactions, and treasuries where the instance names a checker. A post-quantum wallet's leg or a gate's cannot be shown to it, so "an account under any other key in a vault that L1 checks holds what nobody can move" [AUD, open item 1]. A treasury's numbers are unary in the statement L1 writes, so none exceeds 65,536, and a circuit has some fifteen gates a row [AUD item 4; SSQ §2]. |
| **Pay exits** | A path of depth 8 under the batch's exit root; one bit a claim. | 3,464 to 9,464 units | 256 exits a settlement [AUD item 5]. |
| **Slash on evidence** | Two signed promises of one sequence number, or a lease past its deadline, take the operator's whole bond: nine tenths burnt, a tenth to whoever showed it [READ `bridge_vault.rs` `Preconf`, `burn_and_bounty`; `bridge.rs` `slash`]. | 9,169 and 2,828 units | The bond is an SPL token whose mint the vault names, and the documents call it `$DREGG`. See 1.3. |
| **Keep time** | The slot number: the lease, the unbonding window, the wind-out. | | Solana's clock is its validators' word. |
| **Wind out a dead committee** | After the lease and `V_WIND_SLOTS` more with no settlement, anybody freezes the vault. Deposits no batch took go back (`RECLAIM`); each account leaves with a path under the last settled root (`ESCAPE`), a treasury by updates its floor allows [READ `wind_out.rs` header]. Lean: `windout_solvent`, `who_could_move_it_can_leave`, `no_permanent_lock_under_dead_committee`. | | Three limits. A path needs the siblings, so it needs the last batch's data, which only the committee was obliged to have (1.2). An account under a key L1 does not read "has no way out, and had none before". "The lamports of a public pool and of shielded notes have no holder it knows", so the node's `keygen` gives a vault that can be wound out neither [SSQ §6]. |
| **Hand off rosters** | The outgoing quorum signs the next roster with its numbers, the entry before and the closing batch; L1 replaces the roster [READ `bridge.rs` `hand_off`; `bridge_vault.rs` `Handoff::followed_by`]. | | "`HANDOFF` is an L1 action that no role sends" [SSQ §6]. Members are counted in one word, so at most 64. |
| **Make data available** | Nothing. The header carries a 144-byte ZODA commitment to the batch's published data and the program stores it. | 64 KiB commits in 13 ms off chain [QUAL] | See 1.2. |

### 1.2 The one place where the committee still guards funds

In a vault that checks proofs, the header's own comment says what the quorum is still for: "The quorum still says that the batch's data was published; it cannot say what the batch did" [READ `bridge_vault.rs`, module comment]. AUD states the consequence as its third open item: "L1 checks what a batch did and not that its data can be had. Without the data nobody has the siblings an escape needs."

It is worth spelling out, because it is the hinge of everything after. A settled state is a root. To move an account one needs its record and the siblings on its path, as of that root. A batch changes the siblings of every account near one it touched. If a quorum certifies a valid batch and keeps its data to itself, the proof checks, the vault settles, and from that moment no user can open an account under the vault's root: not to transact, because no honest prover can build the next batch, and not to leave, because `ESCAPE` asks for the path. The vault can be frozen and nothing can be paid out of it. No lamport was stolen and every lamport is lost.

The same holds one level down. A child whose batches are one proof settles on its parent without its data: the parent "does not publish the child's data either: whoever holds an account there needs the child's operator, or its own copy, to learn the ledger's siblings" [READ `ws: panzk/crates/panzk-zkvm/src/solana_squared/evidence.rs`, header].

So as the code stands, a bad quorum of a proof-checked vault cannot make a false state, and can destroy the value of a true one. "At worst liveness" is right only if liveness is allowed to include "for ever".

### 1.3 What it trusts that it would rather not

1. **In a vault that names no step ledger, the quorum, for everything.** This is the vault `self-upgrade` demonstrates: "L1 takes the committee's word that the upgrade's certificate holds" [SSQ §5].
2. **In every vault, the quorum for data** (1.2), and for liveness: a batch never settles without the certificate, also when its proof is good and the operator's lease has lapsed.
3. **Ed25519 and Solana's own finality.** A forged certificate cannot settle a false state in a proof-checked vault, but it can settle a true one whose data is withheld, and a forged hand-off replaces the roster for good. Solana's validators are trusted for which history is the one and for the clock, by signatures that are classical.
4. **One sequencer for inclusion.** "One sequencer has the seat, and the network does not choose another: when it is gone, provers settle what was certified and nothing new is sequenced" [SSQ §6].
5. **Compiled Rust.** "The Rust receivers and the L1 program are compiled Rust. The theorems are about the Lean kernel, book and judge they follow" [SSQ §7].
6. **A price.** The bonded desk promises only while the value at risk is under nine tenths of the bond "taken at a price less a haircut", and "the price needs an oracle that nobody has chosen" [QUAL, "Capacity"]. The oracle is needed only because the bond is in a different asset from the promises.

A note for ember on the bond. The vault's operator bond is burnt and paid out in a token the documents name `$DREGG` [SSQ §4; QUAL]. The standing position in this repository is no staking of `$DREGG` (v2, standing positions). QUAL itself says what the bond is for: "Staking backs *promises*, not validity. A bond is needed for what the sequencer says before L1 settles and for nothing after." So nothing in the ledger's safety needs it, and what replaces it is decision 2 of section 4.3.

---

## 2. Was pqois designed for this?

### 2.1 What it was designed for

The README is one sentence: "A post-quantum L1: consensus, votes that carry release shares, an encrypted mempool, and the rest." The working design is v2 with core's replacement of the instance, and its first page says what the thing is [READ v2 §0, core §0]:

- The unit is a classical BFT instance, a roster of n ≥ 3f + 2c + 1 with every member counted, which "can be four friends, a venue's thirty operators or a hundred-member chain".
- Scale comes from composition, never from sampling: more instances, joined by certificates that name their signers.
- A step across instances is an atomic commit through an arbiter instance all parties accept, or a chain of them.
- Sealing is a policy the sender writes over authorities that never coordinate.
- Membership is each instance's business and crediting an instance is each relying party's. "No global set, no global Sybil measure, no stake."

And it says what it gives up: "a global state root, global atomic composability, uniform security, a single anonymity set, and a light client that trusts nothing it did not choose" [v2 §0]. That is the opposite of a base layer everyone settles on.

Its other files considered the base-layer position and did not take it. `integration.md` §0: "pqois has no chain, so it has no bridge to build. It has formats", and "no canonical bridge at all". `venue-hosting.md` ranks "a minimal custom chain (pqois-lite)" below an adminless program on Solana because it "needs the most operators of any option", after ember said "i don't really wanna operate any kinda infrastructure". `../landscape/11-l0-shared-security-rollups.md` §0 item 8 lists "a base layer selling ordering with sealing, or data availability, to others" as one of three places pqois could sit, with the remark that "ordering alone did not sell".

### 2.2 Where it already has SolanaSquared's shape

| SolanaSquared | pqois | How close |
|---|---|---|
| A committee with a roster on its payer, quorum by the two-thirds rule, `numbers_sound` | An instance with a descriptor; a verifier records a successor only if its numbers are sound, 2q − n ≥ f + 1 (AC items 23, 24, 28) | The same object. The workshop's Lean says where its hand-off came from: "Committee hand-offs and round-bound release (from the pqois atomic-commit design and the pqtr release rule)" [READ `ws: panzk/lean/PanZk/Zkvm/FractalSolanaSquared.lean`, header §4]. The signed bytes carry the entry before and the closing batch, which is AC's item 12. |
| "An instance can be an account of another instance"; a child "takes no more than its port, whatever it proves" | Instances as witnesses and arbiters of each other; an asset's home "counts what it holds" per domain (`integration.md` §5.3) | The same containment, reached from two sides. SolanaSquared proves it at every depth (`fractal_conservation_all_depths`). |
| Slashing on evidence: two promises, a lapsed lease, a seed given out that no lock asked for | Evidence in place of stake: two contradictory certificates convict f + 1 members of one roster (AC §1.3; core §1.6) | Same idea of evidence. SolanaSquared attaches a bond to it; pqois attaches eviction and nothing else. |
| Orders sealed to tickets of a round, opened by the batch the committee locks; a left-out order stays sealed | Tickets for non-inclusion privacy (v2 §2.6); release after decision (v2 §2.2) | The same code: `blind_seq` imports `pqtr_sched` and `pqtr_core` [READ `ws: …/solana_squared/blind_seq.rs`, imports]. |
| A member writes what it votes, releases or signs to its log, with `fsync`, before it is sent | Rule P: puncture before send (H3b §1.1) | Same discipline, one step short: the log records the vote, and under Rule P the log *is* the key. |
| The committee "votes twice on a batch, by Tendermint's rule ... because opening cannot be undone" | "Every instance releases after deciding, and the release is proved" | pqois's reason for consensus and SolanaSquared's are the same sentence. |

### 2.3 Where pqois has no answer

Each of these is an open variable in `variables.md`, with options listed and none chosen [READ `variables.md` X1 to X9; `limits.md` §4 to §6, §10; `questions.md` Q15]:

- **Execution.** No data model, no machine, no rule for who re-executes. A sovereign cell's "validity evidence is the receiver's choice among re-execution, witness re-execution, watchers, bisection and a recursive proof" [v2 §2.8]. `integration.md` §5.2 goes further: "What a foreign chain can never check is a pqois asset's validity". SolanaSquared refutes that sentence on Solana itself.
- **Proof verification.** No proof system is named anywhere except Dovetail, which proves that signatures exist and nothing else (AG §0 item 6).
- **Data availability.** Five options (X5), a table of bounds, no rule.
- **Fees.** Q15 asks what they are for. Nothing is charged for anything.
- **Proposers, inclusion, exits.** Who proposes inside an instance and what a user does when left out are not treated. Exit is listed as open for cells ("who attests the step that leaves captured witnesses", v2 §2.8).

### 2.4 And where SolanaSquared has none

The gaps run the other way too, and pqois fills each: a second sequencer when the first is gone; rosters that actually change; a certificate the payer can check that is not classical; what a retired committee can still sign (ER's closed epochs); a step between two ledgers with no common payer (AC); a relying party that picks its own threshold (core §0 item 4); and no token.

So the plain answer is no, and the useful answer is that each has what the other lacks.

---

## 3. The ideal chain, derived

### 3.1 The observation, and its condition

Take a ledger with a root s, a transition relation, and proofs that s' follows from s. Let its payer release an exit only if the exit is in a state reached from the last state it accepted by a proof it checked. Four things follow, and I give them in the order in which each depends on the one before [INFERRED throughout].

**(a) Validity needs no committee.** Whoever proposes, the payer accepts no state in which a balance appeared from nowhere or moved without its key. This holds against every member of every committee, and against the sequencer. It rests on the proof system, on the program that was proved, and on the payer's verifier being that proof system's. SolanaSquared's `corrupt_committee_cannot_settle_unverified_claim` is this statement for its vault.

**(b) Uniqueness is the payer's own consistency.** The transition relation is not a function. From one state there are many valid successors: different orders, different sets of requests taken in. A proof says a successor is valid, not that it is the only one. If the payer accepted two, it would pay two sets of exits out of one vault. So the payer must accept one chain of states, and "first valid proof to arrive" is a perfectly good rule *if the payer is one consistent machine*. The child therefore needs no agreement protocol for the safety of funds. It needs its payer to have one.

**(c) The data must be where the payer is.** This is 1.2. A root is a hash; the next prover and every exit need what is under it. If the party that can withhold the data is the party being distrusted, (a) and (b) protect the vault's balance and nothing protects its users.

**(d) Then, and only then, the child's committee guards no funds.** With (a), (b) and (c) at the payer, the worst a child's sequencer, committee, or a sample of one can do is: stop (liveness), leave someone out (censorship), order and choose in its own favour (fairness), read a sealed order before it should (fairness again, for the batch concerned), and break a promise made before the payer settled (a loss to whoever acted on the promise, up to what they staked on it).

ember's sentence is (d). Its condition is (c), and (c) is false in the tree today. The first property of an ideal base is therefore not a faster verifier. It is that **the payer keeps the data of what it settles**, or checks that anyone can get it.

### 3.2 What a child's consensus is for

If funds do not need it, why does SolanaSquared's committee vote twice on every batch? Three reasons, each of which the base can make smaller, and one of which it cannot remove.

1. **Speed.** The payer settles at its own pace. A user who wants an answer sooner takes a promise. A promise by one operator is a signed pre-confirmation; a promise by a committee is a certificate. Neither binds the payer. How much a user may stake on one is the user's question, and core already has the right shape for it: "finality for anyone outside the instance is k RATIFY messages on one chain ... the relying party picks k" (core §0 item 4).
2. **Fairness, through sealed orders.** If whoever proves first chooses the order and the content, every batch is an auction for that seat. Sealing the orders removes the content from the sequencer's view, and then something must fix the batch *before* it is opened. The fixing must be unique, because, in QUAL's words, "opening cannot be undone: two locked batches would open two sets of orders and settle one". This is the one job that is agreement in the proper sense, and it exists because of release. It is pqtr's thesis seen from the tenant's side.
3. **Not wasting proofs.** A lease on the next batch keeps provers from racing. This is coordination, not safety, and a lapsed lease already opens proving to anybody.

What the base can do for each: for 1, be fast itself, so that fewer promises are needed; for 3, hold the lease and the clock, as Solana does. For 2 the base can host the lock (the child's orders are sealed to the parent's validators and opened by the parent's decision), and then the child needs no committee at all, only a sequencer. That is the lightest child there is: **one seat, a lease, sealed orders opened by the parent, a proof per batch**.

And one thing the child's consensus is *not* for, which the base must supply: a way in for a user the sequencer ignores. A request posted at the payer that every later batch must take or prove impossible is forced inclusion. It bounds censorship by the payer's latency. Solana's vault has the queue for deposits and no obligation to drain it.

### 3.3 Who guards what, and where a sample is acceptable

"A sample" below means a subset that somebody other than the affected party drew, by lot or by rotation. A subset a sender names for its own message is not a sample; it is the sender's trust.

| Role | What a bad set holding it can do | So it guards | A sample? |
|---|---|---|---|
| Uniqueness of a ledger's history at its payer; finality of a root | pay twice; show two parties two histories | **funds** | No. A full set with every member counted, or holders the participant chose. |
| Roster hand-off of that set | everything above, for ever | **funds** | No, and its retired keys must be dead (3.5, signatures). |
| Keeping the data of what was settled | freeze every account (1.2) | **funds** | No for a small set's *word* that data exists. Yes for sampling *of the data* by a client against a commitment, which is a check, not a delegation, and for any-trust archives the holder picks. |
| Validity | nothing, if the payer checks the proof | nothing held by people | There is no set to sample. The trust is in the proof system (3.5, verification). |
| Custody and threshold signing keys; a dark book's shares; a shuffle's permutation; long-lived master keys | take the money; read what was never to be opened | **funds or lasting secrets** | No. |
| Ordering inside a child; proposing; proving | stop, censor, reorder | liveness and fairness, bounded by forced inclusion and exit | Yes. One seat is enough. |
| Pre-confirmation | break a promise | what each promisee staked on it | Yes, if the promisee picks its own threshold and cap. |
| Keys of orders sealed until the lock, one per ticket, erased after | read a batch early; refuse to open it | the fairness of that batch | Yes, with the two cautions below. |
| Clock and absence (lease lapsed, deadline passed, committee dead) | slash an honest bond; freeze a live child early, which pays everyone and ends the child | bonds and liveness | It is the payer's own set in any case. |

Two cautions on the sealed-order row, from asking what an adversary that supplies its own inputs can compute.

First, the difference between an order that is sealed *until the lock* and one that is *never opened* is the difference between rows. SolanaSquared's blind sequencing opens every locked order to everyone; the secret lasts one batch. The price-only clearing (`pqtr: papers/clearing-price`) never opens the book; a committee that holds its shares holds positions and intentions for as long as they matter. The first can sit with a subset. The second cannot. The same committee software serves both, so the distinction has to be in the descriptor, not in the reader's head.

Second, early reading leaves no evidence: "More than f colluding members (q − f of them) read orders early, and no evidence shows it unless they publish a seed" [QUAL]. A bad sample is not caught and rotated out; it reads every batch of its tenure silently. "At worst fairness" is right, and the fairness lost cannot be priced, slashed or noticed. The answer that keeps the role light is the sender's: construction A lets a sender add holders of its own choosing to the formula (an AND with members it trusts, or with another instance), at 1,120 bytes a holder.

A remark on the threshold. `blind_seq` fixes the opening threshold at q − f ("More than the corrupt ones, and no more than a quorum has honest ones"), which is f + 1 at 3f + 1. core's release rules make this the sender's dial: under R2 a member releases once it holds the certificate, every correct member eventually does, and the threshold can be anything up to q, so that reading early takes as many members as deciding [core §3.1 to §3.2; the application to `blind_seq` is INFERRED]. SolanaSquared would get that dial from core unchanged.

### 3.4 What the root's consensus is for, and how light it can be

Put together: a root's validators are needed for exactly four things. They say which history is the one (3.1 b). They keep the data (3.1 c). They are the clock for leases, deadlines and wind-outs. And, if sealed orders are opened by the root, they hold the keys of a batch and release them on their own decision.

They are *not* needed to execute user programs, to check user signatures, to price a contended global order, or to vouch for validity. So:

**Does the base need 3f + 1 validators signing everything? It needs them signing one thing per height.** A root's block is a list of child headers, each with a proof and its data, plus the root's own port movements, forced requests and lane statements. A validator checks the proofs (milliseconds each), stores the data, and signs one statement that says "this block, on this chain, and I have its data". Every child settlement in the block is covered by that one signature. Nothing a user does inside a child is seen, let alone signed, by the root's validators.

**How many validators, and who?** As many as the asset's holders credit. This is where pqois's answer is better than a chain's: there is no "the" base. A root is the home somebody chose for an asset, and v2's range applies unchanged, from four to a hundred members with flat votes, and beyond that with a collector and one proof per certificate (AG §3). What cannot shrink is the rule inside the set: every member counted, f < n/3 with crash faults on top.

**Do the root's members re-execute?** They may check the proof or run the batch; for themselves either is sound. What matters is that outsiders (a child, a vault on another chain, a light client) never need to take the members' word for what a block did, because the block carries its proof. The proof takes longer to make than a block takes to decide (3.5), so the order and the data are final first and the proved state follows. v2's variable X4 has this as option (e), "by tier".

**Fees.** `limits.md` §6 separates three jobs of a fee: paying for resources, admitting traffic, and allocating a place in one global order, and calls the third "a rent on a bottleneck". On this base the third job is absent at the root, because the root orders headers and not trades; contention lives inside each child, which prices it as it likes. The root charges for bytes kept and milliseconds of verification. SolanaSquared's fee already has this form ("published bytes, its trace bits, a tenth over the two and a tip", QUAL), and its four recipients (settler, prover, seat, committee) are the roles of 3.3.

### 3.5 The properties, one at a time

Each paragraph ends with what exists, what is designed, and what is missing.

**Native verification of the proof system the ledgers use.** The cost on Solana is in 1.1; natively it is 7 to 12 ms and the proof's 274 to 380 kB. So on the ideal base the scarce thing is bytes, not computation, and three consequences follow. One proof should cover as much as possible: a span of 1,000 actions is 380 kB, where ten batches of a hundred are ten proofs [QUAL, "Many batches, one proof"]. Claims should be established by the base in native code, which removes AUD's first open item entirely: a base that can check ML-DSA, a one-time signature, a `.zolean` certificate and a gate's proof strands no account. And the base should not be told *which* proof system: a vault already "names the keys of its proofs", up to sixteen [READ `ws: …/dsig-solana-wire/src/semvm/settle.rs`], which is AG §8.3's "make the proof system a choice in the acceptance policy" already built.

One more consequence, which I think is the most important of the three. When safety rests on a proof system and not on people, the residual risk is a soundness error: in the system, in a verifier, or in the unproved step from a circuit's description to the circuit that is proved (SSQ §7 names that step). AG §8.2 says of such a break that it is "silent and total for every consumer at once". The only defence that does not depend on the thing that failed is a limit the payer enforces by itself: a port that lets out at most so much per interval, raised only with a delay. `integration.md` §5.4 has the bound (loss at most the standing allowance plus rate times time to notice). SolanaSquared has the mechanism for one kind of account: a treasury's floor is a relation that "no later key of it can leave". **A floor on every port** is the same idea applied to a child, and it belongs in the base.
*Exists:* the verifier, in Rust and as a Solana program; the engine's own receivers; floors for treasuries; vaults that name their keys. *Designed:* nothing more. *Missing:* a floor on a child's port; the verifier as the state machine of a root.

**Post-quantum signatures and their aggregation.** There are three places a signature could appear, and the ideal base has a different answer at each.

- *Users.* None reach the base. An account is under a verifier key, and its legs are proved: by one-time hash keys the step program reads, by a quorum of ML-DSA-65 devices whose signatures are in the leg or left to one proof a batch, by a circuit. One proof of the signatures is shorter than the signatures from about 50 on (64 signatures: 212 kB as they are, 178 kB proved in 5.6 s) [MEASURED via QUAL, "Votes and wallets"]. Signature bytes, which `variables.md` X8d calls the dominant cost of a post-quantum chain, are a prover's cost here and not the chain's.
- *Validators, inside an instance.* One-time hash signatures at positions (epoch, height, view, kind) of a tree the validator committed to, with the position erased, durably, before the signature leaves. This is H3a §2 and H3b §1, and as of 2026-12-22 it is code: `pqtr: crates/pqtr-sched` has `Voter`, `VoteRecord`, `DoubleVote` and the durable erasure, with a test that a restart at any point never uses a position twice [READ its README, "One-time votes"]. Measured there on one core: 209 µs to check a vote at w = 16, 1.73 ms at w = 256, 3.5 µs for a vote that names no digest, against 95 µs for ML-DSA-65; "a faster hash is the thing to change". A certificate for an outsider is a list: 24.9 kB at 31 members, 79 kB at 100 [H3a §2.3].
- *Validators, where instances meet.* Two candidates. Dovetail over an epoch ML-DSA key: 2,100 signatures of 100 instances in 111,601 bytes, proved in 0.96 s [MEASURED via AG §1.3], resting on Module-SIS with a classical-only analysis. Or the base's own proof system over the hash votes themselves: a certificate of 21 one-time signatures at w = 16 is about 7,560 hash calls, and the workshop's hash coprocessor proves a compression in about 110 µs [MEASURED via HYP §6], so about 0.8 s of proving for a 31-member certificate and 2.6 s for a 100-member one [ARITH; the two numbers are for different hashes and nobody has run this]. If that holds, a base whose validators vote with the hash its proof system has a coprocessor for needs no lattice assumption anywhere in its own path, and a certificate becomes a fact a batch can prove. That is decision 4.

What a retired set can sign is part of this property. A hand-off is only as good as the old keys are dead. ER's lemma is exact about it: if at most κ + q − n − 1 members were corrupt when the hand-off certificate existed, every certificate of that epoch ever made is on the chain the hand-off closed, and up to n − q honest members who never signed the hand-off still hold keys and are counted [READ ER §2]. With no stake and no unbonding period this is the only thing standing between a light client and a history rewritten years later, and it is a hypothesis about what honest machines do that nobody can check from outside.
*Exists:* one-time votes with durable erasure; stripped legs under one proof; Dovetail measured on our certificate shapes; the closed-epoch lemma in Isabelle (`closed_epoch`, `proofs/atomic-commit/confirmed/Closed_Epochs.thy`, in the sessions the build record of 2026-12-22 lists as built). *Designed:* the split of votes inside and an epoch key at the joint (H3a §2.4, H3b §1.2). *Missing:* the agreement protocol itself with these votes (3.5, next paragraph but one); the hash-vote certificate inside the workshop's proof system, unmeasured; a choice between the two joints.

**Key release coupled to finality.** A sealed order opens when and only when the decision that orders it is final, and one that was left out never opens. All three parts are built: the rule for when a validator may release (`pqtr: papers/consensus-release`, machine-checked for Tendermint and CometBFT's lock), the keys with no joint setup and one per ticket (`pqtr: papers/silent-release`), and their use in a ledger with a proof (`blind_seq`, with `excluded_order_stays_sealed` and `no_cross_round_share_leak` in Lean). The costs are known: a ciphertext grows by 1,120 bytes a holder, so 5.1 kB at four holders and 72 kB at 64 for a 465-byte transaction; a member's release for a full batch of 32 tickets is 256 bytes; from lock to plaintexts takes 15 to 237 ms [MEASURED via QUAL, "Blind orders"].

What the base adds is where the lock lives. Today a child's committee locks and a different chain settles, so there are two decisions and the first is not final in the second's sense. On a base that opens orders by its own decision the lock *is* the finality, the child needs no committee, and core's rule menu applies: "secrecy fails only when the sender's own finality rule fails" (core §3.6). The cost is the ciphertext: sealed to all hundred validators of a root, an order is 112 kB. So either the sender names a subset (3.3), or the root holds a jointly generated key (1,088 bytes to seal to a packed ML-KEM pool, with the caveats of v2 §7 item 5; or the 2f + 1 scheme of `pqtr: papers/tske`). A jointly generated key that lives for an epoch is a lasting secret in the sense of 3.3, even though each order is not.
*Exists:* everything for a committee of up to 64. *Designed:* R1, R2, R3 and sender-chosen thresholds (core §3). *Missing:* the `release_after_certificate` statement (core §3.7), which is quorum intersection over signers and small; a measured sealing cost at a root of a hundred.

**Recursion and atomic commit as first-class operations.** These are one property with two cases, and seeing why tells you when each is needed.

*Under a common ancestor, atomicity is one action of the ancestor's kernel.* An action has legs, the kernel requires every asset's movements to add up to nothing, and a leg under a child's key is a batch of that child with the lamports it moves between the child's port and the rest [READ `solana_squared.rs` `balanced`, `VkAccount`; `evidence.rs` header]. So a step that moves value out of one child and into another under the same parent can be one balanced action with two legs, each a proof, and it then happens in both or in neither because the parent's batch does. No lock, no arbiter, no timeout. This is v2 §6's "put the parties in one instance", made cheap by the fact that the instance they share only has to check two proofs. I did not find a test that settles two children in one action; the kernel's shape allows it and the claim is [INFERRED] to that extent.

*Without a common ancestor, it is atomic commit.* Two roots are two homes that chose different validators. For them AC's protocol is the operation: lock in each, confirm, one decision at an arbiter or a chain of arbiters, apply in each, with every certificate checked from the transaction's own anchor across hand-offs. Agreement needs one safe arbiter; termination needs all of them live; the trade is Lamport's and every point of it is attained; safety, validity, accountability, termination and the bound are machine-checked [READ the paper's abstract; AC "Superseded in part"; `../../papers/atomic-commit/TERMINATION.md` §1 to §2]. With one arbiter a step is about 14 message delays, and one certified step more with confirmations [AC §2.4; TERMINATION §2].

What each gives the other. Proofs give atomic commit a receipt that says a locked object is *worth* what it claims, which `integration.md` held to be impossible. Atomic commit gives recursion its top: the recursion does not have to end in one chain.

*Exists:* child instances by re-execution and by one proof; a fold of two consecutive batches' proofs into one (`ws: …/step/fold.rs`, for batches of one form that leave no claims); nested settlement and conservation at every depth in Lean (`fractal_settlement_sound`, `fractal_conservation_all_depths`); the atomic-commit protocol, its model and its Isabelle development; `Resolver` lanes in `pqtr-sched`. *Designed:* convicted arbiters counted for both outcomes, so that a fork no longer blocks (ER §3; H3b §5). *Missing:* the first implementation of atomic commit (AC §7 is a plan with no code); a receipt that carries a proof; the two-children action as a test.

**Light clients.** SolanaSquared's light client holds one roster, follows hand-offs, checks a certificate, samples the data and opens one account: 1.7 to 2.1 ms, 33,656 bytes of samples and 1,128 of path for a treasury [MEASURED via SSQ §1]. What it does not do is in the code's own words: "The batch's execution is the committee's word: a light client checks none of its proofs" [READ `ws: …/solana_squared/batch.rs`, `light_verify`]. On the ideal base it checks the proof too, 274 to 380 kB and about 10 ms, and then the division of trust is the one of 3.3: the roster for which history, nobody for what it did. Three things make it cheaper than that sounds. The header's 144 bytes serve as the availability commitment and as the proof's opening of the data at once (`zoda_header_is_da_and_pcs`), so the sample and the proof are about the same bytes. A chain of blocks folds (the fold above), so a client that was away checks one proof, not one per block. And if certificates are provable (signatures paragraph), the hand-offs fold with them, which is the only known way out of "one hand-off per change, back to a trusted starting point" (`limits.md` §10).
*Exists:* the client as described; the fold of two batches. *Missing:* a client that checks the proof; a fold over hand-offs.

**Exits when everything above is dead.** An exit needs four things: the asset somewhere outside what died; a rule the payer runs with nobody's help; the data under the last root; and a clock that says "dead". For a child of a live payer, SolanaSquared has the rule and the clock and the theorems (1.1), and lacks the data (3.1 c) and a way out for value that has no single holder. On the ideal base the data is the payer's, an account under any key leaves because the payer can check any key's leg, and pooled and shielded value needs rules of its own: a pool's lamports to its providers' claims, a note to whoever proves it unspent under the last root, which a native verifier makes affordable. Neither is designed.

For a dead *root* there is no payer to run a rule. What a holder has is the last certified header, its account with a path, and a proof of how the state came to be. That is exactly breadstuffs' sovereign cell, where the holder keeps the state and the federation only a commitment (v2 §2.8), and it is all any design can give: whoever credits the holder next does so by their own choice, and if two successors both honour the same state the asset has forked. An asset whose home is elsewhere does better. Lamports that never left the Solana vault leave by the vault's wind-out, whatever became of the instance that ordered them (section 5).
*Exists:* wind-out with its theorems, for accounts under keys the payer reads. *Missing:* the data; exits for pools and notes; any statement about a dead root.

---

## 4. A concrete sketch

### 4.1 The protocols

All of it is assembled from parts named above. "Measured" sizes are other files' measurements, with the tag of 3.5; the rest is arithmetic or design.

| Protocol | What it is | Size and cost | Status |
|---|---|---|---|
| **Agreement in a root** | A signed three-delay protocol at n ≥ 3f + 2c + 1 whose votes are one-time: PROPOSE and NOTARIZE are hash signatures at a position, FINALIZE and SKIP are the release of the position's seed (H3b §1.2) | Received per validator per height: 44.4 kB at n = 31, 146.5 kB at n = 100 [READ via H3b, arithmetic]. Checking: two digest votes from each peer at 209 µs is 13 ms and 41 ms [ARITH from the measured 209 µs] | Votes built and measured. The protocol's rules with these votes: not chosen, not proved |
| **RATIFY** | After executing height h, one one-time signature on (instance, epoch, h, closing digest of the epoch before, chain digest, "I hold this block's data", release shares). A validator ratifies only what extends what it ratified. Final for an outsider is k of these, k the outsider's choice | 608 bytes plus header; a list for an outsider is 24.9 kB at n = 31 | In `pqtr-bft` (`msg.rs`, `node.rs`); the accountability lemma is machine-checked for it (AC) |
| **Rule P and closed epochs** | Erase the position, durably, before signing at it; erase the epoch before signing its hand-off | Key state 13 kB a validator [H3a §2.2] | Built in `pqtr-sched`; `closed_epoch` machine-checked; that a node really erases across a crash is a property of code, tested and not modelled (ER §6 item 6) |
| **A block** | Child headers, each 372 bytes, with a proof and the published data; port movements; forced requests; lane statements; one proof of the root's own step | A child's proof: 274 kB (21 actions) to 380 kB (a span of 1,000), checked in 7 to 12 ms. Made in 12 to 24 s on one core, 0.6 to 1.3 s with a graphics card, 61 s for the span on eight threads [MEASURED via QUAL] | Header, proof and engine exist. The root's own step as a state machine under `pqtr-bft`'s `App`: not built |
| **Data** | The block's validators keep what it publishes, under the 144-byte commitment the header already carries; RATIFY says so. A child's data is published with its header | 64 KiB commits in 13 ms, 1 MiB in 173 ms; about 465 bytes an order plus the accounts written [MEASURED via QUAL] | Commitment and sampling exist. The rule that the payer keeps it: missing everywhere |
| **Forced requests** | A request, or a deposit, posted at the payer must be taken by the child within a stated number of the payer's heights, or the child's next header does not settle | a digest a request in the header's chain (design; nothing to measure) | Deposits have the queue (`deposit_link`); the obligation is missing |
| **Sealed orders** | A ticket reserved a batch ahead; the order sealed to a formula over holders' ticket keys; opened by the decision that locks the batch; release under R1 or R2 | + 1,120 bytes a holder; 256 bytes a member to release 32 tickets; 15 to 237 ms from lock to plaintexts at 4 to 64 holders [MEASURED via QUAL] | Built for a child's committee. Opened by the parent's decision: not built |
| **Promises** | A pre-confirmation is a signed statement of a batch digest at a sequence number; two of them for one number are evidence | 80 bytes signed | Built, with a bond (decision 2) |
| **A floor on a port** | A child's port releases at most a stated amount per interval of the payer's heights; raising it takes effect after a delay | one counter and one rule | Treasuries have it; ports do not |
| **Atomic commit** | Lock, Confirm, Commit or Fail, Apply, as statements of a block; receipts are a statement, a path and a certificate, plus a proof where the object's worth matters | about 14 message delays with one arbiter; 138 kB of lists for a two-party commit at n = 31 with no shared heads, a few kB when receipts share a head [AC §2.4; AG §5.4] | Protocol, model and proofs exist; no code |
| **Wind-out** | Freeze after the lease and a window; reclaim, escape, and a treasury's updates | as on Solana, without the transactions | Built for Solana; pools and notes missing |
| **Light client** | A roster, hand-offs, k RATIFY, the block's proof, a sample, a path | 24.9 kB + 274 to 380 kB + 33.7 kB + 1.1 kB at n = 31 [ARITH on the measured parts] | The parts exist; the client that checks the proof does not |

A root built this way has a hot path with no lattice assumption and no signature longer than 1.2 kB, a block whose validity nobody has to take on trust, and validators that run no user code. What it does not have is throughput to boast of at the root: the root settles children, and a child with a graphics card proves a hundred actions in 1.3 s. That is deliberate. Capacity is added by adding children, and v2's first principle ("scale comes from composition") holds one level down with proofs in place of certificates.

### 4.2 What would have to be true and has not been checked

- That a three-delay protocol at n ≥ 3f + 2c + 1 is sound when half its votes name no digest. H3a §6 item 6 names the condition: a finalize vote that names nothing "must only ever follow a unique notarised block in its view".
- That the proof is fast enough beside a block. With a graphics card it is; on one core it trails by tens of blocks, and outsiders wait for it.
- That hash-vote certificates are cheap inside the workshop's proof system (3.5). If not, the joint is Dovetail or lists.
- That a floor on a port can be stated so that an honest child is never stuck behind it. A treasury's `VaultLive` is the model: from every count, some accepted update releases something.

### 4.3 The decisions that are ember's

**1. Where the funds live, and so whether anybody launches anything.** Three positions. (i) Funds stay in the vault on Solana, which checks proofs; a pqois instance replaces SolanaSquared's committee and sequencer and adds what Solana lacks. Nobody launches a chain; the instance's operators are the parties that would have been the committee; this is "settle on both" in section 5 and it is what I recommend as the first position. (ii) A root that is the home of an asset of its own, which somebody must found and others must credit. (iii) Solana only, with its limits repaired where they can be (data posted to Solana, a hash-based certificate). The landscape note's reading of what the market wanted is "a settlement bridge to a large asset base plus cheap data availability" and not a leased validator set or ordering by itself (`../landscape/11…` §0 items 2 and 3); ember's own reading in `venue-hosting.md` is that operating infrastructure is not wanted. Both point at (i).

**2. What stands behind a promise.** Validity needs no bond (QUAL says so). A pre-confirmation is a promise, and something must make breaking it cost. The options: nothing but evidence, eviction and a cap each relying party sets for itself, which is pqois's standing position; collateral *in the promised asset*, which is not a staked token and needs no price oracle because the bond and the exposure are the same thing; or the `$DREGG` bond the workshop's vault has now, which conflicts with the position recorded here on 2026-12-21. This is a legal question as much as a design one and I do not decide it.

**3. Who holds the keys of sealed orders by default.** Section 3.3 says a subset is acceptable for orders that open at the lock and not for secrets that last. The decision is the default: all members of whatever body decides (72 kB an order at 64, 112 kB at 100); a rotating subset (cheap, and a bad one reads its tenure unseen); or a jointly generated key (small ciphertexts, a ceremony, a lasting secret). With any of them the sender can add holders. Related and also ember's: whether a dark book ever runs on a child's committee, or only on a body its traders chose.

**4. What the base is allowed to assume.** Three assumptions enter, and each can be refused at a price. *Erasure*: closed epochs, and with them every statement about a history that cannot be rewritten, rest on honest machines destroying keys. H3a's judgement is that "for a system with no stake and no trusting period it has to be in some form". *The proof system's analysis*: the workshop's targets are classical random-oracle statements at Common128 by ember's decision of 2026-12-17 to "use the parameterization other people use", taken when bytes on Solana were the cost [READ HYP, "Ember's decisions"]. On a base that checks natively, bytes are cheaper, the stricter targets cost 1.5 to 2 times the queries, and the base is the one place where a break is total. The decision is worth taking again for this setting. *Lattices in the base's own path*: none are needed if votes are hash-based and joints are lists or hash-vote proofs; Dovetail at the joint is smaller and brings Module-SIS in. Users' ML-KEM for sealing and ML-DSA for wallets are theirs either way.

### 4.4 The order in which to build and to prove

ember wants proof effort on our own protocols. Every item below is one; none is a model of somebody else's implementation. Proof items are marked ⊢.

1. **The payer keeps the data** (workshop). A settlement carries its published bytes, or a digest the payer saw them hash to, bound to the header's commitment. On Solana this is instruction data and one comparison; it turns "the quorum says so" into "anyone who watched has it". ⊢ `windout_solvent` and `no_permanent_lock_under_dead_committee` restated with the availability hypothesis made explicit, and discharged where the payer has the bytes. This is the cheapest change on the list and the one that makes ember's observation true.
2. **Forced requests and a second seat** (workshop). ⊢ that a request posted at the payer is in the ledger within the stated heights or the vault can be wound out.
3. **RATIFY with one-time votes over `pqtr-bft`**, and the committee of a SolanaSquared network run on it in place of its own vote code. Both halves exist. ⊢ `release_after_certificate` (core §3.7): at most one chain opens while b ≤ 2k − n − 1, whatever the agreement did. It is a statement about RATIFY alone.
4. ⊢ **The agreement protocol with these votes**, once, over abstract thresholds (core §2.4, approach 2), instantiated at 3f + 1 and at 3f + 2c + 1. This is the largest proof on the list and the one the rest of the stack leans on.
5. **A root**: the step ledger's kernel as the application of that instance, with native checks of child proofs and claims, and a floor on each port. ⊢ the base-layer theorem in one statement: for a child of a root whose validators are safe, no set of the child's members, sequencers and provers changes any account except by a step its key allowed, and every account can leave after a wind-out. Its parts are theorems already (`corrupt_committee_cannot_settle_unverified_claim`, `windout_solvent`); the join is new.
6. **Atomic commit, first implementation** (AC §7's steps), then receipts that carry proofs. ⊢ the convicted-arbiter rule with ER's two remaining hypotheses removed (ER §6 items 1 and 2).
7. **The light client that checks the proof**, then the fold over hand-offs. ⊢ that what it accepts is a state of the chain its roster certified.
8. **Exits for pools and notes.** Design first.

Items 1 and 2 belong to the workshop's session and should go to it as notes, not be built from here.

---

## 5. Moving SolanaSquared, or settling on both

**What moving would mean.** The vault's instruction family becomes the root's native state machine. Concretely: `SETTLE` beside `CHECK_*` becomes one transaction with the header, the proof and the data; `CLAIMS_*` become native checks, so every kind of key settles and leaves; `HANDOFF` becomes the instance's own hand-off with closed epochs; `SLASH_*` becomes evidence that the instance's validators act on; `WIND_OUT` keeps its rule with heights for slots. The Ed25519 certificate, the 64-member word, the 256-exit record and the unary numerals go, since each is a limit of the host and not of the design. What is lost is the asset base: the lamports and tokens a Solana vault holds are Solana's, and a new root has none of its own until somebody issues one there.

**What settling on both would mean.** The money does not move. The vault on Solana stays the payer for everything bridged from Solana, checks proofs as it does now, and winds out as it does now. A pqois instance takes the place of the committee and the sequencer:

| Job | Today | With a pqois instance beside the vault |
|---|---|---|
| Which batch is next | one seated operator; the committee's two votes for sealed batches | the instance's decision; proposers rotate; a request posted on Solana is forced |
| Data | the committee's word | the instance's validators keep it and RATIFY says so; the bytes are also posted to Solana, so that the wind-out does not depend on the instance |
| Sealed orders | the committee's ticket keys, threshold q − f | the same keys, under the release rule the sender picks |
| Certificate shown to Solana | Ed25519 signatures | a list of one-time hash signatures. `integration.md` §0 item 7 prices a 3-of-4 list at 3.6 kB and about 116,000 units in one transaction, and a 67-of-100 list at 81 kB in 22 transactions [READ via `integration.md`; a model, not a measurement]. For a larger roster the certificate can be a claim of the batch's proof instead (3.5), and Solana then checks one proof and no signatures |
| Rosters | fixed | hand-offs with erased epochs, recorded on Solana as they are now |
| Other ledgers | none | atomic commit with any instance, including ones whose funds are in other vaults or on other chains |
| When the instance dies | the vault freezes and pays out, if the data can be had | the same, and the data can be had |

Two payers for one ledger would be a mistake, and this is not that: there is one payer per asset. A ledger whose accounts hold lamports from Solana and an asset whose home is a pqois root has two ports, one at each home, and each home pays only its own. Conservation is `fractal_conservation_all_depths` with two parents in place of one, which is not proved in that form. A step that moves both assets at once is an atomic commit between the two homes with the ledger's proof as the object locked.

**What it costs to try.** The first two items of 4.4 are changes to the Solana program and need nothing from pqois. The third is the join, and both sides of it exist as code. Nothing in "settling on both" needs a new validator set to be recruited, a token, or a bridge that holds anything.

**What it would not give.** Solana remains the judge of which history its vault pays, by classical signatures, and its clock remains its validators'. A user who cannot accept that needs an asset whose home is a root they chose, which is position (ii) of decision 1.

---

## 6. Claims here that most need scrutiny

1. **"With the data at the payer, a child's committee guards no funds"** (3.1 d). I argued it from the shape of the vault and from theorems whose statements I read by name in SSQ's table, not in Lean. The pre-confirmation row is the weak one: a user who treats a promise as final has staked funds on the committee, and "up to what they staked" is only a bound if something makes them state it.
2. **"Atomicity under a common ancestor is one action with two legs"** (3.5). Read off the kernel's types; no test found; the interaction with each child's own deposits and exits inside one parent action is not examined.
3. **The hash-vote certificate inside the proof system** (3.5). Two measured numbers of different kinds multiplied together.
4. **"A root executes almost nothing."** True of user programs. The root still runs the step kernel for its own accounts, the forced-request queue, lanes and floors, and I have not sized that.
5. **The certificate's size on Solana** (1.1) is arithmetic from the layout of the Ed25519 instruction as the program reads it. I did not build a transaction.
6. **Sealed orders opened by the parent** (3.2) moves a child's order flow in front of the parent's validators as ciphertexts and its metadata in the clear ("who pays, the size, the trace bits asked for", QUAL). Whether that is acceptable to a child that wanted its own committee is not a technical question.
7. **Nothing here is about the anonymity layer.** v2 §2.10 and the shuffle are untouched by this note, and a base that sees every child's header sees who settles when.

## 7. What I read, and what I did not

**The workshop** (at its commit of 2026-12-22 21:57). In full: SSQ, QUAL, AUD; `bridge_vault.rs`. In part: `bridge.rs` (`signatures`, `certified`, `executed`, `proved`, `settle`, `claim`, `hand_off`, and the doc comment of every other function); HYP (sources, ranked findings, §6, §7, ember's decisions and the common profile; not §1 to §5 or the per-tier tables); module headers and the first 100 to 200 lines of `solana_squared.rs`, `blind_seq.rs`, `batch.rs`, `evidence.rs`, `step/fold.rs`, `step/claims.rs`, `claim_run.rs`, `ledger_run.rs`, `wind_out.rs`, `semvm/settle.rs`; the header and theorem names of `FractalSolanaSquared.lean`, the theorem names of `BlindSequencing.lean`, the header of `SolanaSquaredBook/Liveness.lean`. Not read: any Lean proof or full statement; the node's sources beyond SSQ §6's description; the tests; the proof system's own code. I started from a search of the whole tree for the name, which is how the Lean header that credits pqois turned up.

**This repository.** In full: README, core, `venue-hosting.md`, ER, `retired-sampling.md` to its "Kept" table. In part: AG (§0 to §2, §4, §5, §8); v2 (§0, §1, §2.8 to §7); AC (the corrections list, §0, §2.4 to §2.6, §7); TERMINATION (§1 to §2); `integration.md` (§0, §5); `limits.md` (§4 to §6, §10); `variables.md` (X1 to X9); `questions.md` (Q15); `../landscape/11-l0-shared-security-rollups.md` (§0 and the first table). Headings only: `open-problems.md`, `participant-trust.md`, `questions.md` otherwise. Not opened: `committees.md`, `thresholds-and-overlap.md`, `timed-release.md`, `architectures.md`, the other landscape files, `MECHANIZED.md`, the Isabelle theories. Where this note says what pqois "has no answer for", it rests on the files in the first two lists; a choice made in a file I did not open would be news to me.

**pqtr.** In full: README, `docs/horizon/README.md`. In part: H3a (§0, §1, §2, §5 to §8), H3b (§0, §1, §2, §8 to §11), `crates/pqtr-sched/README.md` ("One-time votes"), `crates/pqtr-bft/README.md` (the module table), `docs/authentication-layer.md` (§0), the first page of each paper's PDF. Not read: the other horizon notes beyond what the README says of them, any crate's source, any proof.

**ember's writing.** The dark-coordination preprint: abstract, §1, §2 (about two of its pages). The notes on optimistic checkpoints, stateless RPC and bridges, per-slot partial evaluation, and the first third of the fast-lane note; the first sections of the split-execution and devnet-escrow notes. They say where the workshop is heading (a prover and a light client for Solana itself, and single-pool throughput), which is why section 5 keeps Solana as a payer and does not argue for leaving it.

Nothing was built, run on a chain, or measured in this lane.
