# pqois and the existing chains: reading them, acting on them, moving assets, being read by them

2026-12-21. Design lane. Nothing here is built, deployed or run on any chain. Companion files in this directory: `participant-trust.md` (PT), `committees.md` (CM), `architectures.md`, `limits.md`. The arithmetic is in `scripts/integration/integration_costs.py` with its output `integration_costs.out`; it is a model with named constants and one small simulation of a Bitcoin script, and it is not a measurement.

## The brief, in ember's words

> "i'm also not certain our pqois integrates with all the existing blockchain stuff..."

Standing context: participant-chosen trust, nothing totalizing, a mixed society of AIs and humans alongside legacy institutions; no $DREGG staking; foundational research.

## Tags

- `[READ src, extent]`: I read that text in this lane.
- `[READ via X]`: a lane note I read says so under its own READ tag. X is one of: PT, CM, LS-05, LS-08, LS-11 (landscape files), LS-idx (landscape index §0), L13, L15, L16 (consensus-release lanes), QL (the qsag literature watch, `<scratch>`).
- `[SNIPPET]`: a search-result excerpt fetched today, page not opened. Saved under `<scratch>` as `q1` to `q15`.
- `[RAN §n]`: section n of `integration_costs.out`.
- `[INFERRED]`: my reasoning, checked by nobody. `[RECALL]`: my memory, unchecked.

Words: an *authority*, an *attestation*, a *release*, a *cut*, a *lane* and the three policies (rule, witness, acceptance) are PT's. A *seed* is the 64-byte value a pqtr-sched member discloses for one tag. "Foreign chain" means any chain that is not a pqois authority.

---

## 0. The answer in one page

`[INFERRED throughout; each item is argued below]`

Short version: pqois can deal with every chain that can compute a hash, today, as a swap counterparty; with every programmable chain as an account holder and an issuer; and it can read each of them only as well as that chain's own signatures allow, which until their 2027 upgrades means classically, Bitcoin excepted.

1. **pqois has no chain, so it has no bridge to build. It has formats, and a foreign chain can check two of them with nothing but a hash function.** A *release* is a 64-byte seed whose Keccak-256 hash was committed in advance: checking it is one hash. An *attestation* is a one-time hash signature over a 32-byte digest: checking it is about 160 hashes and 0.85 to 1.4 kB. Every target in the brief can check the first today, Bitcoin included. Every programmable target can check the second today.

2. **The foreign chain is told a policy, as a list of hashes. It is never told about pqois.** An escrow or an account on Solana or Ethereum stores "t of these m commitments" and applies the threshold itself. Which authorities stand behind the commitments, and whether they are good enough, is the counterparty's private acceptance policy, checked off chain before it commits anything. This is PT's three-policy split carried across the border, and it is the shape LayerZero and Hyperlane already sell: "Every application ... chooses its own verifiers" `[SNIPPET q14, layerzero.network, 27 May 2026]`.

3. **No committee holds a key on another chain.** The three 2026 failures of committee-held threshold keys (a member leaking shares through failed signing rounds, a memory-safety bug in the messaging library, a per-epoch key generation that halted a chain on restart `[READ via LS-idx item 3]`) all need a joint secret, an interactive protocol or a ceremony. A list of independently made one-time signatures has none of the three. Threshold ML-DSA behind a native Solana signer exists on paper and is the last option here, not the first (§4.3).

4. **Most foreign facts do not need a light client, because the party a false fact would hurt is present and can look for itself.** In a swap, the taker checks the foreign escrow with her own node and then pays; the arbiter sees digests only. A light client or a set of watchers is needed only for *unattended* conditions (§2.1).

5. **Reading other chains with post-quantum assurance is the weak direction, and it is weak because of them.** Only Bitcoin's proof of work is a hash-based chain proof today. Solana's post-quantum finality overlay (February 2027, draft) will cover a block identifier, which commits to transactions and not to whether they succeeded or to account state `[SNIPPET q1, SIMD discussion #774]`. Ethereum removes its light-client committee at Izar with the replacement "to be defined" `[READ via LS-05 §1.2]`. Turning on ML-DSA in a Cosmos chain breaks IBC `[READ via LS-05 §1.3; SNIPPET q2]`.

6. **Assets: swap first, issuer-minted second, custodian vaults third, and no canonical bridge at all.** A swap leaves each asset on its own chain and has nothing to steal. An issuer-witnessed asset crosses a border when its issuer burns here and mints there under its own policy, which is how USDC already moves `[SNIPPET q9, Circle docs]`. A foreign asset enters as a named custodian's paper, one vault per custodian, with the cap and the rate limit enforced by the foreign program.

7. **Bytes decide the cost, and they favour small authorities.** On Solana a 3-of-4 attestation list is 3.6 kB and about 116,000 compute units, one transaction today; a 67-of-100 list is 81 kB and 22 transactions today, 7 in February. On Ethereum after Glamsterdam (26 January 2027) every proof pays at least 64 gas per byte, so the same two cost about 0.27 M and 5.2 M gas `[RAN §2, §3]`. A release costs 64 bytes per signer in every case. The participant-chosen end of ember's continuum is the cheap end to present.

8. **Wallets: one seed and one policy across chains, never one key.** Every chain fixes its own scheme and binds the address to it. A seed with each chain's own derivation gives one backup, and construction A recovers that seed through guardians with no on-chain trace, which also covers Bitcoin. Compromise (as opposed to loss) needs rotation, so value on a foreign chain should sit in an account whose authority can change (§6).

9. **First integration: an attested hash-preimage escrow on Solana, driven by a pqtr-sched lane.** It needs nothing from 2027, no light client in either direction, and no standing state or admin key on Solana. On the pqois side it needs the lane machine and `Release` that pqtr-sched already has, and one authenticated acceptance message. It is the payment leg of PT §8's conditional sale. Section 9 specifies it.

What integration cannot give, stated early: a call into another chain's contracts in the same atomic step; a post-quantum signature on a Bitcoin spend; any proof to another chain that a cell's history is valid or that something did *not* happen; and a single object called "the pqois light client", since each authority is its own.

---

## 1. Four verbs, three rules

"Integration" is four different jobs `[INFERRED]`:

| Verb | Direction | The question |
|---|---|---|
| **Read** | foreign → pqois | What may a lane accept as evidence that something happened on another chain? |
| **Present** | pqois → foreign | What can a foreign program check about a pqois authority's statement, and at what cost? |
| **Act** | pqois → foreign | How does a pqois policy control an account, a mint or an escrow there? |
| **Move** | both | How does value cross, and what bounds the loss when something breaks? |

Three rules recur in every answer.

**R1. Evidence by the exposed party.** Each foreign fact in a bilateral deal has one party who loses if it is false. Let that party's own signed acceptance be the evidence. Then no authority needs a view of the foreign chain, and KelpDAO's failure (honest attesters fed a poisoned view `[READ via LS-05 §3.5]`) has nothing to attack except the one party whose money it is.

**R2. Policy as hashes, threshold on the far side.** The foreign program holds commitments and a threshold. It verifies independently made items and counts them. Algorand describes its mixed-scheme multisig the same way: "a generic policy layer over independently verifiable signatures, rather than relying on scheme-specific threshold cryptography" `[READ via LS-08 §2]`.

**R3. One bit per lane is the universal actuator.** A lane has a finite outcome set fixed at founding (L13 §2.6). Each outcome's key is a seed per member. A foreign escrow with one branch per outcome, each gated by t of m seeds, turns a lane into an action on any chain that can hash. Anything richer than an enumerated outcome needs a signature over a digest, and then the target must be programmable.

---

## 2. Reading: another chain's events as evidence for a lane

pqtr-sched already names the evidence kinds: `OwnChain`, `Clock`, `LightClient`, `Packets`, `Notarized` `[READ pqtr-sched src/tag.rs, in full]`, and its `Resolver` admits one outcome per lane "only from evidence of the lane's declared kind"; verifying a foreign chain is "the integrator's `Evidence` implementation" `[READ src/lanes.rs, in full]`. L13 §2.6 gives each kind's hazard; the one that governs this section is "Release cannot be undone" `[READ L13 §2.6, in full]`.

### 2.1 Which facts need a verifier at all

| The fact | Who is hurt if it is false | Evidence that suffices | A light client needed? |
|---|---|---|---|
| "The escrow on chain B exists, is final, and names these commitments" (a swap) | the party about to pay on the pqois side | that party's own one-time-signed acceptance, after looking with its own node | no |
| "The deposit to custodian X arrived" (an IOU is minted) | X, who is the issuer of the IOU | X's own attestation; it is issuer-witnessed paper (PT §5.2 item 1) | no |
| "The claim on chain B was executed" | nobody; it stays claimable with no deadline | none | no |
| "Chain B's price, or chain B's event, triggers this lane" with the harmed party absent: a liquidation, a dead-man switch, an inheritance, a venue rule over k deposits | someone not there to look | watchers the parties chose (`Packets`), or a light client inside the authority (`LightClient`) | yes, or watchers |
| "This TLS session said so" | bilateral only, by ember's ruling `[READ via PT §6.2]` | `Notarized`, between the two parties | no |

So the swap, the sale and the custodian's vault, which are sections 5 and 9, need no inbound verification by any shared authority `[INFERRED]`. L15 found the same thing from the other side: in its protocol the taker "checks that the escrow is final on B and that its claim commitments match the validators' published ones. Then she sends `pay(k)`", and "chain B verifies nothing about chain A" `[READ L15 §4.2, §8]`.

### 2.2 When a verifier is needed: three ways, in a participant's terms

1. **Chosen watchers** (`Packets`, made real). Each watcher is an authority that runs its own full node of the foreign chain and attests "(lane, outcome)" with a one-time signature. The lane's clause is a threshold over watcher descriptors. This is post-quantum in transport and classical at the source: a watcher's node believes Ed25519 or BLS votes. Two hazards. The first admission is final, so two outcomes signed by a threshold let whoever submits first choose (L13). And watchers that share an RPC provider are one failure domain; PT §6.1's "count domains, not keys" applies to data sources too.
2. **A light client inside the authority.** The authority verifies the foreign chain's finality object natively. Cost is never the problem: "pqois can implement any verifier natively" `[READ via LS-05 §6.2]`. The foreign chain's cryptography is the problem, and the table below is the whole story.
3. **Optimistic, with escalation.** A claim stands unless objected to in a window, then goes to a body that checks it in full. This is CM's *escalate* combinator `[READ CM §1.2]`. Its value here is that the checking body need not follow the foreign chain all the time; one honest objector among the watchers must. The dispute is hash-only exactly when the foreign chain's own proof is: Bitcoin today (a header chain and a Merkle path), an Ethereum receipt under a header someone already accepts (a Merkle-Patricia path under Keccak), and nothing else until 2027.

### 2.3 What each chain gives a reader

| Chain | Finality object today | Post-quantum today | What it can prove about an event | What is planned | Catching up after a long absence |
|---|---|---|---|---|---|
| Bitcoin | 80-byte proof-of-work headers, Merkle path `[READ via LS-05 §1.1]` | yes, up to Grover | a transaction at depth d, its outputs and amounts | nothing needed | most work; no trusting period; the reader picks d because a release cannot be recalled |
| Ethereum | sync committee, 512 BLS keys resampled every 27 hours, unslashable `[READ via LS-05 §1.2]` | no | receipts and storage under a header (Keccak paths) | Izar (April or August 2027) replaces BLS with hash signatures and drops the committee; the light-client object is "to be defined" `[READ via LS-05 §1.2, LS-08 §3]` | weak subjectivity from stake |
| Ethereum L2s | the L1's view of the L2's output root, behind a fault window or a pairing proof | no; BN254 "should now be treated as insecure, including against classical, non-quantum attackers" `[READ via LS-05 §2]` | L2 storage, once the root is settled | follows L1 and each prover's own plan | through L1 |
| Solana | Alpenglow certificate: BLS aggregate and bitmap, about 200 B; validator set about 37 kB per epoch `[READ via LS-05 §1.6, that lane's SEARCH]` | no | that a transaction is in a finalized block. Not that it succeeded ("about 36%" of sampled transactions failed), and not account data: "the accounts lattice hash ... doesn't support inclusion proofs" `[SNIPPET q1, SIMD discussions #774 and #758]` | SIMD-0772 (draft, target February 2027): one 2,420-byte ML-DSA-44 vote per validator per finalized block, off chain; a proof needs 60% of stake in two consecutive epochs; safety only; "stops indefinitely" if an epoch lacks one `[READ via LS-08 §4, which read the draft in full]`. Receipts in the bank hash are a discussion, not a proposal with a date | the chain of per-epoch validator sets; the signer set is not yet committed where a certificate covers it (#758) |
| Cosmos chains | CometBFT commit: one Ed25519 signature per validator; ICS-23 state proofs | no | any key in the state tree | ML-DSA-65 consensus keys exist (SDK 0.55, CometBFT 0.40) and "Hermes cannot relay ML-DSA headers ... a client update for a 180-validator set is about 1.3 MB"; a tracking issue "Post-quantum readiness across IBC" and a CometBFT proposal for ML-DSA consensus with legacy Ed25519 precommit certificates are open `[SNIPPET q2, lfdt-ibc/ibc #1710, #1711; cometbft #6220, #6222]` | trusting period under the unbonding time |
| Sui | checkpoint summaries signed by the epoch committee, BLS aggregate `[READ via LS-05 §1.6, SEARCH there]` | no | transaction effects and events in a checkpoint | validator and checkpoint signatures "moving to ML-DSA-44" `[READ via LS-08 §6]`, no date | one committee hand-off per epoch |
| Aptos | epoch-ending ledger infos, BLS `[READ via LS-05 §1.6, SEARCH there]` | no | state under the ledger root | consensus not covered by its post-quantum proposal `[READ via LS-08 §6]` | waypoints |
| Cardano | Praos headers with KES and VRF keys; Mithril certificates. "Mithril uses BLS-based aggregate signatures" and the consensus VRF is elliptic-curve `[SNIPPET q5, cardano.org glossary]` | no | transaction inclusion; stake-signed snapshots | research; CPS-0030 "Quantum-secure settlement layer" is a problem statement `[SNIPPET q5]` | chain density or checkpoints `[RECALL]` |

Three consequences `[INFERRED]`.

- **A lane that reads a foreign chain is as post-quantum as that chain's votes**, and L13's time bound is the mitigation: classical evidence is acceptable "exactly as long as it cannot be forged during the lane's open window". Short lanes, then. A long-dated lane on foreign evidence should name Bitcoin or wait.
- **Solana's overlay arrives first and is the wrong shape for events.** A 60%-of-stake list of ML-DSA-44 votes is at most about 1.6 MB at 664 validators (fewer signers if stake is concentrated; I did not look up the distribution). Dovetail would compress any such list to about 106 to 108 kB with 24 to 25 ms of native verification at 256 to 1,024 signatures `[READ Dovetail abstract, §1 performance paragraph, Table 6; 2,500+ lines, about 120 read]`. That fits a notary's server or a phone. But the object proved is a block identifier; a reader who needs "this payment succeeded" must still fetch the block and re-execute it, or trust a node, until receipts are committed.
- **Catch-up "without stake" is asked of the wrong party here.** The foreign chains have stake and their trusting periods are theirs. A pqois authority that follows one must simply stay inside it, and a participant who was away asks authorities it trusts for a recent foreign checkpoint. That is weak subjectivity with named attesters whose double statement is self-incriminating: a policy over authorities, like everything else in PT. The unsolved no-stake catch-up of LS-05 V3 concerns a reader of *pqois* authorities, and §3.4 notes one thing foreign chains do for it.

---

## 3. Presenting: what a foreign program can verify

### 3.1 The formats

| | Format | What it says | What the verifier does | Size per signer | Needs on the target |
|---|---|---|---|---|---|
| **P** | Released seeds | "lane ℓ resolved to outcome o" | one hash per seed, compare with a stored commitment, count to t | 64 B | a hash opcode |
| **S** | List of one-time signatures | "authority D attests digest x under tag τ" | per signer: walk the Winternitz chains, hash to the key, Merkle path to D's epoch root; count to t | 849 B signature and 41 B key in the one published Solana verifier, unaudited `[SNIPPET q11, Blueshift Vector README; READ via QL §1 for "Unaudited"]`; 1,433 B in PT's model, key and path included | a program |
| **Q** | Deterministic QUASI shares | the same statement, for a quorum of n ≥ 70 with fewer than a third corrupt | per signer: 255 hash iterations on two chains for one byte of a Reed–Solomon encoding of x | 32 B at 128-bit chain values | a program; keys registered in advance |
| **C** | Path under a cut | "item i is in authority D's cut c" | 20 hashes, after c was accepted once by S | 640 B at 10⁶ items | a program with state |
| **N** | Native signer | a standard signature the chain's runtime checks | nothing in the program | 3,734 B for ML-DSA-44 on Solana; 5,262 B for ML-DSA-65 on Sui | the chain's own scheme |
| **A** | Aggregate proof | "a quorum's signatures all verify" | a SNARK verifier | 106 to 116 kB (Dovetail, ML-DSA); 185 to 252 KiB (hash-based) | a verifier nobody has on chain |
| **V** | Recursive validity proof | "this cell's history is valid" (PT V5) | a STARK verifier | 158 kB | the same |

Sources for the rows. P: a pqtr-sched `Release` is checked with "Keccak only" against a leaf that binds member, tag, seed hash and key hash `[READ src/schedule.rs lines 10–80 and 195–300]`; the hash is Ethereum's Keccak-256 `[READ pqtr-core src/lib.rs lines 1–30]`, which is an EVM opcode and a Solana syscall. Q: each party "can authenticate as few as one byte while a group attests to the whole input statement"; "one byte with 94 parties or more", two bytes at 70; the one-time signature per byte is two hash chains of length 255 `[READ arXiv 2612.06526 abstract, §1, and the QOTS definition in §3; about 200 of 1,073 lines]`. It is defined for "pre-validated statements" where an honest party signs one statement per key, which is PT's "one digest per tag". A: Dovetail figures as above; hash-based aggregate sizes `[READ via QL §3; LS-05 §6.3]`. V: `[READ via PT §4.4]`.

Two properties separate P from the rest `[INFERRED]`. It can only say one of a list of outcomes fixed in advance, and it is the only format that also *is* the decryption key of anything sealed to that outcome. So one release can pay someone on Solana and open a file for someone else, by the same 64 bytes, with no ordering between the two effects to get wrong.

### 3.2 Costs by target

`[RAN §1–§5]` unless tagged. Solana figures assume the Vector Winternitz verifier's measured 38,700 compute units per signature `[SNIPPET q11]`, about 200 units per hash call (the keccak syscall is about 113 `[READ via QL §1]`), a 1.4 M unit limit per transaction `[READ via LS-05 §6.3, RECALL there]`, and 300 B of transaction framing. Ethereum figures use the calldata rule `21000 + max(16·bytes + execution, floor·bytes)` with floor 40 today `[SNIPPET q3, EIP-7623 text]` and 64 after Glamsterdam, where EIP-7976 is "Scheduled" and mainnet is targeted for 26 January 2027 `[SNIPPET q10, EIP-7773 and forkcast.org]`; and a guessed 150 gas per hash in a loop.

**Solana: transactions needed** (Ed25519 fee payer; limits 4,096 B now, 8,192 B in January, 12,288 B in February `[READ via LS-08 §4, QL §1]`)

| Policy | P: bytes, compute, transactions now / Jan / Feb | S: bytes, compute, transactions now / Jan / Feb |
|---|---|---|
| one notary | 65 B, under 1k CU, 1 / 1 / 1 | 1.2 kB, 39k CU, 1 / 1 / 1 |
| 3 of 4 | 193 B, 1k, 1 / 1 / 1 | 3.6 kB, 116k, 1 / 1 / 1 |
| 5 of 7 | 321 B, 1k, 1 / 1 / 1 | 6.1 kB, 194k, 2 / 1 / 1 |
| 17 of 24 | 1.1 kB, 3k, 1 / 1 / 1 | 20.6 kB, 658k, 6 / 3 / 2 |
| 67 of 100 | 4.3 kB, 13k, 2 / 1 / 1 | 81 kB, 2.6 M, 22 / 11 / 7 |
| 137 of 171 (CM's assembly at quorum 0.8) | 8.8 kB, 27k, 3 / 2 / 1 | 166 kB, 5.3 M, 44 / 22 / 14 |

Q at 67 of 100 is 2.2 kB and about 3.4 M compute units, three transactions at any limit: it trades the bytes of S for hashing. With an ML-DSA-44 fee payer (February 2027) 3,734 B of every transaction go to the payer, so the 8,192-byte column behaves like today's and the 12,288-byte column like January's. The P lock account is 2·m·32 B of commitments plus terms: 456 B at m = 4 and 6.6 kB at m = 100, with a refundable rent deposit of about 0.004 and 0.047 SOL (rent rate `[RECALL]`). Base fees are per signature and "do not account for the bandwidth costs of larger signatures" `[READ via LS-08 §4]`, so even 22 transactions cost little today; byte pricing is a draft (SIMD-0781) `[READ via QL §1]`.

**Ethereum L1: gas, today / after Glamsterdam**

| Policy | P claim | S list | Q |
|---|---|---|---|
| one notary | 71k / 71k | 113k / 113k | n/a |
| 3 of 4 | 75k / 75k | 200k / 266k | n/a |
| 5 of 7 | 79k / 79k | 288k / 421k | n/a |
| 17 of 24 | 104k / 153k | 0.85 M / 1.35 M | n/a |
| 67 of 100 | 329k / 514k | 3.3 M / 5.2 M | 2.7 M / 2.7 M |
| 137 of 171 | 0.60 M / 0.95 M | 6.7 M / 10.6 M | 5.5 M / 5.5 M |

A lock that writes one new storage slot costs about 108k gas today and about 189k after Glamsterdam, because EIP-8037 prices a new slot at 64 state bytes of 1,530 gas each plus about 5,000 `[SNIPPET q13, EIP-8007 and the execution-spec test constants]`. Four comparisons that follow from "64 gas per byte" `[RAN §3]`:

- one one-time signature checked in contract code: about 77k gas of data and hashing;
- one leanSPHINCS check through the planned native Frame verifier: 23,500 gas plus 48 gas for each of 6,772 proof bytes, about 349k `[SNIPPET q7, EIP-8141 table and the pq.ethereum.org brief of 19 December]`;
- one ML-DSA-44 signature with its key: 239k gas of calldata before any verification, and "an ML-DSA precompile is declined for this fork" `[READ via LS-08 §3]`;
- a 106 kB Dovetail proof or a 158 kB recursive proof: 6.8 M and 10.1 M gas of calldata before any verification, under a 16.78 M per-transaction cap `[SNIPPET q3, EIP-7825]`.

So on Ethereum the smallest signature wins by a wide margin, a native verifier does not rescue a large one, and no aggregate or validity proof belongs on L1 until something like the leanPCS draft is scheduled `[INFERRED; READ via LS-05 §2 for leanPCS]`. Blobs do not help: the EVM reads them only through a pairing-based precompile `[READ via LS-05 §6.3]`. On L2s the same contracts run and the bytes are paid at the L1 data price, which is why large lists belong there `[INFERRED; no L2 fee was computed]`.

**An optimistic route for S on Ethereum.** Because S is a list of independently checkable items, the dispute needs no bisection: post a 32-byte root over the items and a bond; a challenger names an index; the poster opens that one signature on chain. Unchallenged: about 136k gas. Each opened signature: about 119k. Worst case at 67 signers: about 8.0 M, paid by whoever was wrong `[RAN §3]`. A challenger without the data challenges blind and must be charged for each opening, so a forged list with one bad item costs the challenger up to 67 openings in advance. It needs one watcher, a window long enough for the slowest one (LS-05 records a 200-second window that "disputed nothing"), and a host chain that does not censor the challenge. `[INFERRED; not specified to the level of messages]`

**Bitcoin: P only.** Script can hash with SHA-256 and check a classical signature; it cannot see its own outputs, and "no covenant opcode is part of Bitcoin's rules" as of 15 December 2026 `[SNIPPET q4, learnbitcoin.com guide; Optech newsletters #434–436 for the drafts]`. A branch is `SHA256 <g₁> EQUAL`, then `SWAP SHA256 <gᵢ> EQUAL ADD` for each further member, then `<t> GREATERTHANOREQUAL VERIFY <key> CHECKSIG`. I checked the logic and the opcode count on a model of that subset `[RAN §4]`; I did not run it in a Bitcoin node.

| Output type | Largest m | Size, 3 of 4 | Quantum exposure at rest |
|---|---|---|---|
| P2WSH, two outcome branches and a timelock exit in one script | 23 (the 201-opcode limit counts unexecuted branches `[RECALL]`) | script 416 B, spend about 267 vB | none: the output is a hash of the script |
| P2WSH, one outcome per output | 50 | — | none |
| Taproot, one leaf per outcome | hundreds; 67 of 100 is about 2,160 vB | — | the output key is on chain, so a quantum attacker can spend by the key path. BIP-360 removes that path and is not activated `[READ via LS-08 §5]` |

Three limits `[INFERRED]`. The hash must be SHA-256, and pqtr-sched's leaf commits a Keccak hash of the seed, so a Bitcoin-facing authority must also commit `SHA-256(seed)` (§10). The beneficiary's signature is Schnorr or ECDSA, because without it the first miner to see the seeds could take the output; that signature is exposed only from broadcast to confirmation. And a one-time signature over a message can be checked in script (BitVM does it for bit commitments `[RECALL]`) but cannot steer where the coins go, so on Bitcoin S adds nothing to P.

**Sui, Aptos, Cardano, Cosmos.** Sui allows 128 kB per transaction `[SNIPPET q6, docs.sui.io]`, so an 81 kB list fits in one transaction as six arguments (16 kB per argument `[RECALL]`); Cardano allows about 16 kB `[RECALL]`, so P always fits and S fits up to about ten signers `[RAN §5]`. I did not price execution on either; Cardano's per-transaction execution budget is the thing to measure before trusting "ten". Keccak-256 is a native function on Sui and Aptos `[RECALL]` and a Plutus builtin proposed as CIP-101 `[SNIPPET q5]`; whether it is live in the current Plutus version I did not confirm. A CosmWasm contract can do all of it wherever contract upload is open `[RECALL]`.

### 3.3 Where each format belongs

`[INFERRED]`

- **P** for anything that is an outcome: swaps, conditional payments, sales, auctions that clear to one of a list, bonds paid on a verdict lane. Everywhere, today.
- **S** for anything that is a message: "mint 100 to X", "rotate to key K", "the taker's address is Y". Small authorities, one transaction. Large quorums: on Sui or an L2, or staged on Solana, or optimistic on Ethereum L1.
- **Q** only for a quorum authority of 70 or more that must say arbitrary things on a byte-priced chain. It is the one construction I found that makes a large authority's message nearly as small as its outcome. It names its signers, with the weaker accountability its authors discuss in a section I did not read.
- **C** when one authority says many things to one chain: pay for S once per cut, then 640 B per fact.
- **N** where the chain's own multisig is enough (§4.2).
- **A** and **V** off chain only: phones, notaries' servers, other pqois authorities. Dovetail's use to pqois is inbound (§2.3). It is "knowledge sound in the classical random-oracle model under Module-SIS", and its authors note that the hypotheses of the November quasi-polynomial lattice result apply to their commitment matrices with "no concrete running time" following `[READ Dovetail abstract; READ via QL §3 for the remark]`.

### 3.4 Standing state on a foreign chain, and what it does for pqois

An account that accepts S from descriptor D must hold D's current key root, and D's succession (PT §1.1) must be fed to it: one small transaction per change per account. LS-05 §6.3 calls this the place where the admin key becomes "the real trust root of most deployed light-client bridges". Here there is no admin key to add: if nobody feeds the succession the account stalls, and the way out is the exit clause the holder wrote (a fallback authority after a delay on the foreign chain's clock), visible in the account's own policy. Stalling is a liveness failure the holder chose the remedy for. `[INFERRED]`

A side effect worth having: a foreign program that accepted D's succession step has timestamped it on a chain D does not control. That is PT §4.3's rewrite defence ("anchored earlier in an authority the reader accepts for time") obtained for free wherever D acts abroad. The cheapest deliberate form is to put each cut's root into a Bitcoin timestamp aggregate; verification is a SHA-256 path and proof-of-work headers `[INFERRED; the existing aggregation service is RECALL and I did not check that it still runs]`.

---

## 4. Acting: accounts and mints under a pqois policy

### 4.1 The 2026 failures, turned into rules

| What failed | Why | Rule here |
|---|---|---|
| THORChain, $10.7 M: a node admitted two days earlier extracted vault key material through the GG20 threshold-signing protocol `[READ via LS-05 §4.1]`; "864 failed signing rounds" `[READ via LS-idx item 3]` | a joint key; interactive signing whose aborts leak; open, rotating membership | No joint key. Each member signs alone with its own one-time key. There are no rounds, so a failed round leaks nothing. A member's worst act is a second attestation for one tag, which is evidence against it |
| Chainflip, $12.6 M: an account that had only registered reached the validators, used a use-after-free in the messaging library, and copied key shares `[READ via LS-05 §4.1, SEARCH there]` | every network-facing process held a share of a key that moved everything | A signer's process holds only its own key. A theft needs t separate compromises in distinct failure domains. The foreign program's cap and delay bound the loss whatever happens (§5.4) |
| Sui: a per-epoch key generation failing during restarts halted the chain `[READ via LS-idx item 3]` | an interactive ceremony on the critical path of every membership change | A membership change is a roster update on the foreign program, attested under the old policy. No ceremony exists. The restart hazard that remains is one-time key state: derive the leaf from the tag, and write the record before revealing |
| Liquid, about 4,000 BTC: honest signers paid out coins a consensus bug had created `[READ via LS-05 §4.1]` | finality is not validity | Per-origin accounting and caps; issuer-witnessed assets (§5) |
| KelpDAO, $292 M: one required verifier with a poisoned view `[READ via LS-05 §3.5]` | honest attester, false input | R1; watchers with their own nodes; domains counted |

### 4.2 The forms, in order of preference

`[INFERRED]`

1. **Hold nothing.** Swaps and P-gated escrows. The foreign program owns the funds and the rule; pqois supplies one bit. No account, no key, no standing state.
2. **A program account whose verifier checks S against a stored policy.** On Solana this has a ready frame. In Vector "a scheme is a verifier program", the verifier "takes the message as 32 bytes: it knows nothing about transactions or nonces", and "adding a scheme is deploying a verifier: the Vector program does not change" `[SNIPPET q11]`. A verifier that answers "did t of these m descriptors attest this digest" makes any Vector account (a wallet, a token mint's authority, a program's upgrade authority) an object under a pqois witness policy. Its one-time format is already Keccak-256 Winternitz, so a single-notary authority that signs in that format needs no program beyond Vector's own Winternitz verifier, whose program IDs "are placeholders until they are deployed". On Ethereum the same object is a Frame account, whose validation may be "any contract ... its own execution" `[SNIPPET q7]`, from Hegotá (first quarter of 2027, no mainnet date `[READ via LS-08 §3]`); until then an ERC-4337 account works with a classical bundler paying, which costs liveness only. On Sui and Aptos it is a Move module holding the asset.
3. **The chain's own multisig over independent post-quantum keys.** Sui accepts ML-DSA-65 keys as multisig members next to any other scheme, weights and a threshold, "The maximum number of parties is 10"; mainnet accepts them from protocol version 145; a 10-of-10 is about 52.6 kB `[SNIPPET q6, docs.sui.io]`. That is a committee-controlled account, post-quantum in its own authorization, with no threshold cryptography and no program, today, for authorities of up to ten. On Solana from February a multisig program can require native ML-DSA-44 signers: two fit one 8,192-byte transaction and three fit 12,288 `[RAN §2]`, and the approve-one-at-a-time flow that multisig programs already use puts one signer in each transaction, so k is not bounded by size. Squads has "a working Falcon-512 signing implementation on Solana mainnet" with ML-DSA "in devnet" `[SNIPPET q15, solana.com post of 14 December]`.
4. **Enclave-held keys** change nothing above except the member's own key hygiene. A hardware attestation chain is classical signatures, so an enclave is a declared failure domain (PT's descriptor field) and not post-quantum evidence of anything `[INFERRED; I did not check any vendor's attestation scheme]`.
5. **Threshold ML-DSA behind one native signer** (§4.3).
6. **Classical threshold custody** on Bitcoin or Ethereum: not at all. It is the design that was emptied twice in 2026, with a quantum-forgeable key as well.

### 4.3 Threshold ML-DSA behind a SIMD-0759 signer

What it would give: one 1,312-byte key and standard 2,420-byte signatures, so the committee is an ordinary Solana address that can pay fees and sign anything, at 3,734 B per transaction however many members stand behind it.

What exists `[READ abstracts and first pages of ePrint 2026/3023, 2026/3044, 2026/3084]`:

| Protocol | Corruption model | Online rounds | Stated performance |
|---|---|---|---|
| Beskar | malicious, honest majority | 3 | "a 5 party threshold signing attempt running in under 700ms in a high latency setting" |
| Quorus 2.0 | malicious, t < n/2, any n | 4, with fewer than 20 preprocessing rounds | online phase "under a second" with tens of parties across continents |
| Triptych | malicious, all but one | 4 | 0.49 MB per party online at 64 parties, ML-DSA-44 |

All three output signatures that verify under unmodified FIPS 204. The obstacle they share is rejection sampling: a signature takes several attempts, and what a rejected attempt reveals is the question. Quorus 2.0 claims that "rejected ML-DSA transcripts can be simulated statistically, with no added noise and no additional assumption", which is the property THORChain's protocol lacked. NIST's threshold call closed for submissions in October 2026 with analysis in 2027 `[READ via QL §4]`.

Why it is last `[INFERRED]`:

- It restores all three things §4.1 removed: a joint secret, an interactive protocol among network-facing processes, and a key generation or resharing at every membership change.
- Its output names no signer. An attestation list convicts whoever signed twice; a threshold signature convicts nobody. That is the objection the prior-art certificate note made to threshold signatures `[READ via LS-08 §1, on Lux]`.
- None of the three is audited or deployed that I know of, and SIMD-0759 signs with the address as a context string and without the pre-hashed variant `[READ via LS-08 §4]`; I did not check that each protocol handles a context string.
- On Solana nothing needs it. The fee payer can be any relayer's own key, since "an ML-DSA-44 key can authorize a transaction and pay its fee" `[SNIPPET q15, solana.com upgrade page]` and a relayer risks only fees. The vault is a program account under form 2.

Where it could earn a place: an institution that wants one ordinary address and has a fixed, small, slowly changing membership; the "imported key" slot of Anza's registry, which is for a wallet that "holds its imported key under a custody scheme that enforces the threshold itself" `[READ via QL §1]`; and hiding who signed, which is a privacy property a list cannot give. Each is a choice by one authority about its inside (PT §7.2: "from outside, a hundred validators with a joint key are one authority").

### 4.4 Bitcoin's limits, stated once

`[INFERRED from §3.2 and LS-08 §5]` Bitcoin can host a two-outcome lane among up to 23 members as one output, hash-only at rest (more outcomes, fewer members). It cannot be given a new instruction after funding, cannot verify any post-quantum signature (BIP-360 adds none; BIP-363's SHRINCS is a draft with its proof in progress), cannot enforce a rate limit or a cap, and every spend ends in a classical signature. A post-quantum BitVM is priced in two 2026 papers at 2.81 GB of garbled tables and 41 transactions of dispute data `[READ via LS-05 §4.2, abstracts there]`. So Bitcoin is a swap counterparty and a clock, and for now nothing else.

---

## 5. Moving assets in and out

### 5.1 Swap, mint, vault

| | Swap | Issuer mints on both sides | Custodian vault | Canonical bridge |
|---|---|---|---|---|
| What moves | ownership of two assets, each staying home | the issuer's own liability: burn here, mint there | a claim on a named custodian's holdings | a claim on "the bridge" |
| Who can steal | nobody; nothing is pooled | the issuer, of its own paper | the custodian's policy, up to its vault and its cap | whoever breaks the one verifier or key set, up to everything |
| Exposure to the source chain creating invalid value (LS-05's class S, the 2026 novelty) | one trade | the issuer's; it checks its own burn | the custodian's vault | everyone's |
| Needs | a counterparty with inventory on both sides | an issuer present on both | users who chose that custodian | a shared verifier |
| pqois fit | §9 | PT §5.2 item 1, with form 2 of §4.2 as the mint authority | PT §5.2 item 2: the custodian is a witness domain, the asset's home counts what it holds | none: there is no "the" |

The catalogue LS-05 leans on has no swap in it: hashed-timelock swaps have "nothing custodial to steal, so no entry in the loss catalogue" `[READ via LS-05 §4.3]`. The cost of a swap is that it does not *move* an asset: someone must hold inventory on both sides, and that someone carries LS-05 §7.1's limit. Solver-filled intents are the same idea sold as a service `[READ via LS-05 §4.4]`.

### 5.2 Outbound: a pqois asset on a foreign chain

An issuer-witnessed asset (a personal or community IOU, a co-op's credit) goes to Solana as a token whose mint authority is the issuer's policy account. The issuer locks or burns at home and attests "mint q to X" by S. No one else is trusted, because no one else was trusted for that asset in the first place. USDC is the deployed precedent: "Circle's offchain attestation service ... signs the message" and the destination mints `[SNIPPET q9, developers.circle.com]`; its signature is classical and "no concrete algorithm or specification for a post-quantum CCTP attestation mechanism has been published" `[SNIPPET q9, a third-party tracker]`. An asset with a home (PT §5.2 item 2) goes out the same way with the home as the attester: the foreign chain is one more domain with one more number.

What a foreign chain can never check is a pqois asset's validity. Witnesses attest uniqueness and never see state (PT §4.2), and V does not fit on any chain (§3.2). So an outbound asset is exactly as good as its issuer's or its home's statement of how much is locked. That is the same trust the asset had at home, and it should be said in those words.

### 5.3 Inbound: a foreign asset inside pqois

Three ways, in order `[INFERRED]`.

1. **It does not come in.** A participant who wants USDC holds USDC on Solana in an account under their own policy (form 2 or 3) and swaps against it. pqois cells refer to it; nothing is wrapped.
2. **A named custodian's paper.** "BTC held by X" is X's IOU, an issuer-witnessed asset whose backing anyone can read on the foreign chain. Several custodians mean several assets, and a holder who dislikes one redeems and moves. This is LS-05 §7.6's counter-position, "treat every foreign asset as a claim on a named origin with its own escrow and cap", and it is the anti-totalizing form: no vault is the vault.
3. **A home that nets several custodians**, when an asset is meant to circulate among strangers. Each custodian can export what was deposited with it and no more.

### 5.4 Caps and rate limits

"loss ≤ min{V, C0 + rΔ}", with C0 the standing allowance, r the refill rate and Δ the time to detect and stop; "If the attacker can lift the limit, the bound is V"; in the catalogue's model a limit and a stop at every exit cut $3.52 B to $123 M `[READ via LS-05 §7.5, §5.3]`. In this design `[INFERRED]`:

- The limit lives in the foreign program that holds the funds, so it survives the compromise of every pqois-side key. Raising it is itself an S-attested instruction that takes effect after a delay on the foreign chain's clock.
- The stop is a separate, weaker policy: any one of the watchers may pause, nobody may move funds by pausing, and unpausing needs the full policy and a delay. A pause is an attestation someone answers for.
- V is small by construction, since each vault serves the people who chose that custodian.
- At home, the asset's conservation number per domain (PT §5.2 item 2) is the second fence: a custodian domain cannot export more than it took in.
- Bitcoin can hold none of this (§4.4). A Bitcoin vault's only limit is its size.

---

## 6. Users and wallets

### 6.1 One key across chains does not exist

Solana's address is a hash over the scheme byte and the key, and the signature uses the address as its context, "so that each address has exactly one means of authorization"; Sui uses ML-DSA-65; Ethereum's own track is hash-based and account-chosen; Aptos enabled SLH-DSA-SHA2-128s accounts today (governance proposal 208, executed 21 December 2026 at 15:22 UTC `[SNIPPET q12, governance.aptosfoundation.org]`); Bitcoin has none `[READ via LS-08 §3–§6]`. LS-08's lesson is that a wallet needs a *derivation*, and each chain that specified one is glad it did.

### 6.2 What a participant can have

`[INFERRED]`

- **One seed.** Every chain key derives from it by that chain's own rule (Solana: `sha256("solana-ml-dsa-44-key-derive-v1" || seed)` into ML-DSA key generation `[READ via LS-08 §4]`), and so do the pqois one-time key trees. One backup covers everything.
- **One identity.** A participant's pqois descriptor hash is self-certifying. An address book (chain, address, scheme) is a record the participant attests; counterparties check it off chain. Nothing registers it anywhere.
- **One policy.** Value on a foreign chain sits in an account whose authority is the participant's pqois policy (form 2) or a chain multisig naming the same people (form 3). Rotation and recovery then happen in one place and each foreign account follows by one succession transaction.
- **A backup under a second assumption.** PT's authorization commitment should be registry-shaped: a root over keys from at least two families. Anza's demo registry does this for existing Ed25519 wallets, with a 32-leaf SHA-256 tree in a 114-byte account, keys derived from the wallet's seed, and a mandatory ML-DSA-44 first leaf `[READ via LS-08 §4, QL §1]`. A pqois wallet that implements the registry's derivation covers a user's legacy Solana wallet with the same mnemonic. The registry is a demo, unaudited, with no fixed program ID, and its recovery is a coordinated restart.

### 6.3 Recovery through construction A

PT §4.8: seal a recovery secret to "3 of 5 guardians release on their 'holder lost the key' lane", 5.7 kB at five guardians. Applied to the seed `[INFERRED]`:

- It recovers every chain at once, Bitcoin included, with no transaction on any of them and no guardian named on any chain. No on-chain social-recovery scheme can say that.
- Guardians at the threshold can open it silently: "early decryption by a coalition at or above the threshold leaves no evidence" `[READ via PT §4.7]`. Use recipient release, where "the policy layer is still publicly checkable, the body opens only for the recipient" `[READ pqtr-sched README]`, with the recipient key derived from something the holder remembers. Then guardians alone learn nothing, and the passphrase alone opens nothing.
- It restores the *same* keys. Against theft of the seed it does nothing. Theft needs rotation, which Sui has ("address aliases"), Ethereum will have (Frames, with EIP-7851 to retire the old key), Vector accounts have ("the key can change without moving the account" `[SNIPPET q11]`), and a native Solana typed-signer address does not, since the address is the key.
- So: keep only fee money at a native Solana address, hold value in a rotatable account, give that account a guardian clause ("3 of 5 guardians attest 'rotate to K', effective after seven days unless the holder objects") checked by S on the foreign chain, and keep construction A for the seed. The first leaves evidence and can be vetoed; the second leaves none and works everywhere.

### 6.4 Agents

PT §6.1's budget and lease carry over directly: an agent's foreign account is a program account whose verifier requires the agent's signature *and* a current lease attestation from its principal. Revocation is not renewing. The cap is the account's balance and the program's rate limit. `[INFERRED]`

---

## 7. Per-chain tables

Each row says what works **now**, what **waits**, and what does **not** work. Sources are those of sections 2 to 6 unless tagged.

### Bitcoin

| | Now | Waits | Not |
|---|---|---|---|
| Read | Proof-of-work headers and Merkle paths: the only hash-based chain proof in the brief. No trusting period. Choose a depth | — | State, since there is none |
| Present | P only, SHA-256, up to 23 members in a P2WSH with both outcomes and an exit; 3 of 4 spends in about 267 vB | BIP-360 would make Taproot leaves safe at rest and lift m to hundreds; no date | S, Q, C, anything with state |
| Act | A two-outcome escrow per lane | A post-quantum signature opcode; nine Core contributors promised drafts by the end of January 2027 `[READ via LS-08 §5, SEARCH there]` | An account, a rate limit, a post-quantum spend |
| Move | Swaps. A custodian's vault, with classical keys and no cap | — | A light-client bridge; post-quantum BitVM is gigabytes |
| Wallet | Seed recovery through construction A | SHRINCS, if it activates | Rotation |
| Also | A timestamp for cuts (§3.4) | | |

A caution for readers of "the Bitcoin chain": a minority soft fork (BIP-110) split off in August 2026, produced two blocks and stalled; its BIP was closed, and a site still describes it as active `[SNIPPET q8, wearebitcoin.org; bip110.org; smartylabs.io]`. Most work is unambiguous here.

### Ethereum and its L2s

| | Now | Waits | Not |
|---|---|---|---|
| Read | Receipts under a header by Keccak paths; the header's finality is BLS | Izar (April or August 2027): hash-signature consensus; the light-client format is undefined | A post-quantum light client today; any proof of an L2's state that does not pass through a pairing |
| Present | P: 71k gas (one notary) to 514k (67 of 100, after Glamsterdam). S for one to five signers: 113k to 421k. All in ordinary contract code | Glamsterdam, 26 January 2027, raises every data-heavy proof to 64 gas per byte and a new slot to about 103k. A Keccak permutation instruction is "the default to include" in Hegotá `[READ via LS-08 §3]` | A, V or large S on L1; certificates in blobs; a wrapped pairing proof (BN254 is advised insecure classically) |
| Act | Escrows. A smart account with a classical bundler | Frames at Hegotá (first quarter of 2027, no date): an account validated by policy code, the old key retired | A lattice precompile in this fork |
| Move | Swaps; issuer mint under a contract | — | A canonical bridge in either direction |
| Wallet | Seed; ERC-4337 accounts "in active development" | Frame accounts with rotation | — |
| L2s | The same contracts with bytes at the L1 data price: the place for 67-signer lists. Each L2 adds a sequencer key, an upgrade council and usually a pairing proof to the trust statement `[READ via LS-11 §0 item 6]` | OP Stack native interop from 11 January 2027 `[READ via LS-05 §3.8, SEARCH there]` | — |

Other EVM chains (Monad, Avalanche's, the payment chains) take the same contracts; I examined none of them.

### Solana

| | Now | Waits | Not |
|---|---|---|---|
| Read | That a transaction is in a finalized block, under a BLS certificate | SIMD-0772 (February 2027, draft): ML-DSA-44 finality votes, compressible by Dovetail off chain. Receipts in the bank hash: a discussion | Success or failure of a transaction, or any account's data, without re-executing or trusting a node. This is the largest gap on any target |
| Present | P for any policy up to 100 in one or two transactions. S up to 3 of 4 in one 4,096-byte transaction | 8,192 B (January, SIMD-0742) puts 5 of 7 in one; 12,288 B (February, SIMD-0784 draft) puts a 67-signer list in 7. `sol_keccak_p1600` in the first quarter `[READ via QL §1]` | A or V: the one deployed comparison is 109 kB over 30 transactions and 24.6 M compute units `[READ via QL §1]` |
| Act | A Vector account under a policy verifier; an escrow program. Fees paid by an Ed25519 relayer, which is liveness only | ML-DSA-44 fee payers and native signers (Solana 3.0, February): no classical signature anywhere in the path | A native address that rotates |
| Move | Swaps against SOL and any token; an issuer's mint under a policy account | — | — |
| Wallet | The seed derivation; the registry (demo) | Typed signers; the registry leaving demo status | — |

### Cosmos and IBC

| | Now | Waits | Not |
|---|---|---|---|
| Read | Any state key under a CometBFT header, by Ed25519 commits and ICS-23 proofs: the best *state* proofs of any target, all classical | IBC support for post-quantum headers (issue #1711); CometBFT's hybrid proposal (#6220) | A post-quantum IBC client today: one ML-DSA validator stops relaying |
| Present | A CosmWasm contract checks P and S on chains with open upload `[RECALL]`. An IBC client module could verify S, but installing a client type is a governance decision on each chain `[RECALL]` | — | Speaking IBC as a "chain": pqois has no single header. Each authority would be its own client, which IBC's model allows and no relayer supports `[INFERRED]` |
| Act | A contract account | — | — |
| Move | Swaps. ICS-100 is the commit-chain swap L15 names as an ancestor, and it needs a light client of the deciding side; P does not | — | — |

IBC v2 on Ethereum already ships an `AttestationLightClient`, "a multisig that can be used if the counterparty chain does not have a light client protocol" `[READ via LS-05 §3.1]`. That slot is where a pqois authority would sit if a Cosmos chain wanted to hear from one. It is classical today as far as I know; I did not read it.

### Sui and Aptos

| | Now | Waits | Not |
|---|---|---|---|
| Read | Checkpoint or ledger-info chains under BLS | Sui's validator signatures moving to ML-DSA-44 | Post-quantum reading today |
| Present | Sui: any format up to 128 kB in one transaction, so a 67-signer S list is one transaction. Aptos: the same by Move module; limits not checked | — | — |
| Act | **Sui: a native multisig of up to ten independent ML-DSA-65 keys, live.** The only target where a small authority can be an ordinary account with post-quantum authorization and no program. Aptos: single-key SLH-DSA accounts since today; whether its multi-key accounts admit them I did not check | Sui's seed-proof migration for old accounts | More than ten members without a module |
| Move | Swaps; issuer mint under a multisig or a module | — | — |
| Wallet | Sui address aliases keep the address across a key change | — | zkLogin, which is a pairing proof |

### Cardano

| | Now | Waits | Not |
|---|---|---|---|
| Read | Praos headers; Mithril snapshots; all classical | "a bottom-up post-quantum cryptography framework" in the 2026 research vision `[SNIPPET q5]` | Post-quantum reading |
| Present | P in a validator script: hash-locked outputs are the native idiom of this ledger. S for a few signers within 16 kB, execution cost unmeasured | CIP-0206: `verifyMlDsaSignature` and `verifySlhDsaSignature` builtins. It excludes "stateful hash based signatures such as XMSS or LMS, which carry key state that a stateless builtin cannot track" `[SNIPPET q5]`, which does not prevent verifying a one-time signature in script | Large S |
| Act | A script-locked output per lane | — | A standing account with a counter is awkward in this model `[RECALL]` |
| Move | Swaps | — | — |

---

## 8. Cheap now, waiting on 2027, and not possible

**Cheap now** `[INFERRED from the sections above]`
- A P-gated escrow on Solana, Ethereum and its L2s, Sui, Aptos, Cardano, CosmWasm chains, and Bitcoin for up to 23 members.
- S for authorities of one to four signers on Solana in one transaction; on Sui for any size.
- A Sui multisig of ML-DSA-65 keys as a committee account.
- Issuer-minted tokens under a policy account on Solana and Sui.
- Seed recovery through construction A, for every chain.
- A pqois attestation as one more verifier in stacks where the application picks them: LayerZero says "anyone can run a DVN and the protocol is agnostic to how a DVN verifies" `[SNIPPET q14]`; Hyperlane's receiving application "chooses an Interchain Security Module" `[READ via LS-05 §3.7]`. An existing application could add "and policy X attests" to what it requires. That is defence in depth for them and distribution for pqois, and I did not read either interface.

**Waits for 2027**
- January: Solana's 8,192-byte transactions (5 of 7 in one). Glamsterdam, which makes Ethereum L1 dearer for every format here.
- February: Solana 3.0, after which a pqois-driven action on Solana need carry no classical signature; 12,288-byte transactions; SIMD-0772 finality votes if the draft lands.
- First quarter: Hegotá Frames, so an Ethereum account can be validated by policy code and shed ECDSA.
- April or August: Izar, after which Ethereum's votes are hash-based and a light client could be, once someone defines it.
- Undated: Solana transaction receipts; IBC with post-quantum headers; Sui's validator signatures; Bitcoin's BIP-360 and a signature opcode; Cardano's builtins; byte-priced fees on Solana, which would make P and Q cheaper than native lattice signers.

**Not possible, on present knowledge**
- Cross-chain transfer with no third party: "impossible without a trusted third party" `[READ via LS-05 §7.2]`. Every form here names its third party: the lane's arbiter.
- An atomic step that includes a call into another chain's contracts.
- A post-quantum authorization of a Bitcoin spend, or any instruction to Bitcoin after funding.
- A proof to a foreign chain of a negative about pqois ("no other successor", "not revoked"), or of validity. Presences only, as for CM's assemblies.
- One key across chains.
- A committee-held foreign key without the 2026 failure surface.
- A bridged asset safer than the weaker of its two sides `[READ via LS-05 §7.1]`.
- Holding a pairing-wrapped proof to be post-quantum, or since 6 December 2026 to be safe at all over BN254.

---

## 9. The first integration

### 9.1 What it is

**A two-branch escrow program on Solana whose branches open on t of m released seeds of a pqtr-sched lane, with a long timelock exit.** It is L15's "attested" swap with the deciding chain replaced by a participant-chosen arbiter, and it is the payment leg of PT §8.1's conditional sale `[INFERRED]`.

Parties: Ana sells a file and wants USDC on Solana. Bo's agent has USDC there. R is the arbiter they both accept (one notary, or 3 of 4, or a quorum).

| | Step | Where | Size |
|---|---|---|---|
| 1 | Found lane ℓ at R: outcomes {commit, fail}, deadline D in R's time. The commit clause is "Ana's signed acceptance of escrow E, and custody receipts for the ciphertext". R's members hand out `PublishedKey` openings for (ℓ, commit) and (ℓ, fail) | pqois | 97 B at R `[READ via PT §4.5]` |
| 2 | Ana seals the file to (R's commit atom, the agent's key) and deposits it with custodians | pqois | 2.2 to 9 kB `[READ via PT §4.6]` |
| 3 | The agent creates escrow E: amount, Ana's Solana address for the commit branch, its own for the fail branch, the 2·m seed hashes, t, and an exit time T far beyond D | Solana | 456 B account at m = 4 |
| 4 | Ana looks at E with her own node: final, right mint, right amount, and seed hashes that match R's committed leaves. She signs acceptance and sends it to R | pqois | one signature |
| 5 | R admits commit and its members release the commit seeds, or admits fail at D and releases the fail seeds. The other branch's seeds are erased (`Master::resolve`) | pqois | 64 B per member |
| 6 | Anyone submits t seeds to E. Commit pays Ana; fail refunds the agent. The same commit seeds let the agent decrypt the file | Solana | 193 B, about 1k compute units at 3 of 4; one transaction `[RAN §2]` |

### 9.2 Why this one

- **It uses what is built.** A `Release` is already "Keccak only" to check. The Solana program is two loops and a transfer. The one new piece on the pqois side is an `Evidence` implementation that checks Ana's signed acceptance; pqtr-core already carries ML-DSA-65 signatures "for every crate that needs attributable messages" `[READ pqtr-core src/sig.rs]`, and PT's one-time attestation replaces it later.
- **It needs nothing from 2027.** One 4,096-byte transaction covers every policy up to about 59 seeds; 67 of 100 takes two today and one in January.
- **Nothing stands on Solana afterwards.** No client to keep alive, no descriptor to update, no admin key, no council. The program can be deployed without an upgrade authority, because each escrow's value is bounded by the two parties who chose to use it.
- **R sees digests.** It learns a lane, an acceptance and an outcome. It does not learn the chain, the asset or the amount, unless the founding record says so.
- **Each side's risk is its own choice.** Ana relies on her view of Solana and on R for one bit. The agent relies on R for one bit and on the dispute path for the payload (PT §4.6).
- **It runs unchanged at every point of ember's continuum.** The arbiter can be a notary, three friends of both, a group, or a validator set; only m and t in the escrow change. That is PT §8.4's first experiment with a foreign leg attached.
- **The same specification gives an EVM contract and a Bitcoin script.** Three targets, one pqois side.

### 9.3 What must fail closed

| Injection | Expected | Notes |
|---|---|---|
| R releases both outcomes | first submission wins on Solana; the two releases are pqtr-sched's `Equivocation` evidence | needs 2t − m colluding members (PT §1.2) |
| R goes silent before resolving | after T the agent takes the exit; Ana's file stays sealed | T must exceed D by more than any claim delay. This compares Solana's clock with R's, and it is the one place the design does so |
| R admits commit after D | a fault by R; the exit may already have run | bounded by trust in R for the one bit |
| The escrow's seed hashes are not R's | Ana does not accept; the lane fails at D; refund | checked off chain, never on Solana |
| The escrow is rolled back after Ana accepts | Ana has delivered and cannot collect | she waits for finality; from February she can wait for the post-quantum vote too |
| A forger of Ed25519 keys | cannot redirect E, whose beneficiaries were fixed at creation; can empty a beneficiary's ordinary account afterwards | name a Vector account, or from February an ML-DSA address |
| The token's issuer freezes the escrow | funds stuck | issuer risk; no design removes it |
| A garbage payload | PT's dispute lane and a bond | unchanged by the foreign leg |

Open orders, where the maker does not know the taker in advance, need the release to bind the taker's Solana address. L15 priced that at "tens of KB" for a validator set. For a small arbiter it is one to three one-time signatures over the address (1.2 to 3.6 kB, format S), and for a large one it is Q. Neither is in the first build.

### 9.4 Then

1. The same escrow as an EVM contract (one slot per escrow) and as a P2WSH script, behind one test suite driven by the pqtr-sched lane machine.
2. PT's seal lane (attest an arbitrary digest once), with the one-time signature matched byte for byte to Vector's published verifier, and a Vector verifier program for "t of m descriptors attest this digest". That gives policy accounts, issuer mints, rotation and guardian recovery on Solana.
3. The cap, delay and pause logic of §5.4 in that verifier's account program, with the fault injections of §4.1 as tests.
4. A watcher authority for Solana (`Packets` with real signatures), and when SIMD-0772 is live, a `LightClient` evidence kind that checks its votes, with Dovetail as an optional compressor.
5. A Sui multisig for a small authority, as the control experiment for "no program at all".

---

## 10. What this asks of the pqois formats

Small, and all in PT's "formats" list `[INFERRED]`:

1. **A SHA-256 commitment to each seed in the committed leaf**, next to the Keccak one. Zero bytes on the wire, 32 B per tag in the tree, and Bitcoin becomes a target.
2. **A scheme identifier for one-time signatures, with one variant equal to a published verifier's.** Ethereum chose "Keccak-256 as the single hash for hash-based cryptography" `[READ via LS-08 §3]`, the Solana verifier uses Keccak-256, pqtr uses Keccak-256. The prior-art note's preferred vote signature is a different Winternitz variant; carrying both is cheap and the identifier is already required by PT's format 1.
3. **Lane founding records that can carry a foreign binding** (chain, program, escrow address) as an opaque digest, so that one lane's bit is not replayable against an escrow the parties did not mean.
4. **Per-lane keys for Q**, if large authorities are to say arbitrary things abroad: one 32-byte commitment per member per lane, published with the lane's other openings.
5. **A cut format whose root a foreign program can store**, so that C is available; PT already has cuts.

Nothing here asks for a token, a validator set or a global clock.

---

## 11. Open problems, and the claims that most need scrutiny

**Open** `[INFERRED]`
1. **Clocks at the exit.** T on the foreign chain against D at the arbiter is a cross-authority time comparison with a margin chosen by feel. A statement of what margin is safe under what assumption is missing.
2. **Solana events.** Until receipts are committed there is no light way to learn that a Solana transaction succeeded. Whether a pqois watcher set should push for discussion #774, or simply re-execute, is a question about where to spend effort.
3. **Policy privacy on a public chain.** An escrow publishes m seed hashes. Anyone holding R's public schedule can match them and learn who arbitrates. Hiding that is PT's open problem 7 with a public audience.
4. **Bribery.** "A share that anyone can verify is also a share that a bribery contract can verify" `[READ L16 §22, lesson 3]`. A foreign contract that pays for early seeds is easy to write. In the escrow an early seed *is* the outcome, so the bribe buys a fault with evidence; for sealed content it buys a silent opening. Not analysed here.
5. **Large-authority messages.** Q is my reading of an abstract, an introduction and one definition. Its accountability section, its key management, and whether its "pre-validated statement" model really matches a seal lane are unread.
6. **The optimistic route on Ethereum.** Blind challenges, their pricing, and the window are sketched and not specified.
7. **Who relays.** Every claim is permissionless, and someone must hold the foreign fee token. For agents this is a budget line; for people it is a usability problem I did not address.

**Claims that most need ember's scrutiny**
1. "Most foreign facts need no light client" (R1). It holds for two-party deals and issuer-witnessed assets. A venue with k depositors on a foreign chain is unattended for k − 1 of them.
2. "No committee holds a key" removes the 2026 failures. It replaces them with one-time key state, which has its own failure (reuse after a restore). I argued the tag-to-leaf binding handles it; that is an argument, not a test.
3. "Bytes decide the cost." True on Ethereum after Glamsterdam by the formula. On Solana it rests on a draft fee proposal not existing yet; today 22 transactions are simply slow.
4. The Bitcoin script. I simulated a subset. The 201-opcode count for unexecuted branches, the standardness limits and the exit branch are from memory.
5. Every gas figure. They come from one formula, one guessed per-hash cost and three snippets of EIP text. None was measured, and Glamsterdam's state-access repricing (EIP-8038) is not modelled at all.
6. "Threshold ML-DSA is last." It is last for an open or changing membership. A fixed five-member institution may reasonably disagree.

---

## 12. What I read and did not

**Read in this lane.**
- `participant-trust.md` in full. `committees.md` §0 and §1.1–1.2 (60 of 525 lines). `architectures.md` §1.1, §2 opening, §2.1, §2.3–2.5, §5.
- Landscape: `05-light-clients-bridges-interop.md` and `08-post-quantum-chains-migrations.md` in full; `11-l0-shared-security-rollups.md` §0–§2; `index.md` §0 items 1–11.
- L15 report §1 and §3–§8. L13 report §2.6. L16 report §0, §8, §16, §22–§24. The qsag literature watch §1, §3, §4, §7 and its closing list.
- pqtr-sched: `README.md` to the trust-boundary section, `src/lanes.rs` and `src/tag.rs` in full, `src/schedule.rs` lines 10–80 and 195–300; pqtr-core `src/lib.rs` lines 1–40 and `src/sig.rs`. I built and ran nothing in that tree.
- Papers: Dovetail (abstract, the performance paragraph, Table 6); deterministic QUASI (abstract, §1, the QOTS definition); Beskar, Quorus 2.0 and Triptych (abstracts and first pages, from the ePrint mirror).
- Fifteen searches; I read excerpts only and opened no page.

**Not read, and relied on through another lane's tag, a snippet or memory.** Every SIMD, EIP, BIP and CIP text (the landscape and literature lanes read several in full; I read none); the Vector, solana-winternitz and registry repositories; Sui's and Aptos's documentation beyond excerpts; Cardano's Plutus cost model and builtin list; CosmWasm and IBC client-module rules; Bitcoin's script interpreter and policy code; the LayerZero and Hyperlane verifier interfaces; Circle's CCTP contracts; the three threshold ML-DSA protocols beyond their first pages, and whether any handles a FIPS 204 context string; QUASI's accountability section; EIP-8038; Solana's stake distribution and rent schedule; every L2.

**Not done.** No program, contract or script was written for any chain. No transaction was sent or simulated on any chain. The escrow is specified to the level of the table in §9.1 and no further. No paper was downloaded, so nothing was added to paperbin.

## Files

- `~/dev/pqois/docs/design/integration.md` (this file)
- `~/dev/pqois/docs/design/scripts/integration/integration_costs.py` and `integration_costs.out`
- Search excerpts: `<scratch>` through `q15-squads.txt`
