# 07. Privacy L1s and privacy layers: what each hides, what each leaks, and what is post-quantum

Survey lane G, written 2026-12-21. Nothing here is implemented or proved by us.

Tags: `[READ <source>, <where>]` = I read that text; `[READ abstract]`; `[SEARCH]` = a search-result
excerpt I did not open (where the excerpt is of the primary page itself I say so); `[RECALL]` = my
memory, unchecked; `[INFERRED]` = my reasoning. Fetched copies are in
`<scratch>` (called `dl/` below) and search
outputs in `.../G/s/`.

Scope. Pre-ordering confidentiality (encrypted mempools) is in
`~/dev/dregg-winter-workshop/docs/papers/consensus-release/lanes/L16-landscape/report.md`
(Penumbra's sealed batch swaps in its section 5, Sui Seal in section 16). Network anonymity, mixnets
and private reads are in `.../lanes/L24-anon-pir/report.md`. L24's channel table ends with the
opened payload, marked "out of scope: needs shielded execution" [READ L24 §1.1 row 10]. This file is that row:
who learns what after a transaction is final.

One piece of context from L16 §0.2 colours everything below. On 2 and 5 December 2026 US agencies
and two AI labs announced weaknesses "in the underlying mathematics" of some deployed cryptography,
said not to affect NIST's post-quantum standards; the NSA advisory lists pairing-based cryptography
among the things to inventory; the Ethereum Foundation wrote on 6 December that BN254 "should now be
treated as insecure, including against classical, non-quantum attackers" [READ L16 §0.2, which read
these second-hand]. Zcash, Monero, Aztec and Miden all published or accelerated post-quantum plans in
the following two weeks (sections 1, 2, 8). "Post-quantum status" is therefore not only a
long-horizon column.

## 0. Answers in brief

The cold question: *what are the ways a chain can keep amounts, parties and contract state private
after finality, what does each leak and cost, and which can be built without elliptic curves?*

There are six ways. Each is one answer to "who is allowed to see the data that validity depends on".

1. **Nobody sees it; a zero-knowledge proof stands in for it (shielded pool).** Value lives in
   commitments in a global tree; a spend publishes a nullifier and a proof. Hides amounts, sender,
   receiver, and (multi-asset pools) asset type. Leaks: that a transaction happened, when, its fee,
   its input/output count, and everything at the pool boundary. Costs: 2–10 kB and seconds of client
   proving per transaction on elliptic curves; every validator keeps every nullifier forever; a
   soundness bug is invisible inside the pool (Zcash 2026, Iron Fish 2026). **Without curves: yes.**
   Hash commitments, hash nullifiers and a hash-based proof are a drop-in for the validity part; the
   cost is proof size (tens to hundreds of kB per transaction unless a block's proofs are folded into
   one) and note delivery (a lattice KEM ciphertext of about 1.1 kB per output, an isogeny key
   exchange that is months old, or off-chain delivery).
2. **The same, generalised to contract logic executed and proved on the client (Aztec, Aleo, Miden,
   Midnight, Mina zkApps).** Hides private state and the arguments of private functions; in some
   designs the code that ran. Leaks whatever touches shared public state, because that part runs on
   the network in the clear. **Without curves: partly, today.** Miden's proofs are hash-based already;
   the others are pairing or discrete-log systems with migration plans dated 2027–2030.
3. **Hardware sees it (TEE chains: Secret, Oasis Sapphire, Phala).** Cheap and general. Every
   deployed platform has been broken by physical or side-channel attacks in 2024–2026, and one
   extracted key opens all past state. **Without curves: not a meaningful question;** the trust is in
   a chip vendor and in whoever is physically near the machine.
4. **A committee could see it but computes under encryption (threshold FHE: Zama, Fhenix; MPC:
   Arcium, Partisia, Nillion).** Hides amounts and contract state, not addresses or access patterns.
   A threshold of the committee can decrypt everything, silently. Throughput is tens of transactions
   per second on CPUs as of the vendor's own figures. **Without curves: yes for the encryption**
   (it is lattice-based); the input proofs and host-chain signatures are not yet.
5. **Encrypt amounts only, on a transparent chain (Solana confidential transfers, Aptos confidential
   APT, Zether-style).** Hides amounts and balances; sender and receiver stay public. Additively
   homomorphic ElGamal plus sigma and range proofs. **Without curves: no deployed version;** and
   because ElGamal is only computationally hiding, every recorded balance opens to whoever breaks the
   curve.
6. **Do not replicate the data (need-to-know ledgers: Canton, Zef/FastPay coins, client-side
   validation, Holochain).** Validators order or countersign opaque items; only the stakeholders hold
   and validate the content. This is the only family that reduces cost instead of adding it.
   Integrity then rests on the stakeholders' own validation, or on a recursive proof the recipient
   checks. **Without curves: yes;** the strongest post-quantum proposal in the whole survey is here
   (Compact Shielded CSV: 96 bytes on chain per single-input payment, nothing verified by consensus).

Three findings a design should carry:

- **Hidden amounts hide counterfeiting.** In 2026 alone, soundness bugs were found in Zcash's Orchard
  circuit (live four years, found by an AI-assisted audit), in Iron Fish (exploited; the network was
  abandoned), in Aztec's Alpha V4 and, in 2025, twice in Solana's ElGamal proof program. The only
  defence that worked was a public value boundary per pool (Zcash's turnstile) plus the ability to
  ship a consensus change in days.
- **Three different things are called "post-quantum privacy"** (section 8): forgery, retroactive
  opening of recorded ciphertexts, and the cost of replacements. Zcash's own analysis is the clearest:
  perfectly hiding commitments and zero-knowledge proofs leak nothing later, but elliptic-curve note
  encryption does, and discrete-log commitments stop binding, so funds can be forged.
- **Most privacy L1 teams of 2022–2025 are gone or have pivoted** (section 9). The survivors either
  are money in their own right (Zcash, Monero), ride a large host chain's assets (Railgun, Privacy
  Pools), or have an institutional sponsor (Canton, Midnight, Aleo's stablecoin issuers).

## 1. Shielded-pool payment systems

**How it works.** A note is a commitment to (value, owner key, randomness). All note commitments go
into an append-only Merkle tree. To spend, the owner publishes a nullifier (a pseudorandom function
of the note under the owner's key, unlinkable to the commitment) and a zero-knowledge proof that the
nullifier belongs to some note in the tree, that the owner authorised the spend, and that inputs
equal outputs plus fee. Validators check the proof and that the nullifier is new. The sender
encrypts each new note to the recipient and posts the ciphertext on chain; recipients find their
notes by trial decryption [RECALL: Zerocash, Ben-Sasson et al. 2014; restated in READ
`~/paperbin/2025-bowe-miers-evolving-nullifiers-2025-2031.txt` §1]. Monero uses a
different membership mechanism (a ring of decoys per input) with the same commitments-and-key-images
skeleton.

### 1.1 Zcash (as of 2026-12)

Source for this subsection unless tagged otherwise: the protocol specification
`~/paperbin/zcash-protocol-spec-v2026.9.0-nu7.txt` (dated 16 November 2026; I read §3.2,
§4.2.3 on Orchard keys, §6 upgrade history and the reference list, not the whole document) and the
ZIPs fetched to `dl/zip-*.md`.

- **Pools.** Sprout (2016; SHA-256 commitments, Groth16), Sapling (2018; Groth16 over BLS12-381,
  Pedersen commitments on Jubjub), Orchard (2022, NU5; Halo 2 with an inner-product argument on the
  Pallas/Vesta cycle, no trusted setup) [RECALL for the curve details; READ ZIP 2005 "Effects of
  discrete-logarithm-breaking attacks" for the list of primitives per pool], and since 28 July 2026
  **Ironwood** [READ spec §6: NU6.3 at height 3,428,143].
- **The 2026 Orchard soundness bug.** On 29 May 2026 Taylor Hornby, doing an AI-assisted audit of
  Orchard for Shielded Labs, reported that the variable-base scalar multiplication gadget in
  `halo2_gadgets` was missing a copy constraint: the prover could run part of the loop against a base
  of its choice, so the gadget returned `[a]base + [b]B'` instead of `[scalar]base`. Exploitation
  "could have allowed balance violation and theft of funds". A soft fork disabled all Orchard
  actions from height 3,363,426 (the first attempt 60 blocks earlier failed because some pools had
  not upgraded); NU6.2 re-enabled Orchard with a corrected verifying key on 3 June. Orchard was off
  for about 24 hours. The code had been deployed since zcashd v5.0.0 [READ `dl/zip-0257.md`
  Motivation and Specification; READ `dl/zodl-orchard-vuln.txt` timeline and "Technical Details"].
  "There is no evidence that the vulnerability was exploited", but the team is explicit about why
  that is weak evidence: "Because shielded transaction values are hidden by design, inspecting
  transactions inside the Orchard pool cannot establish whether counterfeit ZEC was ever created.
  Instead, that question can only be answered at the pool's boundary" [READ `dl/zodl-ironwood.txt`].
- **Ironwood (NU6.3) is the response.** A new pool running the corrected Orchard protocol. Orchard
  becomes exit-only: no new value may enter, and every Orchard action must pay the same receiver it
  spends from, so counterfeit value cannot circulate without crossing the ZIP 209 turnstile
  [READ `dl/zip-0258.md` "Consensus rules from NU6.3 activation"; `dl/zip-2006.md` Abstract and
  Motivation]. The privacy cost is stated in ZIP 2006: with cross-address transfers disabled, the
  action count leaks more about the shape of a migration [READ `dl/zip-2006.md` "Privacy
  Implications", first paragraph only].
- **Quantum recoverability (ZIP 2005, final, live in Ironwood).** Section 8 gives the analysis. In
  short: Ironwood notes derive their commitment randomness from a hash of all note fields, so that a
  future "Recovery Protocol" with a post-quantum proof can spend them after the elliptic-curve
  protocols are switched off. It "does not by itself make the protocol secure against quantum
  adversaries"; funds in Sprout, Sapling and Orchard would be unspendable after the switch-off
  [READ `dl/zip-2005.md` Abstract, Motivation, Requirements, Cost, both "Effects of ..." sections].
- **NU7 (6 November 2026)** shortened block spacing to 25 seconds and removes 60% of fees from circulation for later
  re-issuance through the block subsidy. It did
  **not** deploy shielded assets [READ spec §6: NU7 lists ZIPs 259, 218, 235, 237, 2003, 2008; ZIP
  226/227 are absent]. Zcash Shielded Assets (ZIP 226 transfer, ZIP 227 issuance) remain specified
  and unactivated [SEARCH zechub.wiki; consistent with the spec].
- **NU8 (17 December 2026, height 3,685,000)** added transparent outputs spent with "Bonsai", a
  stateless hash-based signature derived from SPHINCS+ (40-byte public key, 7,812-byte signature,
  about 9 seconds to sign on a hardware wallet), and closed Sapling to new deposits. The ZIPs were
  created 4–7 December 2026 and still carry status "Draft" [READ `dl/zip-0280.md` Motivation and
  Specification; `dl/zip-0273.md` Abstract, Motivation, Privacy Implications; `dl/zip-0274.md`
  Abstract; activation date and height from SEARCH excerpt of zfnd.org]. These outputs are
  transparent. ZIP 280 says NU8 "sets the groundwork for deploying an efficient post-quantum
  shielded pool"; no such pool is specified in what I read.
- **Tachyon (proposal, not activated).** Replaces "every validator stores every nullifier forever"
  with epochs: nullifiers change per epoch, validators keep a rolling window, and the wallet proves
  with proof-carrying data that none of its note's earlier nullifiers appeared. An untrusted
  "oblivious syncing service" builds most of that proof and sees values that "are essentially
  arbitrary". It also aggregates a block's shielded proofs. The proof system (Ragu, a Halo-style
  recursion library) is "still under construction"; the payment layer has two candidate designs, one
  using private information retrieval and post-quantum key exchange [READ `dl/tachyon-roadmap.txt`
  whole page; SEARCH excerpts of tachyon.z.cash overview and blog; READ abstract of
  `2025-bowe-miers-evolving-nullifiers-2025-2031.txt`]. Tachyon is elliptic-curve based.
- **Usage.** 4,914,841 ZEC, 28.7% of supply, in shielded pools on 21 December 2026: Ironwood
  4,421,130, Sapling 247,089, Orchard 234,397, Sprout 12,224 [SEARCH atlaszec.com snapshot; two other
  trackers agree to three figures]. So about 71% of ZEC is transparent, and five months after the
  bug about 5% of the shielded total had still not left Orchard. [INFERRED from those numbers]
- **Sizes.** A 2-in-2-out transaction is 2,756 bytes all-in for Sapling (512-byte memo) and 9,160
  bytes for Orchard, as tabulated by a 2026 paper from the sources' own figures [READ ePrint
  2026/2596 Table 1, `dl/eprint-2026-2596.txt`]. Client proving time: seconds on a phone [RECALL,
  no number checked].
- **Measured de-anonymisation.** Kappos et al., "An Empirical Analysis of Anonymity in Zcash"
  (USENIX Security 2018) linked most shielded-pool round trips of that era by value and timing at
  the transparent boundary [RECALL, not opened]. The lesson generalises: with 71% of supply
  transparent, most privacy loss is at entry and exit.

### 1.2 Monero (as of 2026-12)

- **Deployed.** Each input names a ring of 16 outputs (one real, 15 decoys); amounts are Pedersen
  commitments with Bulletproofs+ range proofs; recipients get one-time stealth addresses; the key
  image prevents double spends [RECALL; ring size 16 since August 2022 confirmed by SEARCH excerpt of
  Rucknium's OSPEAD documentation]. All transactions are private; there is no transparent pool.
- **Measured weakness of decoys.** The OSPEAD study estimates that an adversary using the
  maximum-a-posteriori decoder guesses the real spend with probability 23.5% against real users of
  the default wallet since August 2022; the floor at ring size 16 is 6.25% [SEARCH excerpt of
  `rucknium.github.io/OSPEAD/...performance-evaluation.html`, Table 13.1]. That is an effective
  anonymity set of about 4 per input [INFERRED 1/0.235], before any chain-reaction or timing analysis
  (Möser et al. 2018 [RECALL]).
- **Full-chain membership proofs (FCMP++) with the Carrot addressing protocol: not on mainnet.** As
  of 3 December 2026 it runs on a stress-test network (the third forked on 5 October 2026); mainnet
  is on ring signatures; no activation date; an audit of the consensus-side code was in its third
  phase; a developer's working schedule says June 2027 [SEARCH monero.love summary of the 2 December
  Monero Research Lab meeting; dev.to guide]. A fix to the generalised Bulletproofs found in review
  raised transaction sizes by about 33%; a 2-in-2-out transaction is now 10,425 bytes [SEARCH excerpt
  of the 15 April 2026 Research Lab meeting log, `monero-project/meta` issue 1371]. FCMP++ makes the
  anonymity set every output on the chain. It is a discrete-log system (curve trees).
- **Post-quantum plan.** On 5 December 2026 tevador opened "Fully post-quantum Monero": the roadmap
  is (1) FCMP++ and Carrot, "fully classical protocols (with some improvements to forward secrecy)",
  (2) Jamtis addresses with post-quantum privacy, (3) a fully post-quantum protocol reached through a
  turnstile; "given recent events, we need to accelerate". The sketch: FRI-based STARK with
  recursion, Poseidon or Blake2s, SPHINCS+ spend authorisation proved inside the transaction proof
  (so the signature never goes on chain), X448 hybridised with the isogeny key exchange MIKE for
  note delivery. Stated costs: "transaction sizes on the P2P layer are hundreds of KB", wallet
  scanning about 5 ms per on-chain transaction, no unlinkable subaddresses [READ
  `github.com/monero-project/research-lab/issues/167`, first 4,500 characters of the issue body; the
  14 comments not read].
- **Access.** Binance, Kraken (EEA) and OKX delisted XMR in 2024–2025; the EU Anti-Money-Laundering
  Regulation 2024/1624 Article 79 bars providers from handling anonymity-enhancing coins from 10 July
  2027 [SEARCH; regulation text not opened].

### 1.3 Penumbra, Namada, Iron Fish, Firo, Mimblewimble

- **Penumbra.** Shielded-by-default Cosmos chain with a multi-asset pool, shielded staking and the
  batch-swap DEX described in L16 §5. Penumbra Labs' site reads "Penumbra Labs is winding down
  operations. All our software contributions ... are open sourced" (© 2025) [SEARCH excerpt of
  penumbralabs.xyz itself]; a community post of January 2026 says the company shut down "over four
  months ago" [SEARCH]. I did not establish whether the chain still produces blocks. Groth16 over
  BLS12-377, decaf377 [RECALL].
- **Namada.** Multi-asset shielded pool (a Sapling derivative) reachable by IBC, so assets from other
  chains share one anonymity set. Around 17–19 June 2026 about $600K of IBC assets were drained from
  the pool through an IBC transfer logic flaw; the loss went unnoticed for a day or two because an
  indexer served stale balances [SEARCH DefiLlama hack entry; READ excerpts of
  `forum.namada.net/t/the-state-of-namada-and-what-to-do-about-it/1936`: posts of 19–28 June and 27
  July 2026]. The forum thread records that a co-founder left the developer company at the end of Q1
  2026, that core commits "dried up", and that by 27 July there had been "no follow-up on the masp
  bug". Pool value fell from an all-time high of $2.59M to a few hundred dollars [SEARCH DefiLlama].
  No root-cause post-mortem found.
- **Iron Fish.** Sapling-style L1. The team joined Base in March 2025; the foundation went to
  maintenance mode on 20 April 2026; on 30 October 2026 it announced "we are officially ending all
  remaining support" after tracing abnormal bridge activity to "an inflation bug in the Iron Fish
  blockchain itself": an attacker spent notes multiple times and left through the bridge; "this code
  path was within the scope of both our external and internal audits" [SEARCH excerpts of the team's
  own posts; a news summary attributes it to a 2019 Merkle-tree implementation flaw].
- **Firo.** Lelantus Spark (one-out-of-many proofs, no trusted setup, discrete log). A hard fork on
  4 September 2026 was announced as "full Spark functionality is being restored" [SEARCH excerpt of
  the project's post]. That wording implies Spark had been restricted earlier in 2026; I did not find
  why.
- **Mimblewimble (Grin, Beam, Litecoin's extension block).** Amounts are Pedersen commitments; there
  are no addresses; spent outputs are cut through. It does not hide the transaction graph from a node
  that watches the mempool before aggregation [RECALL: Bogatyy 2019]. A 2026 measurement of
  Litecoin's extension block over May 2022–November 2025 finds monthly activity in the hundreds to
  thousands of outputs and a single peg-in of about 500,000 LTC followed immediately by a 730,000 LTC
  peg-out [SEARCH excerpt of Montalto, Barbereau, Marinissen, CAAW 2026]. The privacy set is small
  and the boundary is visible.

### 1.4 Contract-level pools on a transparent chain: Tornado Cash, Railgun, Privacy Pools

Same mechanism, deployed as a contract. The pool inherits the host chain's liveness and its
transparent boundary: every deposit and withdrawal is a public transaction with a public payer of
gas, which is why relayers exist.

- **Tornado Cash.** Fixed denominations, Groth16 over BN254 [RECALL]. Immutable contracts.
- **Railgun.** Arbitrary amounts and tokens, internal transfers, calls into DeFi from the pool;
  "Private Proofs of Innocence" screen each deposit against a blocklist, and a blocked deposit can
  only return to its origin. $85.7M locked on 21 December 2026 [SEARCH DefiLlama; mechanism from
  SEARCH]. Groth16 over BN254 [RECALL].
- **Privacy Pools.** The withdrawer proves, besides membership in the full deposit tree, membership
  in an "association set" chosen to exclude known-illicit deposits (or exclusion from a bad set), so
  honest users can separate themselves without revealing which deposit is theirs [READ
  `~/paperbin/2023-buterin-illum-nadler-schar-soleimani-privacy-pools.txt`, abstract and
  the association-set passages only]. Deployed by 0xbow, with an "association set provider" that vets
  deposits; more than 2,500 ETH in by February 2026 [SEARCH].
- **Measured anonymity.** Heuristics on deposit and withdrawal address reuse, timing and gas payers
  cut Tornado's effective anonymity sets by roughly a quarter to a third in one academic study
  (Wang et al., WWW 2023) [RECALL, not opened]. I found no comparable study of Railgun or Privacy
  Pools.
- **All three rest on BN254 pairings** [RECALL], the curve the Ethereum Foundation said on 6
  December 2026 to treat as classically insecure [READ L16 §0.2]. A break of the proof system is a
  drain of the pool, not a privacy loss. [INFERRED]

**Legal history, from the documents I opened and those I did not.**

- 8 August 2022: OFAC designates Tornado Cash, including its contract addresses [RECALL].
- 10 August 2022: Alexey Pertsev arrested in the Netherlands; 14 May 2024 convicted of money
  laundering, 64 months (ECLI:NL:RBOBR:2024:2069); released under electronic monitoring in February
  2025; appeal pending with no ruling as of 12 November 2026 [SEARCH prifi.info case page].
- 26 November 2024: the Fifth Circuit holds that "the immutable smart contracts at issue in this
  appeal are not property" and that "OFAC exceeded its statutory authority"; reversed and remanded
  [READ *Van Loon v. Department of the Treasury*, No. 23-50669: only the holding sentences, found by
  search in `dl/vanloon.txt` (lines 65–92, 928, 1441–1448, 1485), not the reasoning; added to
  paperbin].
- 21 March 2025: Treasury, "based on the Administration's review of the novel legal and policy
  issues", "exercised our discretion to remove the economic sanctions against Tornado Cash"
  [READ `dl/treasury-sb0057.txt`; date RECALL].
- August 2025: a Manhattan jury convicts Roman Storm of conspiring to operate an unlicensed money
  transmitting business and deadlocks on the laundering and sanctions conspiracies. As of August
  2026 his acquittal motion is undecided, he is unsentenced, and retrial on the two counts is set for
  26 April 2027 [SEARCH Decrypt, The Block].
- November 2025: Samourai Wallet's founders, after guilty pleas, receive five and four years
  [SEARCH].
- What the record shows [INFERRED]: sanctions on immutable code failed in court; prosecution of the
  people who wrote, operated front-ends for, or profited from a pool did not. A chain with a known
  validator set that runs a shielded pool is closer to the second category than to the first.

### 1.5 Cost, benefit, pain, strongest version

- **Cost.** Per transaction 2–10 kB and one or two proofs (table in 1.1, 1.2); client proving in
  seconds; one nullifier stored forever per spend ("gigabytes per day even at modest TPS" [SEARCH
  excerpt of tachyon.z.cash overview]); wallet sync by trial decryption of every output on chain.
- **What it buys.** Amount, sender, receiver and (multi-asset) asset type hidden from everyone
  including validators, with integrity checked by everyone.
- **Pain that happened.** Counterfeiting bugs that cannot be seen from inside (Zcash 2018 [RECALL]
  and 2026, Iron Fish 2026); pool drains through the bridge side (Namada 2026); small anonymity sets
  when shielding is optional (71% of ZEC transparent; Litecoin's extension block); decoy analysis
  (Monero); delistings and prosecutions.
- **Inherent or not.** Invisible counterfeiting is inherent to hidden amounts; the turnstile bounds
  the damage to the pool's balance and is cheap. The nullifier set growth is inherent to the
  Zerocash design and is what Tachyon and client-side validation (section 6) remove. Small anonymity
  sets are a deployment choice (opt-in shielding). [INFERRED]
- **Strongest version.** Classical: Orchard/Ironwood (no trusted setup, formally verified after the
  bug, turnstile, viewing keys, recoverability hook), with Tachyon's pruning if it ships.
  Post-quantum: see section 8.3.

## 2. Private programmable state

**How it works.** Generalise the shielded pool: a "note" may carry arbitrary data, and the circuit
that authorises spending it is application code. The user's device executes the private part of a
contract against notes it holds and produces a proof; the network sees commitments, nullifiers and
the proof. Anything that many users must read or write concurrently (a pool's reserves, an order
book, a counter) cannot live in one party's notes, so every system has a second, public kind of
state that validators execute in the clear, and a rule for how private code may call it. That
boundary is where the leaks are. [INFERRED summary of the systems below]

### 2.1 Aztec (as of 2026-12)

- **Design.** A rollup on Ethereum. Private functions run and are proved in the wallet; public
  functions "execute on the network, the way a Solidity function does on Ethereum". "What goes to the
  network is the proof, the new note commitments, and the nullifiers. The amounts, the
  counterparties, and the contract logic you ran all stay on your machine" [READ
  `dl/aztec-stack.txt`]. A private function can enqueue a public call; the arguments of that public
  call, and its timing, are public [RECALL of the protocol docs, not re-read].
- **Status.** Transactions were switched on with the "Alpha Network" on 31 March 2026; "Alpha V5"
  followed in July 2026, passed by token-holder vote. V5 "resolves critical vulnerabilities found in
  Alpha V4 along with additional bugs discovered since launch" [READ `dl/aztec-v5.txt`; dates from
  SEARCH excerpt of aztec.network/roadmap]. The team writes that its "AI audit harness has found
  critical vulnerabilities, including ones that months of expert human internal and external audits
  didn't find", patched in a coming v6 [READ `dl/aztec-pq.txt`].
- **Measured.** Proving a private transaction "takes about 2.5 seconds on a laptop and about 7 in a
  browser" in V5; blocks about every six seconds; "more than 3,500" sequencers each with at least
  200,000 AZTEC staked, one chosen at random per block; "more than 50" provers, each proving a
  32-block epoch [READ `dl/aztec-stack.txt`].
- **Pain.** After the V5 upgrade on 14 July 2026 a 24-hour slashing grace period shipped where 7
  days was intended; about 370,000 AZTEC was slashed for inactivity before a veto council paused it
  [SEARCH excerpt of the team's incident report on forum.aztec.network].
- **Post-quantum.** The proof system (CHONK) is "elliptic-curve and pairing-based". Plan published
  15 October 2026: hardened libraries against harvest-now-decrypt-later by February 2027, full
  migration by 2030; revised on 3 December 2026 to "no later than the end of 2027", with "an
  internal version of Aztec where the rollup-side of our protocol is post-quantum" and client-side
  proving as the open problem [READ `dl/aztec-pq.txt` first two thirds; `dl/aztec-pq2.txt`]. Two
  design points in that post are worth keeping (section 8.2): public keys are hashed inside
  addresses, and note delivery is not fixed by the protocol.

### 2.2 Aleo (as of 2026-12)

- **Design.** Private state is "records" (encrypted, owned, consumed and created like notes);
  programs run off chain in snarkVM, which "compiles it into a circuit, runs it with the user's
  inputs, and produces a ZK-SNARK proof"; validators verify proofs and execute "async functions"
  that update public mappings [READ SEARCH excerpts of docs.aleo.org architecture and validators
  pages]. The proof system is Varuna, a pairing-based SNARK over BLS12-377 with a universal setup
  [docs excerpt for the name; curve and setup RECALL]. Which program and function was called is
  public; inputs and records are not [RECALL].
- **Consensus and membership.** AleoBFT, stake-weighted; committee capped at 200 validators, each
  needing 10,000,000 credits of total stake [READ docs excerpt]. Separate "provers" earn rewards for
  solving a proof puzzle.
- **Adoption.** Two issuer-backed stablecoins, USAD (Paxos, February 2026) and USDCx (Circle)
  [SEARCH]. The stablecoin use is the visible traction.

### 2.3 Miden (as of 2026-12)

- **Design.** Accounts and notes. An account may be private: the chain stores only a commitment to
  its state, and the owner executes transactions locally and submits a STARK proof. Notes may be
  private: only a hash is on chain, and the content travels off chain [RECALL of the Miden docs;
  consistent with READ `dl/miden-pq.txt`]. "Only commitments to encrypted data go onchain, the
  actual encrypted data is handled by offchain components such as Guardians and the Note Transport
  Layer" [SEARCH excerpt of a miden.xyz post].
- **Leaks stated by the team.** If the user delegates proving, "that operator receives the signature
  and can recover the sender's public key from it"; "Miden also uses elliptic curves to encrypt
  private inputs sent to validators"; "validators still sign blocks with ECDSA" [READ
  `dl/miden-pq.txt`].
- **Status.** A "partner mainnet" is live for invited users through the Bread wallet [SEARCH excerpt
  of miden.xyz]; the documentation snapshot of 12 October 2026 could not confirm public mainnet
  availability [SEARCH excerpt of docs.miden.xyz]. Operator set: not established.
- **Post-quantum.** Transaction and batch proofs are hash-based STARKs "from day one"; since early
  December 2026 guarded accounts can sign with Falcon-512 and keep their address; block signatures
  and input encryption are still elliptic-curve [READ `dl/miden-pq.txt`].

### 2.4 Midnight, Mina, Anoma, Dusk (as of 2026-12)

- **Midnight.** Shielded tokens (Zswap, a Zerocash derivative with atomic swaps) plus contracts in
  the Kachina model: a public on-chain state and a private local state per user, with a proof that
  the public transition is consistent with some private one [RECALL]. Genesis block 17 March 2026;
  block production by a permissioned federation (up to 13 operators, named partners include Google
  Cloud, MoneyGram, Worldpay, Vodafone's Pairpoint, Blockdaemon); permissionless contract deployment
  from 28 September 2026; a million cumulative transactions within a month of that [READ SEARCH
  excerpts of midnight.network FAQ and blog]. Pairing-based proofs [RECALL].
- **Mina zkApps.** A zkApp account holds a few field elements of on-chain state (8, rising to 32 with
  the Mesa upgrade [SEARCH excerpt of minaprotocol.com]) and a verification key; users prove state
  transitions off chain with private inputs. Privacy is of the inputs only: the account updates are
  public, and there is no shielded token pool. Proofs use an inner-product argument on the Pasta
  curves (discrete log, no pairings) [RECALL]. I did not check whether Mesa has activated.
- **Anoma.** The resource model: a resource has a logic predicate, a quantity and a kind; a
  transaction consumes and creates resources and balances per kind, with commitments and nullifiers
  and a proof per resource logic; shielded and transparent resources share the format [RECALL;
  `~/paperbin/2024-khalniyazova-goes-anoma-resource-machine-spec.pdf` is local and I did
  not read it]. Deployed form as of 2026: a "protocol adapter" contract on EVM chains and a shielded
  payments product in private beta on Base [SEARCH excerpts of docs.anoma.net and forum.anoma.net].
  Not a standalone L1.
- **Dusk.** Two native transaction models: Moonlight (public accounts) and Phoenix (shielded notes).
  On mainnet, "admission of new Phoenix transactions [was] paused" at the Boreas restart on 10 June
  2026; "Phoenix is not retired and is intended to reopen in a follow-up upgrade"; the regulated
  asset protocol Zedger is "paused in favor of" an EVM-side successor on testnet [READ
  `dl/dusk-boreas.txt` and SEARCH excerpt of docs.dusk.network core components]. The page I read
  does not say why Phoenix was paused. So as of December 2026 Dusk mainnet accepts only public
  transactions.

### 2.5 Cost, benefit, pain, strongest version

- **What can be hidden.** State owned by one party (or a small set who share a key), the arguments
  and often the identity of the caller, and in Aztec the fact of which private function ran.
- **What composability with public state leaks.** Every interaction with shared state is a public
  call with public arguments at a public time; a private swap against a public pool reveals the
  pair, the amount and the block. Fees are paid publicly or through a fee-paying contract whose use
  is itself a signal. Systems differ on whether the called program is public (Aleo, Mina: yes).
  [INFERRED from 2.1–2.4]
- **Cost.** Client proving in seconds on pairing systems (2.1); the engineering cost of a recursive
  client-side prover; for the network, a rollup-style prover market (Aztec: 50+ provers).
- **Pain.** Critical soundness bugs in new circuits (Aztec V4); slashing misconfiguration (Aztec);
  shielded mode switched off in production (Dusk); federated or invitation-only launches (Midnight,
  Miden); products retreating to contracts on other chains (Anoma).
- **Strongest version.** For generality, Aztec (the only one with private functions, public
  functions, client-side proving and an open sequencer set all live). For post-quantum readiness,
  Miden (hash-based proofs, content off chain). Neither has both.

## 3. Trusted-hardware confidentiality

**How it works.** Validators run contract execution inside an enclave. State is encrypted under keys
that exist only inside enclaves; a new node proves by remote attestation that it runs the right code
and receives the keys. Performance is near native and contracts are ordinary code.

- **Secret Network.** SGX. A network-wide "consensus seed" derives the keys for transaction inputs
  and for the state database, and is replicated to every registered node as a sealed file [SEARCH
  excerpt of `sgx.fail/files/sgx.fail.pdf`]. In 2022 researchers used the ÆPIC leak to extract that
  seed from a mainnet-eligible machine, which opens every transaction since genesis ["SoK: SGX.Fail",
  van Schaik et al., IEEE S&P 2024: SEARCH excerpt only; details RECALL].
- **Oasis Sapphire.** SGX-based confidential EVM with a separate key-manager committee; only nodes
  elected to the confidential compute committee get keys, and keys are refreshed [SEARCH excerpts of
  oasis.net posts]. Oasis reports "zero impact" from the 2025 attacks [SEARCH excerpt]; I did not
  read its argument in full.
- **Phala.** SGX workers with a master key held by "gatekeepers".

**The 2024–2026 attacks, each with its paper.** Local copies are in `~/paperbin/`; I read
abstracts and, for WireTap, §7.

| Attack | Paper | Target | What it gets |
|---|---|---|---|
| CacheWarp | Zhang et al., USENIX Security 2024 (`cachewarp-sev-snp-usenix2024.pdf`) [RECALL for content] | AMD SEV-ES/SNP | software fault injection into guest memory |
| TDXdown, Heckler, WeSee | CCS 2024 / USENIX Sec 2024 / S&P 2024 [RECALL, not opened] | Intel TDX, SEV-SNP | single-stepping and interrupt injection |
| BadRAM | De Meulemeester et al., S&P 2025 [RECALL, not opened] | SEV-SNP | memory aliasing by rewriting the DIMM's SPD chip |
| WireTap | CCS 2025 (`wiretap-ddr4-interposer-sgx-attestation-key-ccs2025.pdf`) [READ abstract, §1, §7.4] | server SGX on DDR4 | attestation key extracted from "a machine in fully trusted status" with a cheap bus interposer; deterministic memory encryption is the root cause |
| Battering RAM | S&P 2026 (`battering-ram-interposer-sgx-sevsnp-sp2026.pdf`) [READ abstract] | Scalable SGX, SEV-SNP | a "<$50" interposer bypasses boot-time alias checks; plaintext read/write; SGX provisioning key |
| TEE.fail | S&P 2026 (`teefail-ddr5-interposer-breaks-tdx-sevsnp-nvidia-cc-sp2026.pdf`) [READ abstract, §1] | TDX and SEV-SNP on DDR5, and Nvidia confidential computing through them | attestation keys; demonstrated against BuilderNet, Phala's TDX use and Secret |
| TDXRay | S&P 2026 (`2026-tdxray-...-sp26.pdf`) [READ abstract] | Intel TDX | cache-line-granular memory access traces from the host; recovers AES keys and LLM prompts |
| StaLeUS | USENIX Security 2026 (`2026-schlueter-staleus-...pdf`) [READ abstract] | SEV-SNP | a malicious hypervisor makes the security processor cache-incoherent; arbitrary read and write in an attested VM |

- **Against chains specifically.** WireTap's authors ran end-to-end attacks on Phala and Secret
  ($79M and $55M market caps at the time) and forged storage proofs on Crust. For Secret, having
  forged an attestation they registered a node, obtained the consensus seeds, and "were able to
  directly decrypt any transactions on secret's test network" [READ WireTap §1 and §7.4].
- **How the chains responded.**
  - Secret (30 September 2025): suspended registration of new nodes, introduced an allowlist of known
    nodes, and rotated the network seed; next, admit new nodes by governance vote or if hosted on
    Azure. "This is not a Secret Network vulnerability, but an Intel SGX vulnerability"; Intel's
    position is that physical attacks are "outside the scope of the boundary of protection" [READ
    `dl/secret-sgx-resp.txt`]. Seed rotation protects future state; whatever a past extractor
    recorded stays open. [INFERRED]
  - Phala: "shutting down SGX usage across Phala and migrating to Intel TDX and NVIDIA Confidential
    Computing" [SEARCH excerpt of phala.com]. TEE.fail then covered TDX on DDR5.
  - The common end state is a permissioned or cloud-hosted operator set: the hardware only resists
    an adversary who cannot touch the machine. [INFERRED]
- **Cost / buys / strongest version.** Near-native speed and full generality. One enclave break
  reveals all state the key covers, retroactively, and leaves no evidence. The strongest version uses
  TEEs only as a second layer under a cryptographic threshold (Zama runs its key shares inside AWS
  Nitro enclaves "adding a layer of defense in depth" [READ `dl/zama-litepaper.txt`]).
- **Post-quantum.** Attestation chains are elliptic-curve signatures [RECALL]; L16 §0.2 records
  browsers dropping P-256 authorities by March 2027. The question is secondary to the physical one.

## 4. FHE and MPC based confidentiality

**How it works.** State is ciphertext under a public key whose secret key is shared among a
committee. Anyone can compute on ciphertexts (FHE), or the committee computes on shares (MPC). A
value is revealed only when the committee runs a threshold decryption.

- **Zama's protocol and fhEVM (mainnet on Ethereum per its litepaper).** The host chain does no FHE:
  a contract call produces "a pointer to the result and emits an event to notify a network of
  coprocessors, who do the actual FHE computation". An access-control contract on the host chain
  "keeps track of who can decrypt what"; "all decryption requests are publicly visible". Operators:
  13 key-management nodes and 5 coprocessors; "13 nodes with a 2/3 majority rule for all our MPC
  protocols"; the MPC software must run in AWS Nitro enclaves. Throughput: "over 20 transactions per
  second on CPU", with 500–1,000 per chain "expected" on GPUs by end of 2026 and an ASIC further
  out. Any operator can pause the protocol or blacklist "spammers and sanctioned addresses"
  [READ `dl/zama-litepaper.txt`, sentences extracted by keyword; not the whole paper].
  - *What is hidden:* the values (amounts, balances, bids, encrypted state).
  - *What is not:* addresses, which contract and function, which ciphertext handles are combined,
    who is granted decryption, when a decryption is requested, and any value that is publicly
    decrypted. A program cannot branch on an encrypted value without decrypting it. [INFERRED from
    the handle-and-ACL design]
  - *Who holds the key:* 9 of 13 nodes can decrypt anything [SEARCH excerpt of docs.zama.org KMS
    page: "e.g., 9 out of 13"]. Collusion leaves no trace on chain. [INFERRED]
- **Threshold decryption research.** Tulva (to appear at S&P 2027) gives asynchronous threshold
  decryption for "virtually any base FHE scheme": for a 16-of-512 threshold, 0.5 s of public
  per-ciphertext preprocessing, 3.7 ms per partial decryption and 0.5 ms to combine, under LWE with
  security against partial decryption queries [READ abstract and §1 of
  `~/paperbin/2026-tulva-practical-asynchronous-threshold-fhe-2610.20521.txt`]. Committees
  of hundreds are therefore feasible on the decryption side.
- **Fhenix.** A coprocessor with a "threshold decryption network": party members hold Shamir shares,
  each "independently verifies every decryption request" against the access list, a coordinator
  routes messages and is not trusted for secrecy [SEARCH excerpt of fhenix.io litepaper §5; "in the
  target architecture"].
- **Inco.** Its live product, Inco Lightning (Base mainnet since 15 June 2026), is TEE-based, not
  FHE [SEARCH]. It belongs in section 3.
- **Arcium.** MPC network attached to Solana; its main protocol targets a dishonest majority (privacy
  holds if one node is honest; any node can abort) [SEARCH excerpt of arcium.com research page]. Its
  roadmap targeted confidential transfers on Solana mainnet for Q3 2026; I did not confirm.
- **Partisia.** Secret state is "not kept on the [chain]. It is held by an MPC Group off-chain", a
  small random subset of a vetted, staked node pool [SEARCH excerpt of partisiafoundation.com].
- **Nillion.** Has repositioned as a "Blind Computer" of storage, confidential-VM and AI services
  [SEARCH]. Not a ledger design any more.
- **What goes wrong in practice (dark pools as the test case).** A 2026 analysis of Renegade shows
  that MPC with abort gives correctness but not fairness ("a party may learn the match result and
  abort without penalty"), that order discovery leaks intent before the MPC starts, and that
  repeated selective aborts reconstruct a counterparty's order history [READ abstract of
  `~/paperbin/2026-privacy-gaps-renegade-decentralized-dark-pool-2609.27100.txt`]. A
  systematisation of 22 order-matching protocols concludes that "protecting selected order
  attributes or individual phases does not necessarily prevent leakage elsewhere in the lifecycle"
  [READ abstract of `2026-sok-privacy-preserving-order-matching-2610.12535.txt`]. Not read:
  `2025-indifferential-privacy-dark-pools-2502.13415.pdf`.
- **Cost / buys / pain / strongest version.** Buys shared encrypted state that many users can update,
  which the proof-based family cannot do. Costs a committee whose threshold can read everything,
  a compute overhead of several orders of magnitude [RECALL] (hence coprocessors), and public
  access patterns. Pain so far is
  performance and the use of TEEs to shore up share secrecy, not incidents that I found. Strongest
  version: lattice FHE with an asynchronous threshold decryption like Tulva over a large committee,
  plus proofs of correct evaluation (local papers on verifiable FHE exist and were not read).
- **Post-quantum.** "Zama's FHE and MPC technologies are already resistant to quantum computers.
  However, the ZKPoK is not"; host-chain signatures are not either [READ `dl/zama-litepaper.txt`].
  The December 2026 announcements are said not to touch NIST's lattice standards [READ L16 §0.2];
  FHE parameters are not NIST standards, and
  `~/paperbin/2026-deshpande-szefer-if-lattices-weaken-fhe-engineering-2026-3242.pdf` is
  on that question (not read).

## 5. Confidential transfers bolted onto transparent chains

**How it works.** Accounts stay public. Each balance is an additively homomorphic ElGamal
ciphertext; a transfer carries ciphertexts of the amount under the sender's, receiver's and
optionally an auditor's key, with sigma proofs that they agree and range proofs that nothing is
negative [RECALL: Zether; Solana and Aptos use "twisted" ElGamal over Curve25519/Ristretto].

- **Solana (Token-2022 confidential transfers).** Two soundness bugs in the native ZK ElGamal proof
  program in 2025. The second was reported on 10 June 2025 by a zkSecurity researcher with a proof of
  concept (a prover-chosen challenge in a sigma OR-proof); "given that this is the second ZK ElGamal
  issue reported", engineers disabled confidential transfers in Token-2022 "until more auditing
  could be done" [SEARCH excerpts of solana.com post-mortems of 2 May and 25 June 2025 and of
  zkSecurity's write-up; my fetch of the post-mortem pages returned no text]. Re-enablement was
  tracked in `solana-program/token-2022` issue 657: target January 2026; proof program on testnet
  and devnet by April 2026; "this is live on mainnet" on 29 June 2026; issue closed 3 September 2026
  [READ the issue body and last six comments via the GitHub API]. So the feature was off for about a
  year.
- **Aptos (AIP-143, confidential APT).** Opt-in; "sender and recipient addresses remain visible,
  while amounts and balances are hidden"; auditors are supported but "no auditor is assigned at
  launch" [READ SEARCH excerpt of the AIP text]. Reported live on mainnet in 2026 [SEARCH].
- **Ethereum.** As of December 2026 there is no enshrined shielded transfer. The published roadmap
  is at the wallet and application layer (a reference privacy wallet, stealth addresses, privacy
  pools) [SEARCH excerpts of ethereum.org roadmap pages]. I did not find an EIP for protocol-level
  confidential transfers; this item is thin.
- **Stablecoin chains.** Tempo's "Zones" are live: a zone is a private execution environment run by
  one operator who "has visibility into all balances and transactions and controls transaction
  ordering", proves correct execution to the main chain with "a TEE proof", and cannot spend
  unauthorised funds; "strict onchain enforcement of this proof for every withdrawal is planned"
  [READ `dl/tempo-zones.txt`]. That is need-to-know with a trusted operator (section 6), not
  cryptographic privacy. Circle's Arc lists opt-in confidentiality with view keys as roadmap; Plasma
  says confidential payments are in development [SEARCH].
- **Cost / buys / pain.** A few hundred bytes to a few kB of proofs per transfer and no new state
  model. Buys amount privacy only; the payment graph is intact, which is the larger leak for most
  users. Pain: the Solana disablement. An MPC variant exists (`eprint-2026-850-merces-...pdf`, local,
  not read).
- **Post-quantum.** Worst of the six families: ElGamal ciphertexts are computationally hiding, so a
  discrete-log break opens every balance and amount ever recorded, and the proofs become forgeable
  (section 8). No lattice version is deployed; one 2026 paper proposes a lattice-encrypted
  multi-asset token [SEARCH: arXiv 2611.34417, title only].

## 6. Need-to-know ledgers: privacy by not replicating data

**How it works.** The shared infrastructure orders, timestamps or countersigns items it cannot read.
The content goes only to the parties with a stake in it, who validate it themselves. Cost falls
because validators neither store nor execute most data.

### 6.1 Canton (as of 2026-12)

- **Mechanism.** A transaction is a tree of actions. The submitter's node computes the "informees"
  of each action (signatories, observers, actors), splits the tree into views, and encrypts each
  view to the nodes hosting its informees. "Non-informees learn nothing about the action: not the
  payload, not the parties, not even that the action exists." Views are bound by a Merkle root hash
  so that "every confirming participant can verify that the view it received belongs to the same
  transaction" [READ `dl/canton-lifecycle.txt`, sentences on views, encryption and delivery].
- **The synchroniser.** A sequencer gives a total order and delivers "each message to its designated
  recipients only"; a mediator collects confirmations and issues the verdict (two-phase commit).
  "The synchronizer cannot access the symmetric session key, and, consequently, cannot decrypt the
  views"; it "persists the encrypted views for a limited period". The mediator receives "informee
  messages" that "list the informees and the confirmation policy for each view" [READ same]. On the
  public Canton Network the "Global Synchronizer" is run by "super validators", each operating a
  sequencer and a BFT orderer [READ SEARCH excerpt of docs.canton.network super-validator page].
- **What the synchroniser learns** [INFERRED from the above]: which nodes are recipients of each
  transaction, sizes and timing (sequencer); which parties are informees of which view and who must
  confirm (mediator). Not the content.
- **What integrity guarantee remains.** Each confirming node checks its own views for "conformance,
  authorization, consistency, or time-bounds" and that the contracts it knows are still active;
  "this check is what prevents double-spends within a single synchronizer" [READ same]. Nobody
  checks a view they are not an informee of. So a holder's assurance about an asset is the
  signatories' honesty (for a token, its issuer or registrar), not a global validity rule; there is
  no public supply audit. [INFERRED]
- **Post-quantum.** Keys and view encryption are elliptic-curve (Curve25519, P-256) [SEARCH excerpt
  of a third-party advisory]; the vendor has a plan for post-quantum signing and encryption [SEARCH,
  second-hand]. Because ciphertexts reach only the recipients and the sequencer, harvest-now-
  decrypt-later is a risk from the synchroniser's operators, not from the public. [INFERRED]

### 6.2 FastPay, Zef, Linera

Covered in `~/dev/pqois/docs/prior-art/D2-lit-consensus-free-async-exec.md` §2.7 and its
privacy summary: Zef adds opaque, unlinkable coins to FastPay accounts using commitments, zero-
knowledge proofs and Coconut threshold credentials; anonymous payments run at about 50 per second
against 20,000 for plain transfers; a spend still "reveals that a coin is spent from" an account
[READ D2 §2.7; I additionally confirmed the Coconut and Bulletproofs dependence in
`~/paperbin/2022-baudet-sonnino-kelkar-danezis-zef-...-2201.05671.txt` lines 25–78].
Two additions:

- Zef's privacy machinery is pairing-based (Coconut) and discrete-log (Bulletproofs). The
  account-and-certificate structure is not; the anonymous coins would need a post-quantum blind or
  threshold credential, which L24 §0.4 records as missing at committee sizes near 100. [INFERRED +
  READ L24 §0.4]
- **Linera has ceased operations.** "We're very sad to share that Linera has ceased operations.
  This comes down to funding" [SEARCH excerpt of linera.io itself, 2026; date not established].
  D2 describes Linera's microchains from its documentation as a live design; the design stands, the
  company does not. Microchains are partial replication for scale, not for privacy: validators see
  every microchain's content. [RECALL]

### 6.3 Client-side validation with recursive proofs

- **Compact Shielded CSV** (Ilie, Lee, Stewart, Zhu, Jones, Knottenbelt, arXiv 2609.32015, September
  2026) [READ §1–4 of `~/paperbin/2026-ilie-lee-stewart-compact-shielded-csv-post-quantum-
  private-2609.32015.txt`; the Lean appendix not read].
  - The chain is only an ordered log of blobs. A blob is a transaction commitment `t` and, per coin
    spent, a nullifier `n = H(sk, cid)` and a "degriefer" `dg = H(n, sk, t)`: 3 hashes (96 bytes)
    for one input, 2N+1 for N. "No proof and no signature is validated" by consensus; the only
    consensus work is recording, for each blob, the list of earlier blobs that share a nullifier.
  - Validity travels with the coin: the sender hands the recipient a recursive (proof-carrying-data)
    proof that the coin descends from coinbases through valid, non-double-spent transactions. The
    degriefer replaces the on-chain signature: an observer who copies a nullifier into a competing
    blob cannot compute the matching degriefer, and the owner proves that off chain.
  - "Any quantum-resistant proof system, e.g. a hash-based recursive one, can instantiate it."
    Keys are `pk = H(sk)`.
  - What it leaks: the number of inputs per blob, timing, the fee path to the miner; and, on its
    optional fast path, the transaction's location and shape to the receiver.
  - Costs and gaps the authors state: nodes keep an index of every nullifier ever, which cannot be
    pruned; a light client trusts a node for completeness of conflict lists unless headers commit to
    a nullifier tree; miners are held honest only by forfeiting their own coinbase if a block
    contains an unprovable blob; and "proof-of-delivery" (the receiver denying receipt of the
    off-chain proof) is "potentially serious, and ... we have no good solution to it".
  - Evidence: safety and liveness theorems in Lean 4 over an abstraction in which "the privacy or
    succinctness aspects of the proofs are lost"; no implementation, no proving times, no proof
    sizes.
- Its predecessor Shielded CSV (Nick, Eagen, Linus, 2024) posts about 64 bytes per transaction but
  needs an aggregatable Schnorr signature, with "the post-quantum version ... unclear" [READ the
  Compact paper's §1.2 description; original not opened].
- Miden's private accounts and Aztec's "offchain note delivery" (section 2) are the same idea inside
  larger systems.

### 6.4 Holochain

Each agent keeps its own signed hash chain; entries marked private stay on the author's device and
only their headers are published; public data is validated by the peers whose addresses are near it
in a distributed hash table, who issue warrants against invalid data [RECALL; SEARCH excerpt of
developer.holochain.org confirms the per-operation validation by storage authorities]. There is no
global ordering and no global validity check. I covered this thinly and found no 2026 measurements.

### 6.5 Cost, benefit, pain, strongest version

- **Cost.** Lower than a transparent chain: 96 bytes per payment (6.3), or one encrypted view per
  stakeholder (6.1). The cost moves to the parties: they must be online or have a hosted node, store
  their own data, and deliver proofs or views to each other.
- **What it buys.** Content privacy from validators and the public by construction, including
  contract code and state, and less work for validators.
- **What integrity remains.** One of three, in decreasing strength: (i) a recursive proof the
  recipient verifies, which gives the same validity as a public chain to anyone who holds the coin
  (6.3, Miden); (ii) validation by the stakeholders named in the contract (Canton); (iii) trust in
  an operator, perhaps backed by a TEE (Tempo Zones). Under (ii) and (iii) there is no global
  no-inflation statement. [INFERRED]
- **Pain.** Canton: none found as incidents; the cost shows as centralisation in a small super-
  validator group and reliance on issuers. CSV: no deployment to observe. Data availability is the
  recurring problem: if the holder loses its data or the sender never delivers, the asset is gone.
- **Strongest version.** Compact Shielded CSV's shape with a real hash-based recursive prover, a
  nullifier tree in headers, and a delivery layer (L24's private-read design is one candidate).

## 7. Hides / leaks records

One row per system, as deployed in December 2026 unless marked. "H" = hidden from everyone but the
parties; "P" = public. Cells are [INFERRED] from the sources cited in sections 1–6 unless tagged;
where I am relying on memory of a design the cell says (R). "Sync server" means the RPC, indexer or
light-wallet server a typical wallet uses.

| System | Amounts | Sender / receiver | Asset type; contract code; contract state | Fact of transacting; timing; fee | What a full node sees | What a sync server learns | Entry / exit; viewing keys and compliance hooks |
|---|---|---|---|---|---|---|---|
| Zcash Ironwood/Orchard | H | H / H | one asset (ZEC); no contracts | a transaction exists, its action count, time; fee P | commitments, nullifiers, ciphertexts, proof, per-pool value balance | IP, when the wallet is online, which blocks and which full transactions it fetches; not which notes are its own while it trial-decrypts compact blocks locally (R) | shielding and unshielding amounts and transparent addresses are P; incoming and full viewing keys per account; payment disclosure (R) |
| Zcash transparent incl. NU8 hash-signed outputs | P | P / P | — | all P | everything | addresses queried | n/a; "using one is itself identifying" while few do [READ ZIP 273] |
| Monero (ring size 16) | H | one of 16 per input, effective about 4 [SEARCH OSPEAD] / H (stealth address) | one asset; none | exists, input and output counts, ring members, time; fee P | rings, key images, commitments | a remote node sees IP and which outputs the wallet asks decoys for (R) | no transparent pool; exchange deposits and withdrawals are the boundary; view key reveals incoming only (R) |
| Monero with FCMP++ (not live) | H | whole-chain set / H | same | same minus ring members | key images, commitments, proof | as above | as above; Carrot adds view-balance keys (R) |
| Penumbra | H, except swap inputs: pair and amount P [READ L16 §5] | H / H | H (multi-asset); none; DEX reserves P | exists, action types, time; fee P | per-block batch totals per pair | view service runs locally in the reference client (R) | IBC in/out P; viewing keys (R) |
| Namada MASP | H | H / H | H; none | exists, time; fee P unless paid from the pool (R) | commitments, nullifiers | indexer served balances (and served them stale in June 2026) [SEARCH] | every IBC transfer in or out is P on both chains |
| Iron Fish (support ended 2026-10) | H | H / H | H (custom assets); none | exists | as Sapling | — | bridge exits were where the exploit surfaced [SEARCH] |
| Firo Spark | H | H / H | H planned (Spark Assets) | exists; fee P (R) | — | — | transparent base layer; mint and spend P at the boundary (R) |
| Mimblewimble (Grin, Beam, Litecoin extension block) | H | no addresses; graph visible to a node watching pre-aggregation (R) | one asset | exists; kernel count P | kernels, commitments | — | Litecoin peg-in and peg-out amounts and addresses P [SEARCH CAAW 2026] |
| Tornado Cash | P by denomination | deposit address P, withdrawal address P, link H | which pool P | both transactions P; gas payer P unless a relayer is used | all of the host chain | the host chain's RPC sees the address and IP; the withdrawal proof needs the full deposit list | deposit and withdrawal are the whole protocol; anonymity set = unspent deposits of that denomination; no viewing keys (R) |
| Railgun | H inside; P at shield and unshield | H inside | token type P at boundary, H inside; calls out to DeFi are P | boundary transactions P; internal transfers appear as contract calls by a relayer | host chain | host RPC; a relayer learns the fee token | deposit screening; a blocked deposit can only return to origin [SEARCH]; viewing keys (R) |
| Privacy Pools | as Tornado | link H within the chosen association set | — | as Tornado | host chain | the association-set provider sees every deposit and decides its set | withdrawal reveals which association set is used, which can shrink the anonymity set [READ paper, association-set passages only] |
| Aztec | H in private functions | H / H in private functions | code of private functions H (R); public functions and their state P; private state H | a transaction exists and whether it enqueued public calls; fee payer or fee contract P | proof, commitments, nullifiers, encrypted logs, public calls | a node the wallet queries for notes and membership paths learns which leaves it asks for unless it syncs everything (R) | L1 bridge deposits and withdrawals P; app-defined viewing; note delivery is app-chosen, can be off chain [READ] |
| Aleo | H for private records | H for record owners; caller of public functions P | program and function called P (R); mapping state P; records H | exists; fee may be private or public (R) | proofs, record ciphertexts, mapping updates | a wallet scanning through a hosted service gives it the view key (R) | issuer-level compliance in the stablecoins [SEARCH]; view keys per account |
| Miden | H in private accounts and notes | account ID P for public accounts; private accounts show a commitment only | code and state of private accounts H; public accounts P | a state-commitment update exists | commitments, nullifiers, proofs | a delegated prover learns the transaction and can recover the signer's public key [READ]; the note transport layer sees encrypted notes | bridge P; guardians co-sign and acknowledge [READ] |
| Midnight | H for shielded tokens | H / H for shielded | contract code P, public state P, private state local (R) | exists | proofs and public state changes | — | federated operators; "rational privacy" disclosure features (R) |
| Mina zkApps | P | P | code hash P; on-chain state P; private inputs H | all P | account updates | — | none |
| Secret, Oasis Sapphire, Phala | H from the public; visible to any party that breaks one enclave holding the keys | addresses P (R) | code P; state H from the public | all P | ciphertext | RPC nodes run enclaves and see queries inside them | viewing keys or permits per contract; past state opens retroactively on key extraction [READ WireTap §7.4] |
| Zama fhEVM, Fhenix | H | P / P | code P; encrypted state H; which handles are combined P | all P; decryption requests P [READ] | handles (pointers) | coprocessors hold the ciphertexts; the key committee sees decryption requests | access-control list is on chain; any operator can blacklist addresses [READ]; a threshold can decrypt anything |
| Arcium, Partisia (MPC) | H | P on the host chain | code P; secret state held as shares | job submission P | — | the MPC group holds the state | group collusion threshold |
| Solana, Aptos confidential transfers | H | P / P | token P | all P | ElGamal ciphertexts and proofs | balances P as ciphertext | optional auditor key decrypts amounts [READ AIP-143 excerpt]; deposits to and withdrawals from the confidential balance are P amounts (R) |
| Tempo Zones | H from the public | H from the public | — | deposits and withdrawals through the portal P | the zone operator sees everything [READ] | the operator | portal contract; operator is the compliance point |
| Canton | H from non-informees | H from non-informees | code and state H from non-informees | sequencer sees recipients, size, time; mediator sees informees | only the views a node is an informee of | a hosting node sees everything of the parties it hosts | no boundary on a single synchroniser; observers and regulators are added as informees by the contract |
| Zef | H | account P ("reveals that a coin is spent from" it) / H | — | account activity P | account sequence, coin commitments | — | coins are minted from and redeemed to public balances |
| Compact Shielded CSV (paper) | H | H / H | — | a blob with k nullifiers exists; fee path to miner | 2k+1 hashes | a node asked for conflict lists learns which nullifiers the wallet cares about | coinbase only; no viewing keys specified |

Two patterns in the table. [INFERRED]

- The boundary dominates. Every pool with an optional entrance publishes amount, address and time at
  entry and exit, and published de-anonymisation results (Zcash 2018, Tornado heuristics, Litecoin
  2026) are boundary analyses. Only "everything is inside" systems (Monero; a chain whose only cell
  kind is shielded) avoid it.
- The sync server is the least-studied leak. Proof-based systems make the wallet find its notes
  and its Merkle paths, and almost every deployed wallet asks a server. Tachyon's oblivious sync and
  L24's private reads are the two serious answers.

## 8. Post-quantum status

Three questions, kept apart.

### 8.1 (a) Soundness and forgery: can a quantum adversary counterfeit or steal?

For every elliptic-curve system above, yes, completely, and with a single discrete logarithm.
Zcash's analysis is the reference [READ `dl/zip-2005.md`, "Effects of discrete-logarithm-breaking
attacks before the switch to the Recovery Protocol"]:

- "Note and value commitments in the Orchard[ZSA] and Sapling protocols are Pedersen-style and lose
  binding; the proof systems ... (Halo 2 over Vesta in Orchard[ZSA], Groth16 over BLS12-381 in
  Sapling or Sprout) lose soundness; and the RedDSA binding and spend authorization signatures ...
  can be forged."
- Consequences listed: balance broken in any pool by forging proofs or commitment openings; theft by
  "forging alternative note witnesses for any commitment on chain"; denial of spending by roadblock
  or Faerie Gold attacks. "One logarithm on BLS12-381 suffices for attacks against Sprout and
  Sapling, and one on Pallas/Vesta for ... Orchard and Ironwood."
- Replacing only the proof system is not enough: the commitments "are not post-quantum binding", so
  even with a post-quantum proof and a rebuilt tree an adversary could "forge and spend notes that
  are not actually in the commitment tree" [READ same, Motivation].
- Undetectability: "If a balance violation occurred in any pool before its protocol was switched
  off, it would not necessarily be detected. The only constraint on such attacks is the ZIP 209
  turnstile."

By component, for the rest of the survey [INFERRED from the primitives named in sections 1–6]:

| Component | Used by | Forgery under a discrete-log or pairing break |
|---|---|---|
| Pedersen / Sinsemilla commitments | Zcash Sapling, Orchard; Monero; Mimblewimble; Penumbra; Namada | binding lost: counterfeit value |
| Pairing SNARKs (Groth16, PLONK-KZG, Varuna, CHONK) | Sapling, Tornado, Railgun, Privacy Pools, Penumbra, Namada, Aleo, Aztec, Midnight, Dusk | soundness lost |
| Inner-product arguments (Halo 2, Bulletproofs, curve trees, Kimchi) | Orchard, Monero, FCMP++, Mina, Zef | soundness lost |
| ElGamal balances with sigma proofs | Solana, Aptos | soundness lost |
| Elliptic-curve spend keys, key images, nullifier keys | all of the above | theft; in Monero a key image can be computed for any output whose key is solved (R) |
| Coconut credentials | Zef | credential forgery: counterfeit coins |
| Hash-based STARKs | Miden; Neptune Cash (R) | sound, in the random-oracle model |
| Lattice FHE with threshold decryption | Zama, Fhenix | encryption sound; input proofs (ZKPoK) forgeable [READ Zama] |
| TEE attestation | Secret, Oasis, Phala | elliptic-curve quote signatures forgeable (R) |
| Stakeholder validation | Canton | signatures forgeable; no proof system to break |

### 8.2 (b) Retroactive confidentiality: can recorded data be opened later?

This is the question that cannot be fixed afterwards.

- **Perfectly hiding commitments and zero-knowledge proofs do not open.** "Due to the zero-knowledge
  property, Groth16 and Halo 2 proofs do not leak further information relevant to Privacy when
  addresses are unknown. The same is true of Sapling or Orchard[ZSA] spend authentication
  signatures, due to key rerandomization" [READ ZIP 2005]. Pedersen commitments are perfectly
  hiding, so a commitment alone never reveals the amount. [RECALL, standard]
- **Elliptic-curve note encryption does open, for known addresses.** "The note encryption for
  Ironwood, Orchard, Sapling, and Sprout pools is subject to 'Harvest Now, Decrypt Later' attacks:
  ... a discrete-logarithm-breaking attack can be attempted as long as an adversary has both the
  ciphertext (which is published on the block chain) and the receiver address" [READ ZIP 2005].
  Privacy is retained "against post-quantum adversaries without knowledge of the notes' addresses"
  [READ ZIP 2005 Motivation]. Aztec states the stronger attack: the ephemeral public keys on the
  bulletin board can all be solved, then combined "with a list of all known users' viewing public
  keys to effectively derive all decryption keys on the network" [READ `dl/aztec-pq.txt`].
- **Three classical mitigations that deployed systems use** [READ `dl/aztec-pq.txt`]: do not publish
  public keys (addresses are hashes of keys); a fresh key per transaction; do not post the ephemeral
  key or the ciphertext on chain at all (off-chain delivery). Aztec also names "harvest now; link
  later": a nullifier derived from an elliptic-curve key lets a later adversary link notes to
  nullifiers and rebuild the graph, which "hashing the nullifier public key resolves".
- **Computationally hiding encryption of amounts opens entirely.** ElGamal balances (Solana, Aptos),
  the designed-but-unshipped Penumbra flow encryption, and Canton's view encryption (to the
  synchroniser's operators) are in this class. [INFERRED]
- **Monero.** Amounts are also encrypted to the recipient with a key from an elliptic-curve
  exchange, and the true spend in every ring is identifiable by solving output keys and matching
  key images; the roadmap's own description of FCMP++ and Carrot is "fully classical protocols (with
  some improvements to forward secrecy)", with post-quantum privacy deferred to Jamtis [READ
  research-lab issue 167 for the quoted part; the rest RECALL].
- **TEEs.** One extracted key opens all state it ever covered (section 3).
- **FHE.** Ciphertexts are lattice-based; retroactive opening needs the committee threshold or a
  lattice break.
- **Hash commitments** (Compact Shielded CSV, Sprout's SHA-256 notes, Miden) are computationally
  hiding under a hash assumption only. With nothing else on chain there is nothing to harvest.

### 8.3 (c) Replacements and what they cost

| Component | Post-quantum replacement | Cost, with source |
|---|---|---|
| Note commitment, nullifier, tree | hash functions | none in bytes. Zcash's retrofit keeps the curve commitment and adds a hash derivation of its randomness; the Recovery circuit's "expensive parts ... are the 7 BLAKE2b compressions" [READ ZIP 2005 Cost] |
| Spend authorisation | hash-based signature proved inside the transaction proof, so it never goes on chain (tevador's sketch); or `pk = H(sk)` with knowledge of `sk` proved (Compact Shielded CSV) | proving cost only [READ issue 167; CSV §2.2]. As a bare on-chain signature: 7,812 bytes (Zcash's Bonsai) [READ ZIP 274]; Falcon-512 at Miden is lattice-based, about 0.7 kB (R) |
| Validity proof | hash-based STARK per transaction | "transaction sizes on the P2P layer are hundreds of KB" [READ issue 167]. Folded per block: one 426 kB proof verified in 15 ms for 1,248 transactions, sender proving 1.4 s on sixteen cores, aggregator 99 s on one GPU (ANNULAR, the authors' own measurement, with isogeny primitives) [READ abstract and Table 1 of ePrint 2026/2596, `~/archive/IACR-eprint-mirror/2026/2596.pdf`] |
| Validity proof, lattice route | ring confidential transactions over module lattices | MatRiCT about 110 kB for 2-in-2-out with a ring of ten, verified in about 23 ms [SEARCH excerpt of arXiv 2512.13333]; MatRiCT+ 47 kB proof only, sender 100–261 ms [READ ePrint 2026/2596 Table 1, citing the original]. Ring-style, so anonymity sets are small |
| Validity proof, removed from the chain | client-side validation | 96 bytes per single-input payment on chain; proof size and time unmeasured [READ CSV abstract, §2.4] |
| Note delivery (key agreement) | ML-KEM in the transaction | about 1.1 kB ciphertext per output at the 768 level, and addresses of about 1.2 kB (R: FIPS 203 sizes) against 32 bytes today |
| Note delivery | isogeny non-interactive key exchange (MIKE, October 2026) | 80-byte public keys, 4.9 ms per shared secret natively; circuit cost unknown; days to months of scrutiny [READ `dl/aztec-pq.txt`]. tevador hybridises it with X448 and calls it "relatively recent" [READ issue 167] |
| Note delivery | off chain or through a private-read layer | no bytes on chain and nothing to harvest; costs availability and a delivery protocol (CSV's proof-of-delivery problem; L24 §5.4 for private reads) |
| Amount homomorphism (ElGamal) | lattice encryption, or no homomorphism (prove balance inside the proof) | no deployed lattice version found |
| Threshold decryption | lattice threshold FHE | Tulva: 3.7 ms per share at 16-of-512 [READ abstract] |

**The post-quantum private payment proposals I found**, with how much of each I read:

- *Zcash.* Recoverability (ZIP 2005, live): makes Ironwood funds spendable after a switch-off, by a
  statement in a future proof system, "no particular choice ... assumed"; privacy explicitly out of
  scope; the critical exposure is "the window between the activation height of this ZIP and the
  switch". Tachyon's payment-layer candidate with post-quantum key exchange and private retrieval
  [READ roadmap page]. A post-quantum shielded pool is announced as future work in ZIP 280.
- *Monero.* tevador's sketch (above). No lattices, no trusted setup, full-chain set, hash-based
  soundness; costs hundreds of kB per transaction in the mempool and loses subaddresses.
- *Compact Shielded CSV.* Section 6.3. The most radical: consensus verifies nothing.
- *ANNULAR* (ePrint 2026/2596): a Sapling-shaped pool with isogeny signatures and key exchange and a
  folded STARK; "the constraints of the leaf circuit are proven in Lean 4 ..., while the soundness of
  the STARK itself rests on a paper argument" [READ abstract and Table 1 only].
- *Neptune Cash*: a live proof-of-work chain with STARK-proved private transactions and "mutator
  sets" in place of a nullifier set; ANNULAR's table gives "about 185 s per batch (the composer)" for
  its prover and no size [READ that table; Neptune's own documents not opened].
- *Lattice ring confidential transactions*: MatRiCT, MatRiCT+ (figures above); a 2026 proposal for
  institutional ledgers, arXiv 2603.05005 [SEARCH, abstract excerpt].
- *Miden and Aztec*: migrations of running systems (sections 2.1, 2.3).

What the proposals agree on. [INFERRED]
- Hash-based proofs with recursion or folding, with the per-transaction proof kept off the chain or
  folded per block. Nobody proposes posting a raw post-quantum proof per transaction.
- The unsolved piece is note delivery, not validity. Two designs (ANNULAR, tevador's sketch) adopt
  the same isogeny key exchange published on 6 October 2026, and Aztec's post weighs it, because a
  KEM ciphertext per output is the largest remaining item; Compact Shielded CSV, Miden and Aztec's
  own default move delivery off chain.
- Every migration needs a turnstile, and the old pool's privacy does not migrate.

## 9. Adoption, performance, and who shut down

- **Usage shares.** Zcash: 28.7% of supply shielded, 90% of that in the five-month-old Ironwood pool
  (21 December 2026) [SEARCH]. Monero: private by default. Railgun: $85.7M locked [SEARCH]. Privacy
  Pools: thousands of ETH [SEARCH]. Litecoin's extension block: thousands of outputs a month
  [SEARCH]. Namada: a few hundred dollars after the drain [SEARCH]. Aleo, Midnight: issuer and
  partner driven; Midnight passed a million transactions in October 2026 [SEARCH].
- **Throughput as measured or stated.** Zcash 25-second blocks since NU7 [READ spec]. Aztec about
  6-second blocks, 2.5 s client proving [READ]. Zama "over 20 transactions per second on CPU"
  [READ]. Zef 50 anonymous payments per second against 20,000 plain [READ D2]. ANNULAR 1,248
  transactions folded in 99 s on one GPU [READ abstract]. I found no measured sustained throughput
  for any shielded L1 above tens per second.
- **Shut down, abandoned or pivoted, 2024–2026.**
  - Penumbra Labs: wound down, 2025 [SEARCH excerpt of its site].
  - Iron Fish: team to Base (March 2025), maintenance mode (April 2026), all support ended after an
    exploited inflation bug (October 2026) [SEARCH].
  - Namada: pool drained (June 2026), no post-mortem, core development stopped [SEARCH, forum].
  - Linera: ceased operations for lack of funding (2026) [SEARCH excerpt of its site].
  - Dusk: shielded transactions paused on mainnet (June 2026) [READ]; Zedger paused.
  - Phala: left SGX after WireTap [SEARCH]. Secret: closed node registration; now markets
    confidential VMs [READ; SEARCH]. Nillion: no longer a ledger [SEARCH]. Inco: shipped a TEE
    product [SEARCH]. Anoma: a contract on EVM chains, not an L1 [SEARCH].
  - Solana confidential transfers: off from June 2025 to June 2026 [READ issue 657].
  - Nocturne (2024) and Aztec Connect (2023–24) closed earlier [RECALL].
- **What the survivors have in common.** [INFERRED]
  1. A reason to hold value inside that does not depend on the team: Zcash and Monero are money;
     Railgun and Privacy Pools hold Ethereum's assets; Canton holds institutions' own contracts.
  2. A public value boundary. Zcash could say what the worst case of its bug was because of the
     turnstile; Iron Fish and Namada learned of theirs from a bridge and a stale indexer.
  3. The capacity to change consensus in days (Zcash: report on 29 May, pool disabled 1 June, fixed
     3 June).
  4. A stated compliance story where they touch exchanges or issuers (viewing keys, deposit
     screening, association sets, auditor keys, informee regulators).
  5. Nothing survived on trusted hardware alone with open membership.
- **The 2026 bug wave is its own finding.** Orchard (2022 circuit, found 2026), Iron Fish (2019
  code, exploited 2026), Aztec V4, Solana's proof program (2025), Namada's bridge logic: all in
  audited code, several found by AI-assisted review [READ ZIP 257; READ `dl/aztec-pq.txt`; SEARCH
  for the others]. Zcash's answer was formal verification of the new pool's protocol plus the
  turnstile [READ `dl/zodl-ironwood.txt`]. A new chain's private circuits will be read by the same
  tools on the day they are published. [INFERRED]

## 10. Options table

| Approach | Systems | Cost | What it buys | Pain | PQ status |
|---|---|---|---|---|---|
| Shielded pool, proof on chain | Zcash, Monero (rings; FCMP++ pending), Penumbra, Namada, Iron Fish, Firo; Tornado, Railgun, Privacy Pools as contracts | 2–10 kB and seconds of proving per transaction; permanent nullifier set; trial-decryption sync | amounts, parties, asset hidden from validators; global validity | invisible counterfeiting bugs (2018, 2026); boundary leaks; small sets when optional; prosecutions and delistings | all deployed are discrete-log or pairing: forgeable; note encryption harvestable for known addresses; hash-based replacement costs 100s of kB per transaction or one folded proof per block |
| Client-proved private programs | Aztec, Aleo, Miden, Midnight, Mina, Anoma, Dusk | client prover (2.5–7 s on Aztec); recursive proving stack; public half runs in the clear | private state and arguments; in Aztec private code paths | public-state interaction leaks; critical circuit bugs; shielded mode paused (Dusk); federated launches | Miden hash-based proofs now, signatures migrating; Aztec targets end of 2027; others pairing-based |
| Trusted hardware | Secret, Oasis Sapphire, Phala, Inco Lightning, Tempo Zones' proofs | near native | general confidential contracts cheaply | consensus seed extracted 2022 and again on testnet 2025; SGX, TDX, SEV-SNP all broken by cheap interposers or host attacks 2024–2026; operator sets closed in response | not meaningful; physical trust |
| Threshold FHE / MPC | Zama, Fhenix; Arcium, Partisia | 13-node committee, coprocessors, about 20 tps on CPU (vendor figure) | shared encrypted state many users can update | committee threshold reads all, silently; access patterns public; MPC abort and discovery leaks in dark pools | encryption lattice-based; input proofs and host signatures not yet |
| ElGamal amounts on public accounts | Solana, Aptos | hundreds of bytes to kB of sigma and range proofs | amounts and balances | graph fully public; Solana feature off for a year after two proof bugs | worst: every balance opens under a discrete-log break; no deployed alternative |
| Need-to-know, stakeholder-validated | Canton; Holochain; Tempo Zones (operator) | less than a public chain; parties store and validate their own data | content, code and state private from validators | no global validity or supply audit; synchroniser sees who talks to whom | elliptic-curve keys today; only the synchroniser can harvest |
| Need-to-know, proof-carrying | Compact Shielded CSV; Shielded CSV; Miden private accounts; Zef coins | 64–96 bytes on chain per payment; recursive client proofs; unprunable nullifier index | full payment privacy and global validity for whoever holds a coin, with almost nothing replicated | undeployed; proof-of-delivery unsolved; data loss is fund loss; Zef's credentials are pairing-based | CSV is hash-only by design; no measured prover |

## 11. Open variables for pqois

Each is a choice this piece leaves open. The pqois working directions are from the common brief.

**V1. Where confidentiality of state lives.**
- (a) A shielded cell kind at the base layer, proofs checked by validators.
- (b) Need-to-know cells: validators order commitments and nullifiers only; holders carry proofs
  (6.3) or stakeholders validate (6.1).
- (c) None at the base layer; contract-level pools later.
- What decides: (i) whether pqois's "object or cell model with declared inputs" can declare a
  nullifier and a commitment as the only inputs and outputs, since declared inputs are an access
  pattern and are public by construction; (ii) the byte budget per transaction once hash-based votes
  and certificates are counted; (iii) whether a global no-inflation statement checkable by
  validators is required, which rules out stakeholder-only validation. Option (b) is the only one
  that also lowers cost, which is ember's scale concern.

**V2. Who verifies validity proofs, and when.**
- (a) Every validator, per transaction (hundreds of kB each with hash-based proofs).
- (b) An aggregator folds a block's proofs; validators check one (ANNULAR's 426 kB per batch).
- (c) Nobody on chain; recipients check (CSV), with proposer incentives.
- What decides: a measured hash-based recursive prover on client hardware (none of the proposals
  has one at client scale except the 16-core figure in ANNULAR); and whether "order first, execute
  asynchronously" already implies that validity is checked after ordering, in which case (b) and (c)
  fit the existing pipeline and (a) does not add safety.
- Conflict note: (b) introduces a prover role; with no token staking there is no slashing to hold it
  to liveness, so it must be permissionless-with-fallback or done by validators.

**V3. Note delivery and key agreement.**
- (a) ML-KEM ciphertext per output, in band (about 1.1 kB each, large addresses).
- (b) Out of band or through the anonymity/private-read layer of L24 (nothing on chain to harvest).
- (c) An isogeny key exchange, hybridised.
- What decides: whether pqois accepts an assumption with months of scrutiny (c); the availability
  model for (b), including proof of delivery; and whether contracts need "constrained delivery"
  (Aztec's term), which forces the encryption inside a circuit and makes its proving cost the
  deciding number.

**V4. A public value boundary.**
- (a) Per-pool public balance with a turnstile, as Zcash.
- (b) Fully shielded supply with periodic proof of total.
- What decides: nothing found argues against (a). It is cheap, it bounded Zcash's incident, and its
  absence is how Iron Fish and Namada discovered theirs late. Whether the pool is the only cell kind
  (no boundary leak, no anonymity-set fragmentation) or optional (71% stays outside, on Zcash's
  evidence) is the real choice.

**V5. Shared confidential state (auctions, pools, anything many parties update).**
- (a) Not offered; private state is per-owner only, shared state is public.
- (b) The validator set, which already holds release shares for the mempool, also holds a long-lived
  threshold decryption key (lattice FHE or MPC).
- (c) Per-application committees chosen by the application.
- What decides: (b) and (c) add a key whose threshold collusion opens everything with no evidence,
  which conflicts with "accountability evidence a third party can check" and with L16's finding
  that early release should be self-proving. L13's per-slot keys avoid the long-lived secret for
  release; whether any per-slot analogue exists for computation is the open research question.
  Performance evidence needed: Tulva-style decryption at n = 100 with the pqois threshold.

**V6. Amount confidentiality without the rest.**
- (a) Skip it (amount-only privacy leaves the graph and is the weakest post-quantum).
- (b) Hash-committed amounts with balance proved in the transaction proof.
- What decides: whether any intended user (payroll, treasury) wants amounts hidden but parties
  public. If so (b) falls out of V1(a) at no extra assumption.

**V7. Viewing and compliance.**
- (a) Viewing keys only. (b) Viewing keys plus association-set proofs at entry/exit. (c) Informee-
  style disclosure written into contracts.
- What decides: legal analysis for a chain with n ≥ 3f+1 **known** validators. The Tornado record
  (section 1.4) is that immutable code escaped sanctions and identifiable people did not; EU
  Article 79 applies to service providers from July 2027. Whether validators of a default-shielded
  chain are "providers" is not something I can answer; it should be asked before V1.

**V8. Wallet synchronisation.**
- (a) Trial-decrypt everything (linear in chain activity; fine at low volume).
- (b) Detection hints or tags (leak a little to the server).
- (c) Private reads over the validators (L24 §5.4) or an oblivious sync service (Tachyon).
- What decides: L24's measured cost of private reads at pqois's n, and the target transaction
  volume.

**V9. Trusted hardware.**
- Options: none; or defence in depth under a cryptographic threshold only.
- What decides: section 3. With known validators in known data centres the physical threat is the
  validator itself, which is exactly the adversary the interposer papers model.

## 12. What I did not read

- **Left at `[RECALL]`:** curve and proof-system details of Sapling, Orchard, Penumbra, Namada,
  Railgun, Tornado, Aleo (Varuna/BLS12-377), Mina, Midnight, Dusk; Monero's deployed primitives and
  the claim that solving output keys identifies true spends; Kappos et al. 2018, Möser et al. 2018,
  Bogatyy 2019; the OFAC designation date; Zcash's 2018 counterfeiting bug; Aztec's private-to-public
  call semantics; Kachina and Zswap; the Anoma resource machine (the local specification PDF was not
  opened); Holochain; ML-KEM and Falcon sizes; Nocturne and Aztec Connect closures.
- **Left at `[SEARCH]`:** all usage and value figures (Zcash pool balances, Railgun, Namada, Privacy
  Pools); FCMP++ status and sizes (the Research Lab logs were read only as search excerpts); the
  Iron Fish, Namada, Penumbra and Linera endings (team statements read as excerpts, no post-mortems
  opened; Namada has none); Firo's 2026 Spark restriction (cause unknown); Storm, Pertsev and
  Samourai case status; EU Regulation 2024/1624 Article 79; Oasis's and Phala's responses; Fhenix,
  Arcium, Partisia, Nillion, Inco; Aptos AIP-143 (excerpt of the AIP); the two Solana post-mortems
  (fetch returned empty pages); Canton's key types and post-quantum plan; Midnight and Aleo status.
- **Papers read only in part:** Zcash protocol specification (§3.2, §4.2.3, §6, references);
  ZIP 2005 (abstract, motivation, requirements, summary, cost, the two "effects" sections, "attacks
  addressed"; not the security arguments or the QROM lift); ZIP 273 and 274 (abstract, motivation,
  privacy sections); Compact Shielded CSV (§1–4, not the Lean appendix); WireTap (abstract, §1,
  §7.4); Battering RAM, TEE.fail, TDXRay, StaLeUS, Tulva, Renegade analysis, order-matching SoK,
  ANNULAR, Bowe–Miers (abstracts, plus ANNULAR's Table 1); Privacy Pools (abstract and
  association-set passages); Zef (lines 20–80 and D2's notes); Van Loon (holding only); Zama
  litepaper and Canton lifecycle page (keyword extraction, not end to end); tevador's issue 167
  (first 4,500 characters, none of the 14 comments).
- **Local papers named in my brief and not opened:**
  `2025-indifferential-privacy-dark-pools-2502.13415.pdf`,
  `eprint-2026-850-merces-confidential-token-transfers-via-mpc-and-cosnarks.pdf`,
  `2026-deshpande-szefer-if-lattices-weaken-fhe-engineering-2026-3242.pdf`, the verifiable-FHE
  papers, `audit-*-penumbra.pdf`, `cachewarp-sev-snp-usenix2024.pdf`.
- **Covered thinly:** Ethereum-side protocol proposals (I found only the application-layer roadmap);
  Holochain; Partisia, Nillion, Arcium; Firo; Mimblewimble; Midnight's and Aleo's leak profiles
  (from memory of the designs); client proving times for anything but Aztec and ANNULAR; anonymity-
  set measurements for Railgun and Privacy Pools (none found); Neptune Cash (not opened); Monero's
  Jamtis; Zcash light-client leakage (from memory); whether Penumbra and Mina's Mesa are live.
- **Not checked against a second source:** the December 2026 announcements, which I take from
  L16 §0.2, itself second-hand.
- I stopped searching when each system had a dated 2026 status and one primary statement of its
  trust model; I did not stop because the sources ran out.

## 13. Files

Written:
- `~/dev/pqois/docs/landscape/07-privacy.md` (this file).
- Scratch helpers: `<scratch>`,
  `fetch.sh`, `k.sh`; search outputs in `.../G/s/` (`z1`, `m1`, `m2`, `z2`, `pool2`, `legal`,
  `prog`, `tee`, `fhe`, `bolt`, `ntk`, `pq`, each `.txt`).

Downloaded to `<scratch>`:
- Zcash ZIPs from the `zcash/zips` repository: `zip-0226.rst`, `zip-0227.rst`, `zip-0229.md`,
  `zip-0230.rst`, `zip-0231.md`, `zip-0257.md`, `zip-0258.md`, `zip-0259.md`, `zip-0260.md`,
  `zip-0273.md`, `zip-0274.md`, `zip-0280.md`, `zip-0318.md`, `zip-0326.md`, `zip-2003.rst`,
  `zip-2005.md`, `zip-2006.md` (226, 227, 229, 230, 231, 259, 318, 326 and 2003 fetched and not
  read).
- Pages (`.html` and extracted `.txt`): `tachyon-roadmap`, `tachyon-overview`, `zodl-ironwood`,
  `zodl-orchard-vuln`, `zfnd-nu8` (empty), `ironfish-2026-04` and `ironfish-blog` (empty),
  `treasury-sb0057`, `aztec-stack`, `aztec-v5`, `aztec-pq`, `aztec-pq2`, `dusk-boreas`,
  `secret-sgx-resp`, `oasis-tee`, `zama-litepaper`, `sol-pm-may` and `sol-pm-june` (empty),
  `canton-lifecycle`, `miden-pq`, `tempo-zones`.
- `vanloon.pdf`, `vanloon.txt` (Fifth Circuit, No. 23-50669).
- `eprint-2026-2596.txt` (text of the mirror's copy of ANNULAR).

Added to paperbin:
- `~/paperbin/2024-fifth-circuit-van-loon-v-treasury-tornado-cash-23-50669.pdf` and
  `.txt`.

Nothing appended to WANTED.md. No processes were left running; nothing was deleted.
