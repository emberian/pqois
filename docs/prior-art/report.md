# L23: what breadstuffs and minidregg already built for pqois, and what the literature says about each piece

2026-12-21. Read-only survey; nothing was built or run. Tags: `[READ path:line]` or paper section, `[RAN command]`, `[INFERRED]`. A claim a repository document makes that was not checked against code is `[READ, doc claim]`.

How this was produced. I read the consensus, voting and membership material in both repositories myself (notes: `R0-consensus-notes.md`). Seven sub-lanes read the rest and the literature, each writing a tagged notes file in this directory:

| File | Scope |
|---|---|
| `A-breadstuffs-exec-net-bridge.md` | breadstuffs execution, admission, networking, bridges, staking |
| `B-breadstuffs-crypto.md` | breadstuffs signatures, threshold schemes, DKG, randomness, sealing |
| `C-minidregg-private-rulings.md` | minidregg and nanodregg: admission model, MPC backend, client crypto, rulings, history |
| `D1-lit-blocklace-grassroots-dag.md` | blocklace, Cordial Miners, grassroots papers, Constitutional Consensus, Mysticeti and successors |
| `D2-lit-consensus-free-async-exec.md` | consensus number of asset transfer, owned/shared splits, asynchronous execution |
| `E-lit-mcp-simplex-sigfree.md` | Generic Simplex, Simple-IT, Cadence, Quantum Cadence, Anza MCP, Prefix Consensus, Alpenglow/Quantumglow |
| `F-lit-pq-certificates-accountability.md` | QUASI, DQS, Dovetail, hash-based votes, compact certificates, BFT forensics |

Below, "A §2" means section 2 of file A. Tags on facts taken from a sub-lane are that sub-lane's tags. I spot-checked eight load-bearing sub-lane claims against their sources and all held `[RAN grep/sed on: the Sui protocol-config capture for disable_preconsensus_locking; Alpenglow v1.2 text for the 952 B / 7.5 ms figures; breadstuffs node/src/finalization_votes.rs:884-899; minidregg Compiler/CredentialSignatureAdmission.lean:145-146; the Constitutional Consensus text for "coronate"; arXiv 2609.32985 text for the n − f vote and commit rules; the Dugong text for its Cordial Miners rows; minidregg Kernel/GenericSimplex.lean:216-232 against lane E's description of Fig. 4]`.

Sibling lanes L16 (sealing landscape), L19 (release timing), L12 (release threshold), L10 (Quantumglow) and L3 (accountability) already cover encrypted mempools and release primitives; I cite them and do not redo them.

---

## 0. The cold question

*Which existing consensus or ordering implementation in these repos is closest to what pqois needs, how mature is it, and what would have to change for post-quantum votes and release shares?*

**Closest: minidregg's Generic Simplex engine** (`~/dev/minidregg/Kernel/GenericSimplex*.lean`, 51 files, 14,003 lines, plus 7,490 lines in `Verify/` and `Compiler/`), an executable Lean implementation of arXiv 2609.32985 "Simple and Fast Signature-Free Blockchain Consensus", Figures 1, 3, 4, 5 `[READ Kernel/GenericSimplex.lean:1-13; RAN wc]`. It is closest for three reasons that are specific to pqois:

1. The agreement path needs no signatures at all, only authenticated channels (MACs). The one signed message is COMMIT, and its signed statement already binds the committee context, the view, and the chain as (length, running digest) `[READ docs/GENERIC-SIMPLEX-NATIVE.md:23-37, 410-420]`. That is the "(round, digest)" binding the sketch wants for a release share.
2. Safety of the executable engine is proved in Lean for every committee with n ≥ 3f+1 and at most f faulty: any two committed blocks, and any two quorum certificates of COMMIT senders, are prefix-comparable (`actual_committed_prefix_consistency`, `actual_certificates_prefix_consistent`, `Kernel/GenericSimplexEngineSafety.lean:64-88`, axioms asserted at `:135-144`). A four-party honest run and an f+1-fault run with conflicting commits are kernel-checked witnesses `[READ :103-112]`. Lane E found no other mechanisation of this protocol `[INFERRED, E §2]`.
3. An honest replica sends COMMIT at most once per view, only after seeing n − f VOTEs for that block, and never after sending a CANDIDATE for anything else `[READ Kernel/GenericSimplex.lean:221-226]`. That is the "vote of a locked validator" that L19 §2.1 requires before a share may ride on a vote.

**Maturity.** Safety of the specification engine: proved. Safety of the running replica (relative blocks): induction proved, base case `TrackedInitial` stated and not proved `[READ docs/GENERIC-SIMPLEX-NATIVE.md:373-380]`. Liveness: "proved for no roster size" `[READ GENERALIZE.md]`. Reconfiguration: only in the opt-in `ResearchWip` library; churn arithmetic proved, the rest not. It ran as four replicas in one process on one host, committed two records and stalled on the third until standing replicas and a backoff timer were added `[READ docs/GENERIC-SIMPLEX-NATIVE.md:812-826]`; "No deployment or live multi-node acceptance is claimed" `[READ docs/TAKEOVER-STATE-2026-11-15.md]`. One leader per view, no multiple proposers, no hiding. Certificates are lists of ML-DSA-65 signatures (3,309 B each). The vote journal lost its fsyncs on 2026-10-31 (C §7).

**Second: breadstuffs' blocklace** (`~/dev/breadstuffs/blocklace/`, 20,142 lines Rust; `node/src/blocklace_sync.rs`, 21,155 lines; `metatheory/Dregg2/Distributed/`, 20,201 lines Lean). It matches the sketch's words (Shapiro's DAG, Cordial Miners ordering) and it ran on a four-node, two-machine LAN in July 2026. But its ordering rule was not Cordial Miners' until 2026-08-08, the last consensus commit says of itself "HONESTLY UNVERIFIED", the leader-safety lemma is still a hypothesis, cordiality is not enforced at admission, and there is no transaction dissemination (one turn per block, only the receiving validator can include it) (§2.1 below). It has no vote message in ordering, so a share would ride either in an ordinary block or on its post-execution `FinalizationVote`.

**What would have to change, for the Generic Simplex engine** (all `[INFERRED]` unless tagged; details in §3 and §5):

| Area | Today | Needed for pqois |
|---|---|---|
| Vote signatures | ML-DSA-65 on COMMIT only; a certificate is n − f signatures, 222 KB at n = 100 (E §3.2) | Keep "sign only COMMIT". Use a one-time hash signature bound to (validator, view, type): WOTS-TS is 952 B and 7.5 µs to verify with a 24 B pre-registered key `[READ Alpenglow v1.2 Table 13, via F §1.3]`. Per-epoch key trees registered on chain. Verify natively: breadstuffs measured 376–1,880 ms per hybrid vote verify through its Lean-extracted core `[READ breadstuffs node/src/finalization_votes.rs:884-887]`. |
| Release share | none | Carry it on COMMIT, threshold n − f, bound to the signed statement. Needs one new lemma: once n − 2f correct replicas have sent COMMIT(v, x), view v is never disabled and no other value is prepared in it, so x is in every later committed chain. Lane E derives this from the paper's Lemma C.5; I derive the same count from `valueRules` and `GENERALIZE.md`'s `q + c ≥ n + f + 1`. Neither the paper nor the Lean tree states it. Keep a slow path: release after local commit (L19 §2.1 rule 5). |
| Share format | none | pqtr-sched's release is a seed checked against a committed Keccak tree, tagged (chain, epoch, round, outcome) `[READ ~/dev/pqtr/crates/pqtr-sched/README.md]`. A share that depends only on the view can be a pre-registered hash preimage (24–32 B, no signature); a digest-bound share must be inside the signed COMMIT (F §5). |
| Finality certificate for outsiders | list of ML-DSA-65 | Off the critical path, per checkpoint: a plain list at n ≈ 100 (40–64 KB of WOTS-TS), a hash-based SNARK aggregate above that (185–230 KiB, about 5 ms to verify) (F §2). No constant-size post-quantum quorum certificate exists. |
| Accountability | pairwise HMACs plus signed COMMIT; transferable commit witness is research-only (C §12) | Decide which fallback messages are signed. With only COMMIT signed, two conflicting certificates in one view convict n − 2f signers, and a cross-view violation convicts nobody (E §3.2). A durable vote log written before sending, because a one-time key reused after a restart is both evidence against an honest node and a forgeable leaf (F §6). |
| Proposers and hiding | one leader, cleartext | New work. Either a per-slot proposal vector in the style of Quantum Cadence (arXiv 2610.32803, post-quantum, multiple proposers, explicitly without hiding) with pqtr supplying the hiding, or stay single-leader for a first version. |
| Liveness and membership | unproved; static committee | Prove or model-check `EventualCommit`; adopt an install discipline for roster changes (§3.3). |

---

## 1. The five most important things for pqois's design

1. **Build on the signature-free Simplex family and sign only what a third party must check.** No compact post-quantum quorum certificate exists; both 2026 post-quantum designs (Quantumglow, Quantum Cadence) removed certificates from messages instead of shrinking them (E §3.1, F §2). ember already owns a Lean safety proof of the executable 1/3-VA engine. The signed objects are then three: the proposer's header, the COMMIT (which carries the release share), and equivocation evidence. Everything else is MAC-authenticated.
2. **Release shares ride on COMMIT, bound to (context, view, digest), at threshold n − f, with an after-decision slow path.** L12 §1.3 and L19 §0 showed that a share on a first-round or precommit-style vote for a sender-named key leaks under every threshold. The Generic Simplex COMMIT satisfies L19's conditions by the count above. This is an unproved extension of the paper and should be the first new Lean theorem.
3. **No consensus-free fast path in version 1.** breadstuffs built one (1,441 lines), it never certified a turn, signed with a public key as its seed, and was deleted `[READ git show a9f75d8a4]`. Sui, the only production deployment of the owned/shared split, turned its fast path off in protocol version 105 (PR merged 2026-01-01) and now orders every transaction (D2 §2.4). A per-transfer 2f+1 certificate is about 162 KB with ML-DSA-44 at n = 100 (D2 §4). Keep the object model (declared owned and shared inputs, per-object versions) and use invariant confluence as the executor's and lane scheduler's rule.
4. **Order signed calls, then execute, and make three things explicit from the first commit.** (a) A fee envelope outside the seal, pre-charged at ordering from a balance sealed payloads cannot spend; fee solvency is a chain-halting invariant (Monad's Rocq proof found three design bugs; Sui halted three times in May 2026) (D2 §6). (b) An ordered payload that turns out invalid becomes a deterministic, paid, recorded no-op. (c) A post-execution state root signed by a quorum; breadstuffs ran 27 hours with three honest nodes on one root and one honest node on another, and nothing compared them (A §2c).
5. **The roster, the keys and the vote log are committed, durable objects.** breadstuffs' two worst consensus defects were the same defect: the ordering function read the live DAG where it should read an anchor's fixed closure, and the roster was read from the live view where it should be a committed object `[READ breadstuffs docs/reference/FEDERATION-DESIGN-GAPS-2026-08-08.md:684-707]`. Put a configuration identity in every signed message, install a roster change at a commit, do not count a joiner until it holds state, order evictions on chain, and write votes to disk before sending them.

A process finding sits under all five: "every consequential finding in three days reduced to one sentence — *the paper says X, we do Y*" `[READ breadstuffs docs/reference/DECISION-BRIEF-2026-08-08.md:113-116]`.

---

## 2. Provenance: which documents are ember's

- Git authorship does not help. breadstuffs: 10,550 of 10,605 commits are "ember arlynx"; minidregg: 8,528 of 8,816 `[RAN git log --format=%an | sort | uniq -c]`. Commit bodies carry `Co-Authored-By: Claude …` trailers. In minidregg, 12 commits are by "akapug", including the n ≥ 3f+1 generalisation of the Simplex proofs (`3f8d2c293`), and 196 by a "minidregg builder" bot.
- Text I could identify as ember's own: breadstuffs `README.md:8-12`, above "(end-of-human-text)"; commit subjects such as "(sweepup; sorry claudes)" and "ember apologizes: sweep-up commits".
- ember's decisions as recorded by agents: minidregg `ATLAS.md:296-309` "Decisions (ember, 2026-08-06)"; breadstuffs `metatheory/Dregg2/Distributed/StrandAdmission.lean:10` "(ember's decision — HYBRID stake-OR-vouch)"; quotations in minidregg `docs/review/2026-10-26-history/HISTORY.md` and nanodregg `CHARTER.md` (C §7, column "Who"). Lane C notes that every ember quotation it reports is second-hand through those files.
- Everything else cited here reads as agent-written. The four breadstuffs reading notes of 2026-08-08 are agent-written but cite paper sections and code lines; lanes D1 and D2 checked their main claims against the papers and confirmed them with corrections (D1 §3.4, D2 §1.6). One of their negatives is now out of date (§5.1).
- Stale documents found: breadstuffs `docs/reference/node.md` still describes execute-then-order (A §2); breadstuffs `CLAUDE.md` still describes a closed defect (A §1); minidregg `docs/SURPASS.md` is stale on host refinement (C summary).

---

## 3. Findings per subsystem

### 3.1 Consensus and ordering

**breadstuffs: blocklace with Cordial Miners ordering.**
- What exists: an uncertified DAG of signed blocks (`blocklace/src/finality.rs`, cites arXiv 2402.08068 at `:3`), Cordial Miners τ with wavelength 3 and round-robin leaders (`blocklace/src/ordering.rs:1-45, 94-98`), cordial dissemination, a self-amending constitution, equivocation evidence. 278 test attributes in the crate; in-process multi-node simulations in `blocklace/tests/` `[RAN]`. The Lean τ is the live decider through `@[export dregg_tau_order]` (`metatheory/Dregg2/Distributed/FinalityGate.lean:356`), and the node refuses unverified consensus unless `DREGG_ALLOW_UNVERIFIED_CONSENSUS=1` `[READ node/src/finalization_votes.rs:1139-1155]`.
- Ran: four nodes on two LAN machines, July 2026 `[READ GOAL-FEDERATION.md:24-31; docs/CROSS-MACHINE-FINALITY-FINDING.md:1-40]`; a public single-operator "first devnet" serving games (A §0). No public multi-validator network.
- What went wrong:
  - The ordering rule ordered the union of the causal pasts of whichever ratifiers the node held, not the anchor's own closure (Cordial Miners Def. 6), so a late honest block spliced into the finalized prefix. Fixed in Rust and Lean on 2026-08-08, with a re-genesis `[READ git show d182d10fc]`.
  - Eviction of an equivocator was a local roster mutation on gossip arrival, so two honest nodes elected different leaders; replaced by exclusion as a predicate over a block's own causal past, with a two-tips evidence floor (`finality.rs:961`) and Lean agreement theorems `[READ git show 89238335a]`.
  - The verified Lean finalizer recomputed the whole order per poll and stalled finality (`docs/N3-ROOTCAUSE.md:1-25`, `docs/VERIFIED-GATE-PERF.md:1-40`).
  - The final consensus commit (2026-08-09) says "`cargo check -p dregg-blocklace` did not complete on this box" `[READ git show 0eccd772d]`.
- Open at HEAD, checked in code: `ChainExtends` (Cordial Miners Prop. 3) is a hypothesis (`metatheory/Dregg2/Consensus/TauPrefixMonotone.lean:644-655`); `is_cordial` has no caller outside tests (`blocklace/src/ordering.rs:920`) `[RAN grep]`; the configuration number is not in the vote preimage (`node/src/finalization_votes.rs:289-296`); catch-up answers a pull with a whole causal past, broadcast to the topic `[READ git show 0eccd772d]`. Two `Block` types exist (`blocklace/src/lib.rs:88` and `finality.rs`).
- minidregg's diagnosis of this layer names six defects G1–G6 (`minidregg/docs/DISTRIBUTED-DESIGN.md:30-52`) and one design law: the finalizer must be a fold that is permutation-invariant by construction, prefix-monotone by type, and kernel-evaluable. That finalizer was designed and never built (`:3-7`).
- Fit: the data structure fits the sketch's "DAG" wording. The ordering protocol has no vote messages and no locks, a single committee, and published liveness gaps (§5.1).

**minidregg: Generic Simplex.** Described in §0. Additional points:
- Departures from the paper, each with a regression harness: exponential view-timer backoff, a quiescent leader, a commit floor with erasure, and relative blocks `[READ docs/GENERIC-SIMPLEX-NATIVE.md:43-260]`.
- Cost in the interpreter: 10–15 ms per operation at four replicas, flat in committed height `[READ :300-303]`.
- The paper's own limits: a crashed leader costs 6–7Δ against about 3Δ in signed Simplex; a view can prepare two values (Thm C.10); commit is not total within a view (E §1, "three things the table hides").
- "VerifiedCommit verifies real signatures at an IO boundary; it is not itself a proof of cryptographic unforgeability or executable refinement" `[READ docs/GENERIC-SIMPLEX-NATIVE.md:768-770]`.

**minidregg: theory that was built without a consumer.** `Theory/Confluence.lean` (invariant confluence, with the overdraft counterexample), `Theory/Finality.lean` (a four-tier ladder: causal, ack-threshold, BFT, constitutional), `Kernel/FinalityGate.lean` (a certificate checker), `Pred/CoordinationDial.lean` (a syntactic classifier proved sound) `[READ docs/DISTRIBUTED-DESIGN.md:54-230, doc claims]`. No admission path consults them (C §2).

**nanodregg.** Single writer per world by ruling; "an agreement mesh with one host" is listed as a measured failure of the earlier trees (C §9). Followers re-derive every turn from the signed request.

### 3.2 Votes and certificates

- breadstuffs has two layers. Ordering uses no votes (ratification is ordinary blocks). On top, an invented layer: after a node orders and executes a block it gossips `FinalizationVote{block_id, merkle_root, receipt_stream_root, voter, ed25519 signature, ML-DSA-65 signature}`; 2f+1 distinct verified signers make the block "consensus-wide Attested", and the same signatures are the restart anchor and the light-client certificate `[READ node/src/finalization_votes.rs:1-135]`. Cordial Miners has no counterpart `[READ docs/reference/CONSENSUS-FROM-SOURCE-2026-08-08.md:517-557]`.
- Sizes: about 3.5 KB per vote; a certificate entry is 5,357 B (two signatures plus a redundant 1,952 B key), about 359 KB at n = 100 (B §1.3). No aggregation on the post-quantum side.
- Verify cost decided liveness: 376–1,880 ms per vote through the Lean-extracted ML-DSA core; frontier handling averaged 2,889 ms; inter-round latency went 13 s → 60 s. The fix was to skip (block, voter) pairs already counted and never to store unverified bytes `[READ node/src/finalization_votes.rs:879-922]`.
- One quorum formula, ⌊2n/3⌋+1 (`blocklace/src/ordering.rs:317`), after an earlier formula admitted quorums of exactly 2n/3 when 3 divides n `[READ :305-316]`.
- An early BLS12-381 weighted-threshold certificate (`federation/src/threshold.rs`, the `hints` crate, `Distributed/BlsQuorumCert.lean`) predates the hybrid lists; it is pairing-based.
- minidregg: certificate = n − f distinct ML-DSA-65 signatures on one COMMIT statement; ruling R12, proved, that a commit certificate is evidence of ordering and never of authorization (`Kernel/AgreementEvidenceRegime.lean:97-128`, C §7).
- Hash-based signatures: nothing real in either tree. breadstuffs' circuit WOTS/XMSS works over single 31-bit field elements with no caller; a "per-epoch XMSS key root" was a hash nothing verified against; `federation/src/epoch.rs:425-455` records why it was never built (no verifier, no persisted leaf index) (B §2).

### 3.3 Membership, joining and leaving

- breadstuffs mechanism: a join request with an ML-DSA proof of possession in a gossip envelope; a sponsor proposes; ⌊2n/3⌋+1 of the committee ratify by `MembershipVote` payloads; the constitution is replayed from the chain (`node/src/committee_replay.rs`). In front of it, a Sybil gate: a keypair is admitted if it is a genesis seed, or vouched for by N admitted members, or bonded above a minimum `[READ metatheory/Dregg2/Distributed/StrandAdmission.lean:10-21; node/src/strand_admission_gate.rs:1-30]`.
- The reading pass of 2026-08-08 measured this against Duan–Zhang "Foundations of Dynamic BFT", Rondo, Li–Lesani, DBRB and Lewis-Pye–Roughgarden, and ranked 13 hazards `[READ docs/reference/FEDERATION-DESIGN-GAPS-2026-08-08.md:684-707]`. The first four are one defect: votes tallied against the live roster and threshold, no configuration number on any message, a joiner counted before it holds state.
- It then wrote an install discipline D0–D8 `[READ docs/reference/READING-RECONFIGURATION-2026-08-08.md:667-822]`: a configuration identity that is a change-set, in every block and vote preimage; installed configurations form a chain; concurrent changes merge; the install point is a commit of the ordering protocol; a learner phase; a churn bound (at most two changes per step at ⌊2n/3⌋+1); a straddle-free batch; a drain rule stated as an obligation on the survivors; eviction as an ordered action. And one criterion: "A live read may decide **whether** you emit, never **what** you emit; and no verdict in the family may be retracted."
- Built from it: `Distributed/ConfigBoundary.lean` (the churn bound as theorems over the real threshold) with its Rust transcription `blocklace/src/constitution.rs:888`; `Distributed/LeaveDrain.lean` with `VoteCollector::retire_departed_votes`. Not built: the wire half of the configuration identity, the learner phase `[RAN grep]`. A separate epoch mechanism (`federation/src/epoch.rs`, `EpochReconfig.lean`) exists and the node never calls it.
- minidregg: users join by sponsor enrollment; validator reconfiguration is research-only; migration is re-genesis, and ids, heights and receipts do not carry (C §6).

### 3.4 Mempool, admission, and execution relative to ordering

- breadstuffs is order-then-execute since 2026-07-21: `POST /turns/submit` runs a speculative execution that is always rolled back (`node/src/signed_turn_validation.rs:700-742`), the turn enters one block, and a serial executor re-validates and applies it after finality (`node/src/blocklace_sync.rs:9392-9420`). An ordered payload that fails gets a durable rejection record with a reason code (A §2).
- There is no mempool: a block payload is one turn, and nothing subscribes to the turns gossip topic, so only the receiving validator can include a turn (A §2). Per-agent receipt chains allow one in-flight turn per account (A §1).
- Several ingresses still wrote state outside the order: encrypted turns, trustline and court services, and a two-phase-commit path that commits on the coordinator only (A §2).
- Failures of execute-after-ordering: the order was not append-only until 2026-08-08; an identity-based execution cursor hid that, so honest nodes applied the same set in different sequences; a 27-hour state-root split went unnoticed; only detection was built afterwards (A §2a–c).
- minidregg: one Lean function `World.admit` over typed cells with guarded patches, read footprints and a nullifier set, proved to be what the Host runs; one compare-and-swap append gives one total order per world; every turn writes a global system cell (journal, head, meter), so every turn conflicts with every other (C §2). `admit` decides no authority: per-operation receivers derive the turn from a signed call, and followers must re-run them.

### 3.5 Execution model: cells, capabilities, CapTP, the owned/shared question

- A breadstuffs cell is an account with one owning key; sharing happens through capabilities and permissions, not through an owned/shared type. Balances live in account cells, so a transfer writes the recipient's cell, and every fee writes one global fee-well cell (A §1, §2). This data model defeats owned objects before any protocol does.
- The owned-cell fast path (`turn/src/fast_path.rs`, modelled on Sui Lutris) was on live routes from May to September, could not certify a turn, and was deleted `[READ git show a9f75d8a4]`: "The feature could not certify anything. The visible repair, putting the derived key on the roster, would have made the quorum forgeable."
- breadstuffs `docs/reference/FLUID-MEMBERSHIP-2026-08-08.md` is an operation census against the consensus-number literature: 34 of 38 kernel effects need only reliable broadcast when the target cell has one writer; revocation and the three shielded-pool effects are priced above 1 by theorems; a capability grant with a write facet turns a single-owner cell into a k-shared one; "A single global root is a total order whether or not any operation needed one" `[READ :330-345, :88-100, :388-405]`. Lane D2 checked its six main claims: confirmed with corrections (D2 §1.6). Its five-step decomposition was never built.
- Stingray budgets in `coord/` are library code; the Lean bound permits spend above balance in a witness (A, contradictions list; not checked against the paper).
- CapTP (`captp/`, 17,688 lines): handoff, store-and-forward, custody receipts and fraud proofs where "the adjudicator reads the owner's cell and not the disputant" (A §7). This is the one working external-judge pattern in the tree.
- The Lean executor is the node's state producer for 18 effects (`STATUS.md:86-93`); it only works on the hot path with hash-map runtime twins and off the async workers (A §2d).

### 3.6 Post-quantum signatures and client cryptography

- breadstuffs: hybrid ed25519 ∧ ML-DSA-65 on blocks, votes and turns; identity = H(ed25519_pk ‖ ml_dsa_pk), so the roster pin is cryptographic; one domain-separation context per signing surface; a join carries the new member's ML-DSA key in the ordered payload (B §1.5, §8). ML-DSA keygen, sign and verify exist as executable Lean matched to NIST ACVP vectors and are what the node runs. Costs: Lean runtime init 146 s; one "world turn" 820 ms hybrid against 2.5 ms classical (B §1.4).
- "No security proof holds at deployed parameters: the tree's own docs record its lattice and DL 'hardness' hypotheses as false or trivially true there" (B summary; B §7.2).
- Equivocation evidence verifies two ed25519 signatures against a key carried in the exhibit, with no ML-DSA half (`blocklace/src/evidence.rs:216-241`), while the documentation says every consensus artifact is hybrid-signed (B §9).
- minidregg and nanodregg: the hybrid KEM (X25519 + ML-KEM-768 into one cSHAKE256) is in use by four consumers. Hybrid signatures were produced by the SDK and verified nowhere: the Host admits only Ed25519 keys `[READ minidregg Compiler/CredentialSignatureAdmission.lean:145-146]`; nanodregg's review says the ML-DSA half "was verified NOWHERE on the Lean path" (C §5).

### 3.7 Threshold schemes, DKG, randomness

- Real: a classical BLS12-381 joint-Feldman DKG with complaints and resharing, run as an on-chain ceremony cell (`node/src/dkg_service.rs`, `federation/src/dkg_ceremony.rs`); a threshold BFV decryption committee in `fhegg-fhe`, the only threshold cryptography that ran as separate processes, with discrete-log share-correctness proofs (B §4, §6.3).
- Not usable: FROST signing with a trusted dealer and no binding factors; `crypto-hermine` is not the Hermine scheme (Shamir with full-range Lagrange partials, which ePrint 2026/419 §1.4 lists as insecure; no norm check; FNV-1a challenge hash); `crypto-tanuki` and `crypto-traccoon` were written from slides in two days and have no dependents (B §3).
- Randomness: consensus uses none (round-robin leaders). `federation/src/beacon.rs` is a threshold-BLS beacon used only by the SDK. `sdk/src/beacon_cell.rs` reveals a common secret at each tick and reshares the next; this is the closest prior art to "a beacon from released keys", pairing-based and single-process. `crypto-hashrand` is named after HashRand (ePrint 2023/1755) and is plain commit-reveal with withholding unhandled (B §5).
- minidregg `native/private-backend` implements ePrint 2024/677 (hash-only asynchronous secret sharing, cover gather, VABA, index ACS) and parts of 2024/1666. It ran a private adder among four holders in one process. Limits: n ≤ 16, n = 3f+1 only, variable-time arithmetic, no transport, no guaranteed output, small Byzantine sweeps. The tree holds two repairs to the paper's printed predicates and a claimed erratum to its Lemma 4.5 (C §3).
- No distributed key was ever generated across hosts in either tree (C §12).

### 3.8 Confidentiality and sealing

- breadstuffs `federation/src/threshold_decrypt.rs`: a per-epoch ChaCha20 key split by a trusted dealer over GF(256); "the 'public key' is actually the epoch ID plus the raw symmetric key", so every submitter can read every other submitter's ciphertext (B §6.1). "Decrypt after finality" was never wired: `close_batch` has no caller in `node/` (B §6.2).
- `EncryptedTurn` encrypts to one node's key; that node decrypts and commits locally. The reusable shape is signed nonce and minimum-fee claims in the clear, checked before ordering and again after opening, added on 2026-09-30 (A §5).
- `sdk/src/council_seal.rs`: seal to (key, label), opening is a threshold act on the label; pairing-based. This is the interface pqtr has to supply (B §8).
- minidregg: private rooms (client-side sealing with hybrid key wraps, unit-tested, content hidden and metadata not); blinded cells (statements landed, zero-knowledge opening not started); a commit-reveal sealed market with the usual free option not to reveal; the MPC backend above (C §4). nanodregg ruled hiding from the operator out of scope.
- Shielded pools: by the census in §3.5 their consensus number is the anonymity-set size.

### 3.9 Networking

- `net/` (9,011 lines): QUIC with self-signed ECDSA-P256 certificates, Ed25519-signed envelopes, Plumtree-style gossip, a Dandelion++ stem, peer scoring, and a per-connection cap of 32 outbound streams added after an uncapped version dropped "exactly the blocks/votes needed to finalize" (A §6). It ran on the two-machine LAN. All cryptography is classical.
- A blocking Lean FFI call on an async worker starved the QUIC runtime so that "every dial times out" `[READ GOAL-FEDERATION.md:61-65]`.
- A relay penalty for forwarding fork evidence was removed because forwarding evidence is correct behaviour `[READ git show 89238335a]`.
- minidregg has no validator network; `fn` (NNTP) is a separate repository.

### 3.10 Bridges and light clients

- Deployed: one fixture settlement on Base Sepolia, verified by BN254 Groth16 with a single-party key, and a registered key on Mina devnet (A §8).
- Every on-chain verifier in the tree is a pairing check or a classical signature quorum. The inbound light clients (Ethereum sync committee, Tendermint) are libraries reported sound by two audits; the custody and mint half is "TRUSTED (bridge-hack-shaped) in the classic places" (A §8).
- Nothing here is post-quantum. The outbound design (STARK, BN254 shrink, Groth16) gives up post-quantum soundness at the last step.

### 3.11 Staking, slashing, accountability

- A bond is an ordinary cell and a slash is a move, "witness-first — the exhibit IS the authority, no vote" (A §9). Stated residues: the bond cell has no program restricting who may move it; the court ledger is in memory; after a restart "the constitution has re-admitted them to `participants`".
- "We can prove exactly one accusation: that a named key signed two conflicting blocks for one slot" `[READ docs/reference/READING-ACCOUNTABILITY-2026-08-08.md:25-28, via A §9]`.
- Retaining an unverified conflicting vote would build an accusation-forgery oracle; verify first, then retain `[READ git show 0eccd772d]`.
- No validator reward reaches a proposer on the node; epoch minting has no caller (A §9).

### 3.12 Rulings and process

Lane C lists 29 rulings with path, line and attribution (C §7). The ones a chain should inherit: the derived path is the only path and twins are deleted (ATLAS laws 13 and the founding move); a hypothesis named as a `Prop` is an assumption the axiom check cannot see (law 1); one executable tower (law 5); wire-first (law 6); per-operation cost at most logarithmic in history (law 17); Lean decides and native code returns bytes; a certificate orders and does not authorize; cSHAKE256 roots and no algebraic root hash; hybrid only with no dual path; followers re-derive from signed calls.

One ruling to re-decide and not inherit: "No fsync anywhere" (`docs/EXORCISM.md:32-33`, commit `2b206eb7e`, "On ember's word"). It was made for a single-host demo and it also removed the syncs from the agreement vote journal. In a multi-host chain a validator that forgets its vote can vote twice (C §7).

A 23-lane audit of breadstuffs from 2026-09-29 lives at `~/dev/claudesplosion/`; lane A calls it the best single source of known problems. I did not read it.

---

## 4. Reuse, learn, avoid

| Item | Where | Verdict | Why |
|---|---|---|---|
| Generic Simplex engine and its safety proofs | minidregg `Kernel/GenericSimplex*.lean` | **Reuse** as the starting point for ordering | Proved safe over the executable for n ≥ 3f+1; signature-free agreement path; COMMIT already binds (context, view, length, digest). Owed: liveness, the base case, reconfiguration. |
| Install discipline D0–D8 and `ConfigBoundary.lean`, `LeaveDrain.lean` | breadstuffs `docs/reference/READING-RECONFIGURATION-2026-08-08.md`, `metatheory/Dregg2/Distributed/` | **Reuse the design**, restate the theorems | Literature-grounded; the churn bound is proved over a real threshold. Combine with Constitutional Consensus's hand-off (§5.6). |
| "A live read may decide whether you emit, never what you emit" | same doc, D8 | **Reuse** as a review criterion | It names the defect class behind both breadstuffs forks. |
| Exclusion-by-past and the two-tips evidence floor | breadstuffs `blocklace/src/finality.rs:961`, `Distributed/ExclusionByPast.lean` | **Reuse if a DAG is chosen**; learn otherwise | Verdicts agree across nodes and restarts by theorem. |
| Identity = H(keys), enrolled-key pinning, one context per signing surface, keys in the ordered join payload | breadstuffs (B §8) | **Reuse the rules** | Closed real forgeries. With hash-based keys the join payload is where a key-tree root is fixed. |
| Skip verifying already-counted votes; never store unverified bytes | breadstuffs `node/src/finalization_votes.rs:879-922` | **Reuse** | Verify cost decided liveness; unverified transcripts are not evidence. |
| Admission as a rolled-back staging run sharing one function with finalization; durable rejection record | breadstuffs `node/src/signed_turn_validation.rs` | **Reuse the shape** | Open-coded checks drifted stricter than consensus. |
| `World.admit` shape: typed cells, guarded patches, read footprint, nullifiers, named refusals; receivers derive the turn from a signed call | minidregg `Kernel/World.lean` | **Reuse the design** | The footprint is the conflict relation; ordering signed calls is already execute-after-ordering. |
| Custody receipt plus fraud proof, adjudicator reads the cell | breadstuffs `captp/src/custody.rs`, `fraud_proof.rs` | **Reuse the pattern** | A working external-judge design. Signatures need replacing. |
| Hybrid KEM combiner | minidregg `native/hybrid_kem.rs` | **Reuse** | In use, known-answer tested. |
| Gossip structure (Plumtree, stem, peer score, stream budgets) | breadstuffs `net/` | **Reuse structure, replace cryptography** | Ran on a LAN; classical TLS and Ed25519. |
| Byzantine schedule harness (seeded schedules, safety oracles, literal-printed-predicate mode) | minidregg `native/private-backend/src/vaba/byz.rs` | **Reuse the method** | Found defects in a published protocol's pseudocode. |
| Operation census against consensus numbers | breadstuffs `docs/reference/FLUID-MEMBERSHIP-2026-08-08.md` | **Learn** | Tells which operations a sealed chain must keep on the ordered path: revocation, nullifiers, expiry. |
| `Pred/CoordinationDial.lean`, `Theory/Confluence.lean` | minidregg | **Learn; finish or drop** | A sound classifier with negative teeth and no consumer in two systems. Its place is the executor and lane scheduler. |
| DKG as an on-chain ceremony; resharing beacon cell; label-bound seal interface | breadstuffs (B §8) | **Learn the structure** | Right shapes for chain-owned keys and a beacon; all pairing-based. |
| ePrint 2024/677 hash-only ACS and secret sharing, with the tree's repairs | minidregg `native/private-backend/CONSTRUCTION.txt` | **Learn; reimplement if wanted** | A setup-free, post-quantum candidate for a beacon or proposer-sealed keys; the code is not importable. |
| Bond as a cell, slash as a move | breadstuffs `node/src/equivocation_court_service.rs` | **Learn** | Conservation comes free; the bond needs a program and a durable registry. |
| Blocklace ordering as implemented | breadstuffs `blocklace/src/ordering.rs` and `Distributed/BlocklaceFinality.lean` | **Avoid lifting** | Wrong until August, last commit unverified, key lemma unproved. If a DAG is chosen, start from the public Lean development (§5.9). |
| Post-execution vote as the only finality signal, with first-write-wins tallying | breadstuffs `node/src/finalization_votes.rs` | **Avoid the invented layer; keep the idea of a signed state root** | A second attestation channel with its own equivocation policy; but a quorum-signed post-execution root is needed. |
| Owned-cell fast path; 2PC co-turns; services that commit outside the order | breadstuffs | **Avoid** | Second commit paths outside the total order. |
| Account-cell balances with a global fee well; a system cell written by every turn | breadstuffs, minidregg | **Avoid** | Every transaction conflicts with every other. |
| One turn per block, no transaction dissemination, per-agent receipt chain as sequencing | breadstuffs | **Avoid** | One validator can censor; one in-flight transaction per account. |
| ML-DSA through Lean-extracted cores on the vote path | breadstuffs | **Avoid on the hot path** | 376–1,880 ms per verify, 146 s init. Keep it as a test differential. |
| Lists of ML-DSA-65 as certificates on the wire | both | **Avoid** | 3.3–5.4 KB per signer. |
| `crypto-hermine`, `crypto-tanuki`, `crypto-traccoon`, `crypto-hashrand`, `threshold_decrypt.rs`, circuit WOTS | breadstuffs | **Avoid** | Insecure, orphaned, or not the named scheme. |
| Evidence verified against a key carried in the evidence | breadstuffs `blocklace/src/evidence.rs:216-241` | **Avoid** | Two numbered forgeries had this shape. |
| Security statements whose hypothesis is "no solution exists" | breadstuffs (B §7.2) | **Avoid** | False at real parameters; the theorem is empty. |
| Verified decider that recomputes from history | breadstuffs finality gate | **Avoid** | O(history) per poll stalled the chain. |
| Groth16 wrap for outbound settlement | breadstuffs `chain/` | **Avoid if post-quantum soundness is a goal** | BN254 pairings, single-party key. |
| Re-genesis as migration; "no fsync anywhere" | minidregg | **Do not inherit without a decision** | A public chain needs formats that load and votes that survive a power cut. |
| Nineteen concurrent goal lanes in one tree; composed gates ahead of the surfaces | both (ATLAS law 16; C §8) | **Avoid** | Produced committed merge conflicts and 61% of lane-hours spent waiting. |

---

## 5. Literature, per subsystem

Papers were read by the sub-lanes from `~/paperbin` and `~/archive/IACR-eprint-mirror` first, then arXiv. Section and theorem numbers are theirs. I did not read the papers myself beyond the spot checks listed at the top.

### 5.1 Ordering protocols

| Protocol | Model and resilience | Good-case commit | Signatures a validator creates per block | Measured | Source |
|---|---|---|---|---|---|
| Generic Simplex with 1/3-VA (arXiv 2609.32985) | eventual synchrony, authenticated channels, n ≥ 3f+1 | 3δ, block time 2δ; view timeout ≥ 7Δ | 0 | none in the paper | E §1 |
| Generic Simplex with Fast VA | n ≥ 5f+1 | 2δ | 0 | none | E §1 |
| Simple-IT (arXiv 2606.14404) | eventual synchrony, n > 3f | 4δ, 3δ optimistic | 0 | 170,000 tx/s at about 0.7 s, 50 nodes in 5 regions, within 10% of BLS DispersedSimplex; the ML-DSA-65 version about twice the latency | E summary, §5 |
| Quantum Cadence (arXiv 2610.32803) | partial synchrony, synchronized clocks, n = 3f+1, multiple proposers | deadline + 2δ | at most 2, for accountability only | simulated, 200 validators, about 200 ms | E §1 |
| Quantumglow (Alpenglow v1.2 §5) | < 20% Byzantine plus ≤ 20% crashed stake | min(δ at 80%, 2δ at 60%) | 3 one-time hash signatures (952 B, 952 B, 24 B) | simulated median 140 ms against 130 ms with BLS | E §1, F §1.3 |
| Cordial Miners (arXiv 2205.09174) | eventual synchrony wavelength 3, or asynchrony wavelength 5 with a coin; f < n/3 | 3 rounds, expected 4.5 | 1 (the block) | only by the Mahi-Mahi authors, asynchronous variant: 1.5 s at 10 nodes, 2.6 s at 50 | D1 §3.2 |
| Constitutional Consensus (arXiv 2505.19216v5) | as Cordial Miners, with epochs | 3δ | 1 | none | D1 §2, §3.3 |
| Mysticeti (arXiv 2310.14821) | partial synchrony, n = 3f+1 | 3 message delays | 1 | 0.5 s at over 200k tx/s, 50 validators in 13 regions; 650 ms p50 with 137 validators in production | D1 §4.1 |

What the sub-lanes established:
- The blocklace paper proves CRDT convergence only (Props. 5.4, 5.5); Cordial Miners proves atomic broadcast (Thm. 13) and has no implementation or measurements of its own (D1 cold answer).
- Published liveness proofs of both DAG lines have gaps. Qiu, Xiao and Shao (S&P 2026) give an infinite post-GST trace in which Mysticeti never commits and found Sui's implementation susceptible; Starfish (ePrint 2025/567) says Cordial Miners Prop. 38 assumes synchronisation without proof and gives pacemaker rules it says repair both (D1 §0).
- Block synchronisation is the measured weak point of uncertified DAGs: 1% egress loss on 5 of 100 nodes raised Mysticeti latency tenfold (Shoal++ §8.3) (D1 summary). breadstuffs hit the same thing with whole-history pulls.
- Signature-freedom costs timeouts and not good-case latency (E summary).
- Cadence is not a DAG; it is an unchained per-slot proposal vector. Its authors, the Anza authors and the multi-proposer SoK say DAGs give neither per-round inclusion nor hiding (E summary).
- The blocklace and Constitutional Consensus papers assume the public key is recoverable from the signature; post-quantum schemes do not offer that, so the creator id must be in the signed content (D1 §2.4).

**The two literature lanes disagree, and the disagreement is a decision for ember.** D1: for large signatures the uncertified DAG is the right family (one signature per block, certificates implicit). E ranks the uncertified DAG last for pqois and a slot-based proposal vector with a signature-free path first. My reading `[INFERRED]`: E's ranking fits the sketch better, because (a) "sealed to round r, opened when consensus on r is reached" needs a decision unit that validators lock on, and a DAG block missed by one anchor enters through a later one; (b) the signature-free Simplex family has zero signatures on the agreement path, which beats one per block; (c) ember holds a safety proof for exactly that family. D1's points still bind whichever is chosen: specify the pacemaker and the block synchroniser, and use hash-only metadata compression. If throughput under sustained load turns out to dominate, the DAG route should start from the public Lean development and Constitutional Consensus, not from breadstuffs' code.

Adopt `[INFERRED]`: Generic Simplex 1/3-VA as the first ordering core; a per-slot multi-proposer layer in the style of Quantum Chorus as the second step; Starfish's or Qiu et al.'s pacemaker rules if a DAG is ever used.

### 5.2 Post-quantum votes and certificates

Candidate certificates at a 2n/3 threshold (F §2, where ◆ marks F's arithmetic):

| Construction | n = 100 | n = 1000 | Verify | Names signers | Note |
|---|---|---|---|---|---|
| List of ML-DSA-65 | ◆ 222 KB | ◆ 2.21 MB | ◆ 1.2 ms / 11.7 ms | yes | what both repositories used |
| List of WOTS-TS, keys pre-exchanged (w = 32) | ◆ 64 KB | ◆ 635 KB | ◆ 0.5 ms / 5.0 ms | yes | one-time key per (slot, type); 5.36 MB of public keys per validator per 18,000-slot epoch |
| leanXMSS votes with a leanVM proof | about 185 KiB | about 227 KiB | about 5 ms | yes | hash-only; 0.4–2.6 s to prove; about 124-bit classical soundness |
| Falcon-512 with Aerie | 62–102 KiB (1K batch) | same | 5.5 ms | yes | Module-SIS; 0.13 s to aggregate |
| ML-DSA with Dovetail | about 107 KB | about 109 KB | 19–37 ms | yes | PDF dated 2026-12-20; some rank-1 Module-SIS instances |
| Threshold Raccoon | 12.7 KiB | 12.7 KiB | 0.23 ms | **no** | 3 interactive rounds, dealer or DKG |
| Deterministic QUASI attestation | ◆ 2–3 KB | ◆ 21–32 KB | hashes | partly | unforgeable only when all honest signers sign one statement |
| Compact certificate (ePrint 2020/1568) over ML-DSA-65 | ◆ about 330 KB | ◆ about 690 KB | 128 signature checks | sample only | pays off at 10⁴–10⁶ attestors |

What the lane established:
- "No constant-size post-quantum quorum signature is known" (DQS abstract, via E §3.1).
- QUASI cannot be the vote format: its theorem assumes honest signers are unanimous, and the paper's own remark gives two conflicting attestations with f corrupt and one reused honest share. It fits attestations of an already-final digest (F §7).
- Literal compact certificates do not help at 100–1000 validators (F §3).
- DQS (arXiv 2607.17700) shows consensus can run with no aggregate object on the critical path: certificates are local events, messages are constant size (Thm 1) (F §1.3).
- Hash-based one-time keys make equivocation self-incriminating and make restart dangerous; Ethereum's draft says restoring a key without its slashing-protection history "is therefore more dangerous than with BLS" (F §6). A black-box impossibility result for threshold-signing standard hash-based signatures (ePrint 2026/2194) is cited by Deterministic QUASI; the paper is not local and is on the WANTED list.
- An individually signed vote carries a per-validator payload at no extra signature cost; a SNARK aggregate keeps one 32 B payload commitment per signer; QUASI and threshold signatures carry none (F §5).

Adopt `[INFERRED]`: individual one-time hash signatures on the few messages that must be transferable; no aggregation inside consensus; checkpoint certificates produced off the critical path (a list at n ≈ 100, a hash-based SNARK aggregate above); per-epoch key trees registered on chain.

### 5.3 Accountability

- BFT Protocol Forensics (arXiv 2010.06785): two certificates suffice only for same-view conflicts; cross-view conflicts need a witness object; one extra vote field changes the culprit count from 1 to t+1; Appendix D.1 shows a loose voting rule lets the forensic algorithm blame an honest replica (F §4.1).
- Threshold signatures and MAC-authenticated votes give zero culprits. Compact certificates and QUASI expose a sample or as few as one (F §4.3).
- No published forensic-support theorem exists for DAG, Simplex or Alpenglow-style protocols (F §4.2). Quantum Cadence's evidence lemmas cover proposers and the fast path with at most ⌊f/2⌋ faults; its fallback is unsigned (E §3.1).
- BlueBottle (arXiv 2511.15361) is the closest published design to "an external judge": a synchronous guard layer names at least f_c+1 core validators per safety or liveness violation and reconfigures within 13Δ (Thms. 12–14) (D1 §0).
- Mallick–Chebolu (arXiv 2610.07759): an honest validator that recovers without its vote log lands in the culprit set (F summary).

Adopt `[INFERRED]`: make disagreement require same-view double-signing at one well-defined step and sign that step; retain individual signatures for the unbonding window; prove the judge predicate never fires on a rule-following validator; state the forensic theorem for the chosen protocol, since none is published.

### 5.4 Operations that need no consensus, and the owned/shared split

- Single-owner asset transfer has consensus number 1; a k-owner account has consensus number exactly k (Guerraoui et al., PODC 2019, Thms 1 and 2). An invariant-confluent transaction set needs no coordination, and the condition is necessary (Bailis et al., Thm 1). Decrement under a floor, uniqueness of a chosen value and sequential ids are not invariant-confluent (D2 §1).
- Proving a negative about shared state has consensus number equal to the number of provers (Frey, Gestin, Raynal, DISC 2023, Cor. 9 and 14). So revocation, nullifiers and "never opened" belong on the ordered path.
- What the split cost Sui: a 24-hour lock on a user's own objects after a double-submit, a 2/3 signature and two broadcasts per transaction, a pre-consensus round that slowed shared-object transactions, and a four-step epoch change (D2 cold answer). Sui removed the fast path: `disable_preconsensus_locking` is set at protocol version 105; current documentation says "Sui has no separate fast path that skips consensus." Merging validation into consensus cut end-to-end latency by 25–35% (D2 §2.4).
- The latency gain is small against fast consensus: about 0.25 s for the fast path against 650 ms p50 for Mysticeti (D2 summary).
- Sealing and the fast path do not compose: every construction validates sequence number, authorisation and balance before signing, and validators cannot lock what they cannot see (D2 §5, the lane's inference).
- "Grassroots" does not describe pqois: one validator set and one ledger is the named non-grassroots case (Grassroots Systems §2.1) (D1 §8.2). Shapiro's atomic-transactions paper has no fault-tolerant implementation and says k-ary transactions need consensus among participants (D2 §1.5).

Adopt `[INFERRED]`: no fast path in version 1; the object model with declared inputs; invariant confluence as an executor rule; a single sequential debitor per balance.

### 5.5 Asynchronous execution after ordering

- Three rules are in use to keep unpayable transactions out: Monad's reserve balance checked on a 3-block-old state with fees charged on the gas limit; EIP-7886's pre-charge of the maximum fee (stagnant); Solana SIMD-0290's admit, skip, and charge block capacity (D2 §6.1).
- Fee solvency is a chain-halting invariant. Category Labs found three design bugs while proving Monad's rule in Rocq. Sui halted three times on 28–29 May 2026: two concurrent withdrawals from one address balance were admitted before execution; the third halt was a DKG and beacon failure blocking epoch change (D2 §6.3).
- State-root lag (Monad: 3 blocks) moves what light clients and bridges can verify; an execution divergence is detected k blocks after the ordering is final (D2 §6.3).
- No source treats "ordered, decrypted, then found invalid" as a property with a theorem (D2 §6.3 item 6).

Adopt `[INFERRED]`: a machine-checked fee-solvency invariant; a fee envelope outside the seal with its own balance; per-transaction failure containment; a small fixed state-root lag with a separate "verified" status; a DKG and beacon that degrade without blocking epoch change.

### 5.6 Membership and reconfiguration

- Constitutional Consensus (Keidar, Lewis-Pye, Shapiro, arXiv 2505.19216v5) is the "grassroots consensus" that breadstuffs' August notes call future work; none of those notes cites it (D1 §0). The amendable object is (participants, supermajority fraction σ, timeout). The old set finalises the amendment, each member signs a `coronate` block and stops; the new set starts on a σ-supermajority of them. Correctness across amendments is Thm. H.1; its safety lemma H.2 is two sentences and assumes every constitution in the sequence is safe. No stake, no long-range treatment, no measurements (D1 §2).
- Dynamic BFT (Duan–Zhang), Rondo, DBRB and Lewis-Pye–Roughgarden §15.3 supply the install discipline breadstuffs wrote down as D0–D8 (§3.3). Lewis-Pye–Roughgarden Thm. 7.2: no Byzantine agreement in the dynamically available, partially synchronous setting, so departure must be announced (D2 §1.6 confirmed).
- Mysticeti §IV-D: a committed decision sets the epoch boundary (D1 §4.3).

Adopt `[INFERRED]`: Constitutional Consensus's single amendment rule and coronate hand-off, with breadstuffs' D0, D4, D5 and D7 added (configuration identity on every message, learner phase, churn bound, drain rule). The coronate set is the one place a transferable post-quantum certificate is needed inside the protocol.

### 5.7 Encrypted mempools and release timing

From the sibling lanes, with what this survey adds:
- L16 §0.1 classifies five sealing rules. Slot-keyed release (name the slot) opens everything sealed to the slot, admitted or not; Aptos rejected it for a user mempool for that reason. It fits where the sealer is the proposer of its own slot. Cadence does that with pairing-based threshold IBE; Quantum Cadence leaves hiding out: "We leave this step out, as this paper does not address hiding" `[READ L16 report §0, §9]`.
- L19 §2.1: a share may ride on a vote only if an honest validator sends that vote for at most one binding per context, f+1 honest such votes make the binding univalent, the binding includes the round and the digest, and the threshold equals the quorum; otherwise release after local decision.
- This survey: the Generic Simplex COMMIT meets those conditions at threshold n − f (§0). Lane E reaches the same conclusion and adds that in the 5f+1 one-vote protocols the share must be bound to the digest (E summary, finding 3). In a DAG a share rides in an ordinary block, as coin shares do in Cordial Miners' asynchronous variant, and should be bound to the sequenced prefix (D1 §6).
- Sealed proposals exist in two published protocols only: Cadence (opened at the deadline, f+1) and the Anza gadget (hash-only secret-shared shreds, needs f < n/5) (E summary). The sketch's rule, opening on locked votes at 2f+1, has no published multi-proposer instance.
- breadstuffs' own precedents are placeholders (§3.8).

### 5.8 Beacons and distributed keys

- Coins in DAG protocols already carry one threshold share per block and open on a quorum of a round's blocks (Cordial Miners Def. 28, Mahi-Mahi, Steelhead); a beacon from released keys has the same message shape (D1 §6).
- ePrint 2024/677 gives agreement on a set of dealers from hashes alone with no setup; a beacon composed from it is lane C's composition and not the paper's theorem (C §3.8). HashRand (ePrint 2023/1755) is the asynchronous hash-based beacon breadstuffs named and did not implement (B §5).
- Sui's third halt in May 2026 was a DKG that disabled itself as designed and whose failure was not persisted (D2 §6.3).
- pqtr lanes L9, L12 and L21 cover threshold ML-KEM generation; nothing in the two repositories helps there.

### 5.9 Mechanised proofs available to reuse

| Design | Tool | What is proved | Source |
|---|---|---|---|
| Generic Simplex 1/3-VA, executable engine | Lean 4 (minidregg) | prefix consistency of commits and certificates, n ≥ 3f+1 | §0 |
| Twelve uncertified-DAG configurations including Cordial Miners rows, Mysticeti, Mahi-Mahi, BlueBottle | Lean 4, about 125,000 lines, `github.com/gdanezis/lean-dag` (Dugong, arXiv 2611.27473) | atomic broadcast per configuration; stake not modelled; Rust not linked | D1 §7 |
| Mysticeti with a modified round-jump rule | Rocq | safety and liveness; counterexample to the unmodified protocol | D1 §7 |
| DAG-Rider, Cordial Miners, Hashgraph, Bullshark | TLA+ with TLAPS | safety only | D1 §7 |
| Monad reserve balance | Rocq | fee solvency | D2 §6.1 |
| leanXMSS | Lean | a random-oracle proof, 127-bit classical | F §2 row 6 |
| Blocklace CRDT, Cordial Miners τ with equivocation exclusion, Constitutional Consensus | none found | | D1 §7 |

---

## 6. Where the sketch is contradicted or needs a decision

| Sketch item | Finding |
|---|---|
| Agreement only where operations conflict; owned objects need no order | True as a theorem; abandoned in production by Sui; breadstuffs' attempt was deleted; does not compose with sealing. Keep the object model, order everything in version 1. |
| Shapiro's grassroots protocols as inspiration | A single-validator-set chain is the named non-grassroots case. What the grassroots line offers pqois is Constitutional Consensus's amendment rule and the equivocation-as-predicate idea. |
| Mysticeti / Cadence style DAG with multiple proposers | These are two families. Cadence is a per-slot proposal vector, not a DAG. Mysticeti's own evaluation uses two leader slots. Sealing to a round fits the slot family. |
| Hash-based votes and compact certificates | Hash-based one-time votes are practical (952 B, 7.5 µs). Compact post-quantum certificates do not exist; the usable hash-only compression is a SNARK aggregate near 200 KiB, off the critical path. |
| Release shares on locked votes, bound to (round, digest) | Sound on the Generic Simplex COMMIT at threshold n − f, pending one lemma. No published multi-proposer instance. |
| Beacon from released keys | Same message shape as DAG coins. Must degrade without blocking epoch change. breadstuffs' only precedent is pairing-based and single-process. |
| Ticketed lanes for user sealing | Tickets are a pre-ordering admission step; Sui's history says to fold such steps into consensus blocks. A sealed payload needs a clear fee envelope. |
| Asynchronous execution | Needs four things the sketch does not name: a proved fee-solvency rule, a fee envelope outside the seal, per-transaction failure containment, a stated state-root lag. |
| Accountability with an external judge | Conflicts with full signature-freedom and with threshold or sampled certificates as the only record. Needs signed fallback messages or an accepted gap, a durable vote log, and a forensic theorem nobody has published. |
| Chain-owned threshold keys | No distributed key was ever generated across hosts in either repository. Durability and roster rules have to come first. |
| Signer state | The sketch does not mention it. One-time keys force a per-epoch key tree, a registry, and a vote log written before sending. |

---

## 7. What I did not read

- breadstuffs: `node/src/blocklace_sync.rs` beyond grep hits; `blocklace/src/constitution.rs`, `dissemination.rs`, `evidence.rs` bodies; the Lean proof bodies in `metatheory/Dregg2/Distributed/` and `Consensus/` (headers and theorem names only); `AGENTS.md`, `CORE-AUDIT.md`, `HORIZONLOG.md`, the `GOAL-*.md` files other than `GOAL-FEDERATION.md:1-70`; about two thirds of `CONSENSUS-FROM-SOURCE`, most of `DYNAMIC-COMMITTEE-LITERATURE` and `FEDERATION-DESIGN-GAPS`, the first 660 lines of `READING-RECONFIGURATION`; `~/dev/claudesplosion/` entirely.
- minidregg: the Simplex proof files other than `GenericSimplexEngineSafety.lean:1-112` and `GenericSimplex.lean:1-60, 216-276`; about half of `docs/GENERIC-SIMPLEX-NATIVE.md`; `PROJECT.md`, `INDEX.md`, `DEVELOPING.md`; the second half of `CROSS_REPO_CONTRACTS.md` (the first half is about proof-system artifacts, not consensus).
- Sub-lane notes: I read each summary and the tables and the sections quoted above, not every line (roughly half of A, D1, E, F; a third of B, C, D2).
- Papers: none in full myself. The sub-lanes list what they read in part or by abstract only in their own "what I did not read" sections; notably several DAG successors (D1 §10), AT2's evaluation, Zef, Zaptos and the Linera whitepaper (D2 §10), SILMARILS-MV past §III and Aerie (E §10), and parts of the forensics follow-ups (F §11).
- The n − 2f COMMIT lemma is an argument, not a proof. The forensic claim for DAGs in F §4.2 is the lane's inference.
- Nothing was built, run or tested. "Tested" anywhere above means test code exists.
- The two-machine LAN run and the 27-hour split are documented by the repository, not reproduced.
- No session transcripts or prompt histories were opened, so ember's intent is represented only by the recorded decisions listed in §2.
- The semantic-scholar connector failed to connect for lane D2; searches used `research.py kagi`.

---

## 8. Files

- This report and the notes it rests on: this directory, files listed at the top, plus `R0-consensus-notes.md` and `brief-common.md`. Sub-lane scratch (paper text, web captures) is in `A-work/` … `F-work/`.
- Added to `~/paperbin/`, each PDF with a `pdftotext -layout` `.txt`: 19 by D1 (blocklace, Cordial Miners, Morpheus, Grassroots Systems, Flash, Dugong, Steelhead, BlueBottle, Mahi-Mahi, Shoal++, Beluga, Autobahn, BBCA-Chain, HammerHead, FinWhale, the Mysticeti Rocq paper, LiDO-DAG, the TLA+ DAG paper, a 2026 Lewis-Pye–Shapiro paper), 15 by D2 (consensus number of a cryptocurrency, AT2, Astro, FastPay, Zef, Sui Lutris, Stingray, pod, Block-STM, the Monad specification, CryptoConcurrency, Frey–Gestin–Raynal, Pastro and two others), 16 by E (Generic Simplex, Simple-IT, Prefix Consensus, Cadence, Quantum Cadence, Anza MCP, Minimmit, Kudzu, Mysticeti and seven others), 3 by F (Deterministic QUASI, Dovetail, Mallick–Chebolu). Exact file names are in the last section of each sub-lane file. The directory grew from 7,889 to 7,997 files during the run `[RAN ls | wc -l]`.
- Appended to `<scratch>`: ePrint 2026/2194 (Kondi, Kumar; black-box impossibility of threshold-signing standard hash-based signatures).
- Also local and not in paperbin: `~/dev/breadstuffs/pdfs/` (43 consensus and reconfiguration PDFs with a `MANIFEST.json`).
- Disk: 210 GiB free at the start, 206 GiB at the end, 98% used `[RAN df -h]`. Nothing was deleted.
