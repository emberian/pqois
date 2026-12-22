# L23 sub-lane C: minidregg ("Mini") other than its agreement engine, nanodregg, and the recorded rulings

Read 2026-12-21. Read-only; nothing built or run in any repository. Tags: `[READ path:line]`,
`[READ, doc claim]` (a document says it, I did not check it against code), `[RAN cmd]`, `[INFERRED]`.
Paths without a root are under `~/dev/minidregg`; `nano:` means `~/dev/nanodregg`.

Who wrote what: almost every document here is agent-written and committed under ember's git identity.
Where a document attributes a ruling to ember I say "ember, as recorded by an agent". ember's own
verbatim words survive mostly as quotations inside `docs/review/2026-10-26-history/HISTORY.md`
(an agent's history built from session transcripts, each quote cited by session and message index)
and in the nanodregg charter. I did not open the transcripts to check the quotes.

Repository state: minidregg has 8,816 commits `[RAN git log --oneline | wc -l]`, last commit
2026-11-23; nanodregg has 773 commits, last 2026-10-27.

---

## 1. What Mini's trust and ordering model is in deployment

**One Host process on one box, one ordered append, operator trusted for order and availability.**

- The only deployments that ever existed are single-Host. DEPLOY-1/2/2b on one Hetzner VM
  (30 Sep to 1 Oct 2026), "No friend was ever enrolled" `[READ, doc claim
  docs/review/2026-10-26-history/HISTORY.md:23-26, 509-511]`; then the November demo
  (`demo.dregg.online`, "shuts down on 11 November 2026", "a hosted account's signing key is kept on
  the box", "Everything on it is world-readable" `[READ README.md:21-26]`; both boxes "are deleted on
  2026-11-11" `[READ HANDOFF.md:44]`). The demo Store did hold real state: 13 subjects, one mainnet
  payment of 50.000354 DREGG `[READ, doc claim docs/WORLD-MIGRATION.md:15-28, 53-54]`.
- The privacy documents say it in the threat model: "the devnet node is one validator that is also
  the operator" `[READ docs/PRIVATE-CELL.md:4-5]`; "It is also the only validator on devnet, so
  'rooted in chain state' == 'the operator's word': chain-sourced authority adds nothing against it
  today" `[READ docs/PRIVATE-ROOMS-DESIGN.txt:10-12]`.
- What authenticates history is a host-held MAC key, not a quorum: checkpoints and log entries are
  tagged `KMAC256(key, (keyId, h, chain_h))` with a 32-byte key generated at bootstrap; "the same
  key's holder can already forge the host's receipts" `[READ docs/DATAMODEL.md:26, 170-175, 181-188]`.
- "Certification" (what Mini calls permanence) is the operator: a certify record is admitted under
  the factory law, "today the operator; a witness quorum's certificate is not built"
  `[READ Kernel/CertifyReceiver.lean:10-13]`.
- Members are not blind followers: a member's consent process re-admits every record the Store
  gained before it signs ("independent verification is the design", ~47 ms per foreign record)
  `[READ docs/EXORCISM.md:26; docs/CLIENT-SIGNING-CONSENT.md:11-17]`, and the operator can run
  `mini store audit`, which re-admits every retained signed ingress from genesis
  `[READ docs/DURABLE-STORE.md:116-121]`. This is detection by a full peer, not agreement.
- The agreement engine (L23's own lane) is wired as an **optional** Host setting:
  `jointConsensus : Option JointConsensusSettings := none` `[READ Host/Main.lean:469-489, 875,
  943-957]`. It ran as four replicas on one host: first in one process (a mesh that "committed two
  application records and then stalled on the third"), later as "four standing processes over TCP"
  on the build host `[READ, doc claim docs/GENERIC-SIMPLEX-NATIVE.md:588-593, 817-827]`. The doc itself says
  "This local four-participant driver does not claim four independent processes or failure domains"
  (`:826-827`) and "No deployed independent four-node network ... follows from this local operator"
  `[READ docs/SOURCE-AGREEMENT-READER.md:48-50]`. nanodregg's charter names this as one of three
  measured failures: "an agreement mesh with one host" `[READ nano:CHARTER.md:43-45]`.
- So: **a proved kernel, a single trusted sequencer, never a chain.** The safety theorems are over
  the Lean engine model; liveness is proved for no roster size `[READ GENERALIZE.md:127, 147]`.

Where the non-agreement subsystems touch the agreement engine (exactly):

| Subsystem | Dependency on Generic Simplex |
|---|---|
| `native/private-backend` (MPC, VABA/ACS) | None. `grep -i simplex` over its `src/` is empty `[RAN]`. It carries its own asynchronous agreement (IndexVABA/ACS). |
| `native/joint-agreement-crypto` | It **is** the Simplex helper: one process per replica holding the ML-DSA-65 key, pairwise HMAC keys, the journal and peer TCP connections; "It never parses protocol messages, counts quorums, or decides delivery" `[READ native/joint-agreement-crypto/src/session.rs:1-14]`. |
| `Kernel/Joint*.lean` | Four files import it: `JointSimplexBinding`, `JointReceiver`, `JointOrderedSourceReceiver`, `JointSourcePrefixValidation` `[RAN grep -ln GenericSimplex]`. `JointSimplexBinding` runs one Simplex instance per joint-decision slot whose block may carry exactly one yes/no payload `[READ Kernel/JointSimplexBinding.lean:17-36]`. |
| `Kernel/AgreementEvidenceRegime.lean` | Types a COMMIT certificate as evidence for ordering only (section 7, ruling R12). Imports `Compiler.GenericSimplexIO`. |
| `Host/Main.lean`, `Host/ClientConsentCore.lean`, `Host/SourceAgreementReader.lean` | The optional `jointConsensus` pin and its source-genesis anchor check. |
| `Kernel/Private*.lean`, `Kernel/SealedMarket.lean`, `Kernel/World.lean`, `Kernel/HostRefinesWorldCore.lean`, `Assurance/MpcSealedCellExecution.lean` | None `[RAN grep]`. |
| `Kernel/GenericSimplexReconfig.lean` | Builds only in the opt-in `ResearchWip` library `[READ ResearchWip.lean:97; lakefile.toml:237-239; docs/GENERIC-SIMPLEX-NATIVE.md:8-10]`. |

---

## 2. The execution and admission model

**State is a finite map of typed cells plus one system cell; one fail-closed admission function; history
is a left fold of turns, so a world has exactly one total order.**

- `World` = `SparseMap CellId Cell` + a system cell with namespaces `journal` (txId to height and turn
  digest, append-only), `head` (height, log root), `retired`, `parent`, `spent` (nullifiers),
  `allowance` (meter per lane) `[READ Kernel/World.lean:4-13, 289-321]`.
- `Turn` is deterministic data: creates, one guarded patch per written cell (`Leg`), retires, an event,
  nullifiers, charge, signer, key epoch, capability, a height window, absence pins and pre-state digest
  pins. "It carries no post bytes, no post roots and no signatures" `[READ Kernel/World.lean:14-21,
  404-430]`.
- `World.admit` is the one transition: refuses an empty turn, duplicate leg cells, a replayed txId,
  failed pins/guards, an invalid system patch; otherwise applies creates, legs, retires and the system
  patch `[READ Kernel/World.lean:705-727]`. `fold` is `List.foldlM step` (`:794`).
- **`admit` decides no authority.** "`subject`, `keyEpoch`, `capability` ... `admit` decides none of
  them (the authority decision stays in the receiver...)" `[READ Kernel/World.lean:389-392]`. Authority,
  law and funding are decided by per-operation *receivers* that derive the turn from a signed call.
  nanodregg turned the consequence into a rule: a follower that only folds turns "trusts the writer's
  receivers", so it must re-run the receiver on every logged event (section 9, PROTOCOL-4).
- The deployed Host is proved to be this function. `host_submit_is_step`: an exact readback of a native
  append yields `w, t, w'` with `Turn.ofIntent ... = .ok t`, `World.admit ... w t = .ok w'` and the
  deployed root of the installed snapshot `[READ Kernel/HostRefinesWorldCore.lean:605-617]`; its
  axioms are pinned as `[propext, Classical.choice, Quot.sound]` (`:653-654`). `docs/SURPASS.md:22-25`
  still calls that theorem "a statement only, not proved": the doc is stale, the code has the proof.
  (On 2026-10-22 a scout had reported "`World.admit` has no caller on the native host path"
  `[READ, doc claim HISTORY.md:217]`; the refinement landed after.)
- **Concurrency is optimistic CAS inside a single writer.** A signed plan binds the values at the
  addresses it read; admission refuses `footprintStale a` naming the first moved address, and "A write
  outside the footprint does not invalidate the plan" `[READ, doc claim docs/DATAMODEL.md:111-116;
  theorem names `Theory.PlanBinding.no_toctou`, `unrelated_write_admits`]`. Physically, "Each accepted
  operation appends one entry at `head + 1`; the helper refuses unless the head is still `head`"
  `[READ docs/DURABLE-STORE.md:111-115]`. In October `mini serve` "serves one request at a time"
  `[READ, doc claim HISTORY.md:538]`.
- **Every turn writes the system cell** (journal row, head advance, meter debit) `[READ
  Kernel/World.lean:39-51]`, and the clock is the head's height (`:55-57`). In this representation
  every pair of turns conflicts; there is no object-local version. See section 12.
- Lost replies: the client keeps the exact bytes it sent; a lookup or retry returns the original
  outcome and "the world records the effect once" `[READ README.md:10-12]`. A refusal names its
  clause (`:8-9`).
- Value: one solvency rule (a debit may take its source to minus its floor), issuer wells carry
  negative supply, conservation is kernel membership `[READ PROJECT.md:102-107; docs/DATAMODEL.md:41-49]`.
- Roots: the deployed world root is a compressed binary trie over per-cell roots under cSHAKE256,
  about log2 n hashes per opening; the per-cell root is still a hash of the whole cell's canonical
  bytes, O(size) per write `[READ docs/DATAMODEL.md:55-58, 67-72]`.
- No proof system in admission. "**Today Mini admits by proof: never.** Every Objective invocation is
  admitted by re-execution" `[READ docs/ZK.md:3-4]`; ember's decision of 2026-10-01, as recorded
  `[READ, doc claim HISTORY.md:123, 255]`.

**The coordination dial exists and is unwired.** `Pred/CoordinationDial.lean` classifies a law's guard
as `free | ordering | stepShaped | thirdParty` under a slot-wise-max merge, proves `dial_sound` (free
implies invariant-confluent), and maps to a finality tier (`dialTier`: `.causal` if free else `.bft`)
`[READ Pred/CoordinationDial.lean:1-52, 292-343, 410, 426]`. Its negative tooth is the important part
for pqois: `any [eq a 1, eq b 1]` is genuinely non-confluent, and a debit ceiling "FORCES ordering"
(`:41-47`). It has no consumer outside the `Pred` umbrella `[RAN grep -rln CoordinationDial]`; the
October review lists it among orphaned views `[READ docs/review/2026-10-27-untouched-areas/LEAN.md:25-27]`.

**The cost lesson (ATLAS law 17).** "Never slower over time. Per-operation cost is at most O(log n) in
accumulated history and state ... Whole-state recomputation per turn made a GET cost 1.3 s and a
document append grow 26 ms per append already present (28 Oct 2026) ... a flatness bench in the gate"
`[READ ATLAS.md:241-245]`. Measured instances `[READ, doc claims]`:
- bake-off, late September: 13 s per write and 121 s cold reopen at 105 records (`HISTORY.md:120`);
- agreement path: every record that wrote authority state carried the whole authority cell, 1,324 B at
  height 1 and 33,185 B at height 200 (`docs/AUTHORITY-CELL-LAYOUT.md:8-17`); end to end 0.5 s at the
  first call and 4.8 s at the fortieth before tip validation stopped replaying from genesis
  (`docs/GENERIC-SIMPLEX-NATIVE.md:617-622`);
- the last builder round (2026-11-23) still shows `flatness-submit` FAIL (ratio 2.17 against a bound
  of 1.59) `[READ board/REDS.md:8-18]`;
- cold open is the full Store open, O(height), about 4.3 ms per record `[READ board/RULINGS.md:27-29]`.
The board's standing direction: "retained mode, a derived value is maintained, never recomputed
(writing f(state) on a hot path means you owe its update rule); about 1 ms of warm work per action is
the direction" `[READ board/README.md:44-47]`.

---

## 3. The private backend (`native/private-backend`): the MPC stack with asynchronous agreement

### 3.1 What was implemented, and the papers the code cites

Two primary references, named at `[READ native/private-backend/CONSTRUCTION.txt:164-166]`. Both are in
the ePrint mirror (not in paperbin):

1. **ePrint 2024/677**, Das, Duan, Liu, Momose, Ren, Shoup, "Asynchronous Consensus without Trusted
   Setup or Public-Key Cryptography" (`~/archive/IACR-eprint-mirror/2024/677.pdf`; my text
   extract: `C-work/2024-677-flow.txt`). Model (§2.1): n parties, pairwise private and authenticated
   channels, a static adversary corrupting t of n >= 3t+1, asynchronous network with eventual
   delivery. Result: index ACS with O(kappa n^3) expected communication and expected O(1) rounds, using
   only a hash function modelled as a random oracle; "our protocol is post-quantum secure" (abstract).
   Lemma 5.4: in each view an index in the core set has the unique maximum rank with probability at
   least 2/3. Evaluation (§7): Python with Rust crypto, 32/64/128 parties on AWS m5.xlarge across eight
   regions; runtime 55-65% of the Das et al. ADKG-derived ACS; at 128 parties n parallel 1-bit RBCs
   take about 2.7 s in their implementation. (The runtime figure's axis values did not survive text
   extraction; I report only the numbers in the prose.)
2. **ePrint 2024/1666**, Bandarupalli, Ji, Kate, Liu-Zhang, Song, "Computationally Efficient
   Asynchronous MPC with Linear Communication and Low Additive Overhead"
   (`~/archive/IACR-eprint-mirror/2024/1666.pdf`; extract `C-work/2024-1666.txt`).
   Theorem 1: n = 3t+1, field of size 2^Omega(kappa), random oracles; a fully malicious asynchronous
   MPC secure against t corruptions **with guaranteed output delivery**, communication
   O(|C| n + D n^2 + n^4) field elements, O(D + n) rounds. Model (§3.1): UC, point-to-point
   asynchronous secure channels. Its ACS building block is 2024/677 ([DDL+24], §3.3).

Module to paper map (I checked each section reference against the paper text):

| Module | Lines | Implements | Code's own header |
|---|---:|---|---|
| `asks.rs` | 717 | Bracha RBC, Reliable Agreement (2024/677 Alg. 1) and ASKS (Alg. 2) | "ASKS permits a fixed malicious-dealer default: it is intentionally NOT complete VSS" `[READ asks.rs:1-5]` |
| `gather.rs` | 415 | coin-free IndexGather and IndexCoverGather (Alg. 3-4) | `[READ gather.rs:1-3]` |
| `vaba.rs` | 846 | IndexVABA (Alg. 5-6) | "Static n=3f+1, n<=16 ... every newly entered view uses fresh ASKS" `[READ vaba.rs:1-3]` |
| `acs.rs` | 330 | IndexACS (Alg. 7; the paper's Alg. 8, message-valued ACS on top of it, is not implemented) | "selector RBC + concrete IndexVABA, not an ideal callback" `[READ acs.rs:1]` |
| `vaba/byz.rs`, `byz_targeted.rs` | 2,541 | test-only Byzantine schedule harness | section 3.3 |
| `dzk.rs` | 1,191 | hash-based distributed degree proof, 2024/1666 Appendix B, compression u=2 | `[READ dzk.rs:1-7]` |
| `acss_id.rs` | 1,106 | bivariate ACSS with identified abort (2024/1666 §4.1-4.2) | `[READ acss_id.rs:1-5; docs/DZK-REFERENCE.md]` |
| `sh2t_id.rs` | 1,465 | verified degree-2f sharing Sh2t-Id (2024/1666 §6.1) | `[READ sh2t_id.rs:1-5]` |
| `triple_king.rs` | 1,743 | TripleKingDN Beaver-triple preprocessing (§6.2) | "Full accusation availability, dispute elimination/ACS, simulator and GOD MPC remain open" `[READ triple_king.rs:1-6]` |
| `field_network*.rs` | 1,842 | layered Beaver evaluation of a public Boolean circuit over GF(2^128) shares | |
| `private_send.rs`, `private_output.rs` | 955 | PrivSend (verifiable private send) and a recipient-only output | |
| `recipient_seal.rs`, `sealed_outbox.rs`, `../hybrid_kem.rs`, `../crypto_transit.rs` | 2,973 | hybrid X25519 + ML-KEM-768 capsules and key-epoch custody | section 5 |
| `consensus_wire.rs`, `transition_journal.rs`, `custody.rs`, `king_store.rs` | | canonical wire codec, crash WAL, one-use material anchor | |

Total 25,729 lines `[RAN wc -l src/*.rs src/vaba/*.rs]`; about 43% test code `[READ, doc claim
docs/review/2026-10-26-native-crates/private-backend.md:13]`.

**Does the code's description match the papers?** Yes on the model and the algorithm numbering, with
three stated departures, and the code is careful to say so:

- *Two predicates differ from the printed pseudocode.* "availability in IndexVABA means completed
  sharing, not external validity; prevote VALUE membership is distinct from broadcaster-ID membership.
  These source corrections do not automatically inherit all paper theorem statements"
  `[READ CONSTRUCTION.txt:122-129]`; `vaba.rs:4-13` gives the evidence: read literally, Alg. 6 line 11
  and Alg. 5 line 18 each lose termination in seeded schedules where the implemented predicates decide
  (tests `printed_predicates::*`).
- *A claimed erratum in the paper.* Lemma 4.5's cover set is printed as Y := union over honest i of
  IGValid_i "at the time when the first honest party outputs from the index gather" (I confirmed that
  wording at the paper's eq. (3)). The code argues the proof only establishes containment in the union
  of the honest *locally validated* sets Valid_i, which is larger, and exhibits a fault-free n=4
  schedule whose honest output contains an index in no honest IGValid at that instant (test
  `pinned::icg_cover_is_union_of_locally_validated_not_of_igvalid`, seed 100458)
  `[READ CONSTRUCTION.txt:131-150]`. I read the paper's proof: it does argue via "has not been locally
  validated yet", so the correction is consistent with the proof text `[INFERRED from reading both]`.
  Also Lemma 4.2's statement says "first honest party to output" where its proof uses the first honest
  party to send PREPARE (`CONSTRUCTION.txt:151-153`; printed wording confirmed). "Not yet reported to
  the authors" (`:149-150`).
- *No guaranteed output delivery.* The paper's Theorem 1 has GOD; the implementation does not: "No
  complete simulator, QROM/PQ AMPC theorem ... complete accusation availability/fault-elimination
  ACS/GOD construction, holder-private output or successor resharing is supplied"
  `[READ CONSTRUCTION.txt:34-39]`. A review found the consequence: "One malicious member stalls
  preprocessing forever ... ACS exists but selects nothing" `[READ, doc claim
  docs/review/2026-10-26-native-crates/private-backend.md:226]`.
- *Field size.* The paper's dZK uses an extension of size about 2^(n+kappa); the code uses GF(2^128) for
  everything and says "No uniform 128-bit soundness is advertised": at n=16, N=128, tau<=4 the
  accounting term loses about 27 bits before the query factor Q `[READ CONSTRUCTION.txt:208-212;
  docs/DZK-REFERENCE.md]`.

### 3.2 Fault and network model, as built

"Arithmetic is variable-time GF(2^128), static cumulative f<n/3, authenticated independent
confidential reliable party channels, SHA256 classical ROM and honest crash disks"
`[READ CONSTRUCTION.txt:34-36]`. Constructors enforce `n == 3f+1` and `n <= 16`
`[READ vaba.rs:184; asks.rs:148; gather.rs:57; field_network.rs:360]`. The channels are an assumption
with no implementation: the modules are pure transition state machines ("caller must persist event +
exact outbox BEFORE send", `vaba.rs:16-17`), and "No transport exists at all" `[READ, doc claim
review private-backend.md:17]`.

### 3.3 What is tested

- Seeded Byzantine schedule harness (`cfg(test)` only): n=4 f=1 and n=7 f=2, VABA and ACS,
  equivocation, forged votes, replay, fuzzed frames, adversarial leader choice ("chaos": a party picks
  its leader pseudo-randomly, modelling ranks wholly controlled by the adversary), view change, and
  safety-without-liveness runs `[READ vaba/byz.rs:1978-2047 test names; vaba.rs:164-180]`. Default
  sweep size is 12 seeds at n=4 and a third of that (minimum 2) at n=7 unless `BYZ_SEEDS` is set
  `[READ vaba/byz.rs:1918-1933]`: small.
- A constructed adversary pins the Gather ACK quorum n-f: lowering it by one or two yields three honest
  outputs whose intersection has 4 < n-f members `[READ CONSTRUCTION.txt:155-160;
  vaba/byz_targeted.rs:20-28]`.
- MPC path: one in-process secrecy check (`private_view.rs`): a curious holder logs 8,067 frames of a
  width-8 private adder; a simulator builds and runs two alternate input worlds; transcripts are
  byte-identical except two ROM-hidden frame classes. "It is not a simulator proof"
  `[READ docs/MPC-PROFILE-P2.md:58-67]`. Two planted leaks turn it red (`:69-74`).
- Crash recovery: `kill -9` of a child process mid-preprocessing recovers from disk with no new
  material allocation `[READ docs/MPC-PROFILE-P2.md:94-108]`.
- None of this is a statement about all schedules; the code says the tests "do not establish
  all-schedule safety or transfer the printed VABA theorem" `[READ CONSTRUCTION.txt:188-191]`. There is
  "No Lean specification of any protocol" `[READ, doc claim review private-backend.md:169]`.

### 3.4 Did it ever run across processes or hosts?

No. The executed MPC path is "four holders in ONE process ... driven through an in-memory queue", label
"single process, n = 4, static f = 1, no simulator, no GOD"; "no transport, no release admission, no
service, never deployed as one" `[READ CONSTRUCTION.txt:423-434; src/demo.rs:1-11]`. The only
cross-process element is the crash test's child process. VABA and ACS ran only inside the test harness
and are not on the MPC path (`review private-backend.md:267`). "No surface of the public demo exercises
this crate" (`:17`). "The native deployment join remains OPEN" `[READ CONSTRUCTION.txt:48]`.

### 3.5 Measured cost

Box burst-lane1, 24 threads, shared, load 40-49, one process simulating all four holders
`[READ docs/MPC-PROFILE-P2.md:76-92]`:
- width-8 private adder with transcript check: 2.7 s test wall;
- 153 ACSS inputs, 429 checked triple stocks, 13,716 AND tuples, 34,696 gates, 154 outputs: 313.8 s
  wall, 139.9 s user CPU, 266 MB peak RSS (271.7 s on a laptop). All 153 inputs dealt by one holder; a
  correctness diagnostic, not a secrecy check.

### 3.6 Which parts are post-quantum

- The agreement and sharing layer (Bracha, RA, ASKS, Gather, VABA, ACS, dZK, ACSS-Id, Sh2t-Id) uses
  only SHA-256 and GF(2^128) arithmetic: no public-key cryptography. That is the property the papers
  advertise as post-quantum. The implementation claims less: "SHA256 classical ROM", "no QROM/PQ
  claim" `[READ sh2t_id.rs:4; dzk.rs:5; CONSTRUCTION.txt:213-214]`.
- Party channels and recipient capsules use the hybrid X25519 + ML-KEM-768 suite (section 5).
- Native authority around it (source enrollment, call signatures) is Ed25519.

### 3.7 What it was for

Private computation as a kernel effect family: a sealed computation whose result goes to one recipient
and whose release needs separate authority. PROJECT.md hard invariants 10-11: "Computation and
disclosure are different effect families. Private computation is sealed by default; a later release
needs new authority and a causal link to an output commitment" `[READ PROJECT.md:114-116]`. The
kernel-side shape exists at semantic level only: `Assurance/MpcSealedCellExecution.lean` is a
three-party threshold-two declaration whose "agreement ... is deliberately only agreement of the
submitted, portal-checked party views. It is not malicious-MPC security" (`:17-25`); the PROJECT table
grades MPC "**S only**" `[READ PROJECT.md:304]`. The largest circuit run is the "Objective identity"
controller (a step of the Objective Bend machine), i.e. the target was private execution of world
programs, plus `Kernel/JointSimplexBinding.lean`'s `PrivateSuccessorCustody` plans. It was **not** the
sealed market (section 4.3) and not private rooms (section 4.1); neither depends on this crate
(`review private-backend.md:17`). Timeline: built 3-4 October 2026 in the push after ember raised the
13 October bar to include "traffic privacy and some kinda consensus/agreement"
`[READ, doc claim HISTORY.md:133, 256]`; cleaned up 27-28 October (51 commits, mostly deletions of
twins); nothing since except the fsync removal `[RAN git log -- native/private-backend]`.

### 3.8 Is it a candidate for pqois's DKG, beacon or release-share generation?

My assessment, `[INFERRED]` from the papers and the code unless tagged.

- **As a protocol family: yes, and it is the most relevant thing in the tree for a setup-free
  post-quantum chain.** 2024/677 gives agreement on a set of at least n-t parties who completed some
  action, from hashes alone, with no trusted setup and no signatures. Three uses:
  1. *Beacon.* Each validator deals an ASKS secret; ACS agrees on a set of dealers whose sharings
     completed; the secrets are reconstructed and hashed together. ASKS's commitment property fixes
     each secret (possibly a default for a malicious dealer) when the first honest party finishes
     sharing, and secrecy (Lemma 3.4, random oracle) hides it until reconstruction. Cost per output:
     one ACS, O(kappa n^3) bits, expected O(1) rounds. The paper itself only builds a *weak* leader
     election from this; a beacon is my composition, not their theorem.
  2. *Release shares without a DKG.* ASKS is literally "a dealer shares a random key s = H(0, p(0))
     that any t+1 holders can reconstruct", from one RBC of n hashes, n private shares and one RA. A
     proposer could seal its proposal under its own ASKS key and validators release their points when
     the round commits. That is proposer-sealing with hash-only cryptography. Limits: the threshold is
     t+1 (degree t), where L12 argues for 2f+1; a 2f+1 threshold needs degree-2t sharing, for which
     this tree's verified primitive is Sh2t-Id (heavier); cost is O(n^2) messages per dealing, so it
     is a per-proposal primitive and not a per-transaction one; and the dealer learns the key (fine
     for proposer-sealing, wrong for a chain-owned key).
  3. *Chain-owned key.* Summing ACSS-Id sharings of the agreed dealer set gives a degree-t sharing of
     a GF(2^128) element nobody knows. That is a distributed key for a symmetric or hash-based
     construction. It is **not** a threshold ML-KEM key: turning shares into ML-KEM keygen and
     decapsulation needs MPC over lattice arithmetic, and this stack's measured throughput (13.7K AND
     gates in 140 CPU-seconds at n=4, one process) is orders of magnitude short. pqtr-mpc is the
     place for that.
- **As code: a reference to read, not a component to import.** Recorded limits: n = 3f+1 exactly and
  n <= 16; static corruption; variable-time field arithmetic; SHA-256 where the rest of Mini rules
  cSHAKE256; printed predicates repaired without a transferred theorem; no GOD (one faulty member
  stalls preprocessing); no transport, and unbounded retention of future-view frames "pushed onto a
  transport that does not exist" (`review private-backend.md:230`); WAL fsyncs removed on 2026-10-31;
  never run on two hosts; default Byzantine sweep of 12 seeds; no formal model. What is reusable is
  the *knowledge*: the two predicate repairs, the Lemma 4.5 erratum, the quorum-lowering adversary,
  and the harness design (seeded schedules with safety oracles and a "literal printed predicate"
  mode). A pqois implementation of 2024/677 should start from those findings.

---

## 4. Other confidentiality work

### 4.1 Private rooms (client-side sealing): built, used in the demo path, devnet quality

`native/resource-client/src/{private,roomkey}.rs`; Lean laws `Kernel/PrivateRoomKeys.lean`,
`PrivateRoomWrapGrant.lean`. A room's content is sealed by the member's client; the node stores wraps
only `[READ docs/PRIVATE-CELL.md:7-15, 31-37]`.
- Envelope: XChaCha20-Poly1305 under a per-epoch room key, a blinded cSHAKE256 commitment, padding to
  64-byte multiples (`:17-22`).
- Key lineage: one founder; epoch certificates in a chain; founder-signed *release* record (a
  commitment to the wrap's exact bytes) lands in an earlier turn than the wrap, because "A wrap of an
  already-used key discloses it the moment it leaves the client, whatever the node later refuses"
  `[READ docs/PRIVATE-CELL.md:62-68; PRIVATE-ROOMS-DESIGN.txt:90-108]`. This two-phase "bind, read
  back, then disclose" order is a reusable pattern for any release-of-key protocol.
- Authority from pins, not from served state, exactly because there is one validator (`:53-60`).
- Stated residuals: the operator sees ids, epochs, sizes, who wrote when, and membership; an active
  operator can freeze a member on an old epoch ("a single server offers fork consistency at best");
  first contact is trust-on-first-use through the operator unless fingerprints are compared
  (`:74-82`).
- Post-quantum: wraps are hybrid X25519 + ML-KEM-768 (secure if either survives); "the signatures
  that authenticate founder, certificates and releases are Ed25519, so only the confidentiality of
  recorded wraps is post-quantum, not the authority of future ones" (`:80-82`).

### 4.2 Private (blinded) cells: statements and half the machinery; the ZK opening is not built

Blinded cells hide content from *narrowed readers*, not from the Host: "the Host already knows the
store and blinding; the adversary is another reader" `[READ docs/RATCHET-LOG-DESIGN.md:16-18]`.
Landed: receipt-event unlinkability statement and fix, private root format v2 over a keyed trie,
Keccak-f[1600] and cSHAKE256 as arithmetic systems over GF(2) with soundness and completeness (one
permutation is 38,400 AND gates), the opening relation `OpeningRel` sound up to a named collision
`[READ board/seats/privacy.md:20-60]`. Not built: "The opening circuit ... Not started; no partial
code exists" (`:71`), estimated about 10M AND for a field-scoped prefix (`:81`); the reference backend
(ZKBoo/KKW, MPC-in-the-head) has proofs "linear in ANDs, hundreds of MB at this size. Production needs
a SUCCINCT zero-knowledge argument" (`:86-90`); the repo's own FRI/sumcheck stack "is not yet a private
argument" (`:91-93`). A finding that matters for any chain with an archive: the fn archive "posts exact
durable record bytes: every signed ingress and every blinded cell's plaintext and blinding. A
deployment archiving to a public fn group has no hiding at all" `[READ docs/PRIVATE-CELLS-STATE.md:52-54]`.

### 4.3 Sealed market: a commit-reveal law, with the usual free option

`Kernel/SealedMarket.lean` is a sealed-bid uniform-price market as one cell's law: bids are cSHAKE256
commitments while `height <= close-1`, reveals until `revealEnd-1`, settlement after. Theorems: no
opening field moves while sealed; an admitted reveal opens its commitment; a fill never exceeds the
revealed quantity and "an unrevealed slot (quantity 0) fills nothing" `[READ
Kernel/SealedMarket.lean:1-38]`. Hiding of the commitment is "ASSUMED and used by no theorem here"
(`:35-37`). There is no threshold release and no MPC: a bidder who dislikes the revealed book can
decline to reveal. This is the exact gap pqois's round-bound release closes `[INFERRED]`.

### 4.4 Traffic privacy: one cohort mix survives; the channel stack was deleted

- A registered-cohort mix (`pq_mailbox.rs`, `cohort_tcp.rs`): four onion layers, each hybrid X25519 +
  ML-KEM-768, +1,192 bytes per layer; anonymity set W = 4; trusts a non-colluding registrar and one
  honest relay; the endpoint Host sees "the plaintext signed call and its result"; about 66 GB per
  member per 30 days at one 4 KiB epoch per second; "**Not post-quantum end to end.** ... Calling the
  stack post-quantum secure would be false" `[READ docs/TRAFFIC-PRIVACY-PROFILE-P1.md:14-65]`. Link
  enrollment in the mix does use the hybrid Ed25519 + ML-DSA-65 signer, both halves verified
  `[READ native/resource-client/src/cohort_tcp.rs:3, 391-415]`.
- Constant-rate broadcast channels (CHANNELS design): the Lean model and epoch record remain; "The
  native relay and member client ... were deleted on 2026-10-26 (874a0012c, 'traffic stack 1').
  Nothing in the demo runs a channel" `[READ docs/CHANNELS.md:20-24]`.

### 4.5 nanodregg: no hiding from the operator, by ruling

Section 9.

---

## 5. Post-quantum client cryptography

**Summary: key encapsulation is hybrid everywhere and in use; signatures are hybrid only at the edges;
neither Mini nor nanodregg ever admitted a post-quantum signature on a user call.**

- **KEM.** One implementation, `native/hybrid_kem.rs`: X25519 + ML-KEM-768 (AWS-LC), one cSHAKE256
  over both shared secrets and the full transcript; "There is no pure-X25519 and no pure-ML-KEM path"
  `[READ native/hybrid_kem.rs:1-24]`. Sizes: public key 1,216 B, ciphertext 1,120 B, secret is seeds
  (32 + 64 B) (`:33-45`). Used by room wraps, seed escrow, mix layers, recipient capsules. Older
  suites "refuse by name"; "NO DUAL PATH ... the old wrap code is deleted. Every private room is
  re-founded" `[READ docs/PRIVATE-ROOMS-DESIGN.txt:142-143]`.
- **Key custody decisions.** One 32-byte seed derives everything (Ed25519, X25519, the ML-KEM seed) by
  named cSHAKE256 domains `[READ docs/PRIVATE-CELL.md:38-40]`. "This key is the only copy ... If you
  lose it there is no recovery"; escrow to a sponsor is opt-in and "lets your sponsor sign as you"
  (`:86-91`). A member's signed key record carries a custody byte saying whether the key is a file on a
  shared box, "under the member's signature: it cannot be laundered" `[READ
  PRIVATE-ROOMS-DESIGN.txt:188-193]`. "Deliberate management lockout is permitted; do not add an owner
  recovery bypass" `[READ AGENTS.md:13-14]`. Signing consent: "A participant's signing key must not
  sign a preimage chosen by the operator"; custody re-derives the full expected bytes from its own
  retained request and an independently admitted prefix before releasing a signature
  `[READ docs/CLIENT-SIGNING-CONSENT.md:3-9]`. Rotation: a next-key possession frame; SDK-PQ recommends
  "a rotation never silently downgrades" (`docs/SDK-PQ.md:92-97`).
- **Signatures on calls.** The SDK signs hybrid Ed25519 + ML-DSA-65 (FIPS 204 via `fips204 =0.4.6`,
  pure Rust, deterministic variant): public key 32 + 1,952 = 1,984 B, signature 64 + 3,309 = 3,373 B
  `[READ docs/SDK-PQ.md:14-30; native/mini-sdk/src/signer.rs:7-18]`. But "**the Host does not admit a
  hybrid key yet**" (`docs/SDK-PQ.md:3-4`), and the code agrees today: admission requires
  `key.algorithm = ed25519Algorithm` and `key.publicKey.length = 32`
  `[READ Compiler/CredentialSignatureAdmission.lean:65, 145-146]`, and the native verifier crate
  contains no ML-DSA `[RAN grep -i 'mldsa|ml_dsa|fips204|hybrid' native/credential-signature-verifier]`.
  SDK-PQ lists five layers the Host must change and notes it forces a re-genesis (`:40-97`).
- **The cautionary finding.** nanodregg's review of Mini: "its SDK signed under
  `MINI/SDK/HYBRID/ML-DSA-65/v1`, the verifier's comment said Lean's
  `CredentialSignatureIO.combineHalves` decided the conjunction, that function did not exist, and
  `verify-mldsa` had no caller: the ML-DSA half was verified NOWHERE on the Lean path"
  `[READ nano:decisions/client.md:137-140]`. nanodregg then considered hybrid for its own log and
  closed it: "CLOSED: pure Ed25519 is deployed ... The hybrid alternative was not selected" (`:151`).
  Its argument for hybrid is the one a permanent chain cannot dodge: "The log is permanent and
  followers re-verify it forever; a signature scheme broken later ... lets anyone forge history a NEW
  follower would fold" (`:127-128`).
- **Where ML-DSA really runs.** In the agreement helper: every replica signs with ML-DSA-65 and "A
  certificate is a quorum of distinct ML-DSA-65 signatures on one COMMIT statement"
  `[READ docs/GENERIC-SIMPLEX-NATIVE.md:27; native/joint-agreement-crypto/src/main.rs:3, 44-48]`. So a
  certificate is a list of 3,309-byte signatures: about 9.9 KB at n=4, about 222 KB at n=100 with a
  67-signer quorum `[INFERRED arithmetic]`. Not compact.
- **What a signed call costs (measured, Ed25519 path).** `[READ, doc claims]` After the October
  clean-up on the build host: one Host operation through the public relay 0.60 ms; Host work per operation 4-5 ms
  (key status), 6 ms (signed read), 1-2 ms (challenge), "against a bar of about 1 ms"
  (`docs/EXORCISM.md:107-113`); a `submit` shell line 439 ms, a signed read 120-170 ms end to end
  (`:68-74`); birth submit about 600 ms and growing with height (`board/RULINGS.md:6`). Through four
  agreement replicas on one host: 440-600 ms per call (`docs/GENERIC-SIMPLEX-NATIVE.md:613-615`).
  nanodregg, Ed25519 verified in Lean: about 0.4 ms per verify, at most 16,448 verifies per follower
  open (`nano:decisions/host.md:555`). **No measurement of ML-DSA verification cost on an admission
  path exists in either tree**, because it never ran there; nanodregg's note says its estimate is
  "from published benchmarks I have not re-measured" (`nano:decisions/client.md:132-134`).
- Stated trust difference: Mini's `fips204` is not Lean-verified, where breadstuffs derived its ML-DSA
  key through a Lean-verified keygen core `[READ docs/SDK-PQ.md:36-38]`.
- SSH: "Post-quantum ssh key exchange stays" `[READ board/RULINGS.md:32]`.

---

## 6. Membership, migration, multi-node

- **Validator membership change: not built.** Committees are fixed. `GenericSimplexReconfig` is
  ResearchWip-only; "Full dynamic reconfiguration and `ReadinessSafety` remain unproved"; under
  n = 3f+1 every growth fails the churn bound and needs a readiness rule `[READ GENERALIZE.md:120-126]`.
  Private-backend successor resharing: "Actual successor recovery/rekey is UNCONSTRUCTED"
  `[READ CONSTRUCTION.txt:116-120]`.
- **Member (user) membership.** Enrollment is a sponsor-admitted key with a funded account; "No faucet,
  no exempt class. Every turn pays the pinned tariff"; "`join` runs where the sponsor is"
  `[READ docs/FLEET-MIGRATION.md:33-40]`. This document is about moving another contributor's fleet
  tool from the first system's signer to Mini's; it also records a real double-commit bug from a
  mismatched reply shape (the caller re-sent while "two turns committed", `:107-112`), fixed by
  answering retries with the original receipt.
- **World migration is re-genesis plus re-authoring, by design.** "A Store is pinned to its Host image,
  so moving the demo onto a new Host means a new genesis" `[READ docs/WORLD-MIGRATION.md:3-4]`. What
  carries: keys, subjects and balances exactly; rooms, messages, documents "by re-authoring" as their
  authors in the old height order (`:58-71`). What cannot: "Hashes, heights, world roots, receipts,
  event and transaction ids, and capability, account and cell ids. These belong to a genesis"; history;
  and pay claims, because "The memo of a mainnet payment pins the old Host and config" (`:105-120`).
  nanodregg made this a law: "Old SHAPES refuse to load; STATE may be carried only by re-genesis from
  a checked export ... history is never carried, only state" `[READ nano:CHARTER.md:52-56]`.
  For a public chain this is the lesson to invert: Mini could re-genesis freely because nothing
  external depended on its ids; the one external dependency it had (a mainnet payment memo) already
  could not be carried.
- **What crossed nodes.** Only (a) the four local agreement replicas, and (b) the fn NNTP transport
  experiments: Mini extracted, verified and consumed signed packages posted through an fn node, with
  detached Ed25519 and ML-DSA-65 signatures, in two-Store runs `[READ, doc claim
  docs/FN-E2-B3-NATIVE-2026-09-24.md:111-125; docs/FN-CONSUMER-E1.md:148]`. fn was "adopted Sep 26 as
  ... a semi-untrusted transport for Mini" and is "not part of this demo" `[READ, doc claim
  HISTORY.md:434; README.md:152]`. I read the FN documents only far enough to say this.
- `docs/DEPLOYMENT-MANIFEST-JOIN.md` is not about node membership: it is the rule that a deployment
  manifest proves closed references and "does **not** prove that any controller exists" (`:9-12`).

---

## 7. Rulings a new chain should inherit

Each with path and line. "E" = ember's words or decision (as recorded by an agent unless noted);
"A" = agent-authored; "C" = enforced by code/theorem.

| # | Ruling | Source | Who |
|---|---|---|---|
| R1 | "the derived path is the *only* path ... Nothing lands beside; everything replaces." and law 13 "delete the twin — the only move that changes the authorship count" | `ATLAS.md:63-64, 228-231`; `CLAUDE.md:15-18` | A, compiled from a six-lane reading of breadstuffs (`ATLAS.md:3-5`); the founding brief is E (`HISTORY.md:35`) |
| R2 | Law 1 "Naming is faking. A `class`/`def : Prop` hypothesis is an assumption `#assert_axioms` cannot see" | `ATLAS.md:185-189` | A |
| R3 | Law 2 "A keystone that can't exhibit both poles doesn't compile" (satisfiable + teeth + premise inhabitation) | `ATLAS.md:190-195`; `PROJECT.md:148-150` | A |
| R4 | Law 3 "Model the deployed field from line one"; law 4 "Bound ≠ forced, as types" | `ATLAS.md:196-202` | A |
| R5 | Law 5 "One executable tower ... instance in the CI closure or it doesn't exist"; law 6 "Wire-first ... land the capability and its wire in the same commit" | `ATLAS.md:203-209` | A |
| R6 | Law 10 "Refusal must be loud"; law 12 "Bind the policy term, not the decision bit" | `ATLAS.md:220-221, 225-227` | A |
| R7 | Law 14 "Quote the pessimistic number of a pair. State covered scope in the same sentence as the claim"; "Proven parameters only — zero conjectures on the label" | `ATLAS.md:232-234`; `CLAUDE.md:26-27` | A |
| R8 | Law 16 "One lane can hold it ... size target is also a *process* target" | `ATLAS.md:238-240` | A |
| R9 | Law 17 "Never slower over time. Per-operation cost is at most O(log n) in accumulated history and state" | `ATLAS.md:241-245`; binding on every seat at `board/README.md:44` | A, after a measured wound on 2026-10-28 |
| R10 | Decisions (ember, 2026-08-06): no `verifyBatch := model` and no named soundness carrier; "survey the literature for a proof system we can OWN" with recursion as a hard requirement; hyperedge-as-primitive approved | `ATLAS.md:296-309` | E, as recorded |
| R11 | "Lean owns semantics and admission; Rust provides the physical client and custody boundary"; "there is absolutely NO semantics for rust"; native success "returns bytes, never a verdict" | `AGENTS.md:10-12`; `HISTORY.md:67, 243`; `docs/decisions/2026-08-09-rust-native-authority.md:8-27` | E (the quote), A (the decision text) |
| R12 | A commit certificate is a witness for **ordering**, never for **authorization**: `commit_never_witnesses_authorization`, `authorization_never_rendered_as_witness` | `Kernel/AgreementEvidenceRegime.lean:1-27, 97-104, 117-128` | C (theorems, axioms asserted) |
| R13 | "An intent/admission receipt is not proof that external I/O happened"; exactly-once of a physical effect is a property of the target, in three classes | `PROJECT.md:117-130` | A |
| R14 | "Computation and disclosure are different effect families. Private computation is sealed by default; a later release needs new authority and a causal link to an output commitment" | `PROJECT.md:114-116` | A |
| R15 | "Causal history retains entry identity and occurrence; height alone is not finality"; "Roots precede challenges"; "Every failure term names its event, coin space, and bound" | `PROJECT.md:134, 142-143` | A |
| R16 | Lost reply: the client keeps the exact bytes; retry returns the original outcome; "the world records the effect once". "Preserve admitted-history, current-authority, exact-preimage and uncertain-reply semantics when optimizing" | `README.md:10-12`; `AGENTS.md:24-26` | A |
| R17 | "Existing grants face current rules; policy revision is distinct from revocation. Deliberate management lockout is permitted; do not add an owner recovery bypass." | `AGENTS.md:13-14` | A |
| R18 | Hashes: "cSHAKE256 (SP 800-185, Keccak) for roots, cell digests and kernels; KMAC256 for keyed uses ... No algebraic hash (Poseidon2) for roots: every write would pay it natively, and an opening must verify against the root, so the root's hash fixes the circuit ... to make openings faster, change the proof system, not the root hash." | `board/RULINGS.md:22-26` | A (root seat); the file is "root writes, ember overrules by editing" (`:1`) |
| R19 | "Snapshots, never genesis replays; we trust the storage device." | `board/RULINGS.md:15` | A/root, standing |
| R20 | "Confine even our own code" (least privilege for the project's own services) | `board/RULINGS.md:34` | A/root |
| R21 | "No proof system in Mini's admission path" (2026-10-01); "Today Mini admits by proof: never"; the admission bar a proof carrier must clear (a quantified-adversary theorem in bits of work at the parameters that run) is written before any carrier exists | `HISTORY.md:123, 255`; `docs/ZK.md:3-4, 37-50` | E as recorded; A |
| R22 | "Performance is published, never a gate" | `docs/COORDINATION-2026-10-27.md:21-22` (attributed "ember, 2026-10-27"); `CLAUDE.md:28` | E as recorded |
| R23 | "we only need the TOPLEVELMOST theorem to be nonvacuous"; "Stop it. This microfixation on 'each statement individually refutable' is WASTING TIME" | `HISTORY.md:222-223, 274`; `CLAUDE.md:21-22` | E (quoted) |
| R24 | "always fix-forward instead of reverting"; "we prefer rewriting because just updating/appending tends to grow lots of crap" | `HISTORY.md:70, 241, 260` | E (quoted) |
| R25 | Hybrid only, no dual path: "There is no pure-X25519 and no pure-ML-KEM path"; older suites "refuse by name"; and for signatures, never "a downgrade labelled hybrid": "The SDK signs hybrid; the Host refuses to admit a hybrid key record today ... that refusal is the correct state ... Do not relax it to Ed25519-only verification." "Ember prefers PQ/hybrid." | `native/hybrid_kem.rs:13-15`; `docs/PRIVATE-ROOMS-DESIGN.txt:142-143`; `docs/SDK-PQ.md:3, 108-113` | C; A; E's preference as recorded |
| R26 | Followers re-derive: "follow must re-run the receiver on every logged event" (a follower that only folds turns trusts the writer) | `nano:decisions/protocol.md:93-106` | A, ruled by nano's root 2026-10-16 |
| R27 | "One of everything ... A second shape of an existing thing is a defect, not a transition"; "Refusals by name ... 'uncertain' is a real outcome"; "Size is a ratchet" | `nano:CHARTER.md:49-56, 100-101, 120-122` | A (root), under E's charter instruction (`:3-4`) |
| R28 | "Decisions are examined, then re-examined": each with a critique and a meta-critique ("an estimate mistaken for a constraint, a phase ordering chosen to avoid a hard part") | `nano:CHARTER.md:111-115`; cf. `ATLAS.md:235-237` (law 15) | A |
| R29 | Authority from pinned keys, not from served state, while there is one validator; and the release order "bind, read back, then disclose" | `docs/PRIVATE-ROOMS-DESIGN.txt:10-12, 90-108` | A |

**One ruling pqois should examine, not inherit: "No fsync anywhere."** "Ember's ruling: no file,
directory or Store write is a durability point, the Store's commit at receipt time included; permanence
comes from certification and checkpoints" `[READ docs/EXORCISM.md:32-33; board/RULINGS.md:14]`; commit
`2b206eb7e` says "On ember's word". It was made for a single-Host demo where 207 fsyncs cost 4.0 s of a
3.9 s line (`docs/EXORCISM.md:14`). The same commit removed every sync from the agreement helper's vote
journal, whose doc comment had read "Every acknowledged append is fsynced" `[RAN git show 2b206eb7e --
native/joint-agreement-crypto/src/session.rs]`. On one host that costs nothing. In a multi-host BFT
chain a validator that loses its last vote in a power cut can vote twice, so amnesia must either be
prevented or counted inside f `[INFERRED]`. nanodregg, eleven days earlier, kept `F_FULLFSYNC` and
measured that a whole-World encode "is 25–35× cheaper than one fsync" `[READ nano:README.md:54;
nano:CHARTER.md:88-89]`. The two trees disagree; the later ruling is Mini's.

---

## 8. What was abandoned, and why

`[READ, doc claim docs/review/2026-10-26-history/HISTORY.md]` unless tagged otherwise.

| What | When | Why, as recorded |
|---|---|---|
| The 10% size budget (about 290K lines) | never held; 1.69M tracked lines by 26 Oct | "minidregg grew beside breadstuffs"; the budget "has never been amended" (`:19-22, 283-285`) |
| The owned proof system (Loom, renamed Selvage) as part of admission | built Aug 7-14; research-only from 1 Oct | proven headline 55 bits, "120 bits exists only as a parameterization" (`:65`); on 10 Aug all four cell schemas were found to admit no materializer, "so a whole class of theorems was vacuous" (`:72`); a module quantified over a type proved empty was deleted on 30 Sep `[READ PROJECT.md:357]`; a carried lemma shape (Polishchuk-Spielman as stated) was refuted `[READ docs/decisions/D-0006-...md:1-25]`; the FRI capacity-regime "conjectured 130" was identified as the withdrawn regime `[READ Assurance/TwoRegimeQueryBudget.lean:12-40]` |
| Rust mirrors of Lean semantics | deleted 9 Aug | ember: "why did we start having rust *mirrors* of this functionality" (`:67`) |
| The 13 October launch with traffic privacy and agreement | evaporated | the bar "grew from 'two friends + one hosted Hermes over ssh' to a worldhost with traffic privacy, consensus ..." while the gate hardened; Mini was dark that week (`:300-302, 392-396`) |
| Distributed operation | never left one host | the four-replica mesh stalled on its third record: one drive iteration took 15-27 s against a view timeout `[READ docs/GENERIC-SIMPLEX-NATIVE.md:817-825]`; liveness unproved; reconfiguration research-only; nanodregg ruled multi-node agreement out of scope (section 9) |
| The MPC backend's join to the native Host | never done | "native source v2 gateway/205 authority is still open" `[READ CONSTRUCTION.txt:206]`; reduced on 27 Oct to a research-labelled in-process door (`:423-434`) |
| Constant-rate channel relay and client | deleted 26 Oct | "traffic stack 1" `[READ docs/CHANNELS.md:20-24]` |
| Hybrid signatures in admission | never enabled (Mini); closed as Ed25519 (nano) | section 5 |
| Zero-knowledge selective opening of blinded cells | circuit not started | reference backend proofs would be hundreds of MB `[READ board/seats/privacy.md:71, 86-90]` |
| The coordination dial and the four-tier finality ladder as live admission | built as Lean, zero consumers | section 2 |
| Batched deploy behind a composed gate (DEPLOY-3) | "NOT EXECUTED" | "batch → gate on the whole batch → gate red → batch grows" (`:396`) |
| Rip-and-tear of Mini in place | became nanodregg (16 Oct) | "every unit of work was priced by an apparatus that made deletion the costliest act; agents defaulted to turning 'cut' into new obligations" (`:417-423`) |
| Games; helm | skipped at founding; retired 4 Sep | `ATLAS.md:312`; `:53` |
| Per-landing gates, censuses, known-red ledgers | deleted 27-28 Oct | 61% of 222 lane-hours spent waiting; "the gate never grows ahead of the surfaces" `[READ docs/COORDINATION-2026-10-27.md:27-31]` |

The process finding that outlives the code: "The real cuts that did happen were small, concrete and
named by ember ... Each had a list of things to remove, not a goal to simplify" (`HISTORY.md:367`), and
the one project that shipped continuously had "one owner session, no composed gate" and no migrations
(`:27`).

---

## 9. nanodregg: what it decided about ordering, replication and consensus, and why single-writer

- **Scope ruling (ember, 2026-10-21, quoted in the charter):** "we agree that nano has nothing to do
  with proof systems, host-hiding, or multi-node agreement." `[READ nano:CHARTER.md:16-17]`. It is "a
  single-node vat with one writer per Store, members who consent by re-execution, and an operator who
  sees every byte" (`:19-20`).
- **Why:** "This one is chosen because each excluded part is a measured failure of the trees before
  it: breadstuffs' soundness apex vacuous at BabyBear, minidregg's empty proof slot, an agreement mesh
  with one host." (`:43-45`). And ember, as quoted: nano is "an exercise and way to gather
  requirements"; "the semi-trusted vat prototype" `[READ, doc claim HISTORY.md:205-207]`.
- **Ordering:** "One writer orders a World's history. Members check its proposed history"; step count
  includes admitted turns *and recorded refusals*; height advances only with admitted turns
  `[READ nano:docs/TRUST.md:3]`.
- **Replication:** followers re-derive every turn from its signed request (R26). "Replication of a
  World's writer by agreement is a planned, priced phase that keeps one decided log per World; liveness
  is measured, never proved. Merging divergent histories of one World is refused: a fork is a new
  World." `[READ nano:CHARTER.md:35-37]`. Cross-World protocols run "on receipts checked against held
  heads; it has no atomic cross-World commitment" (`:34-35`).
- **Fork evidence without agreement:** members sign attestations of heads and post them; "These
  mechanisms expose incompatible histories when evidence is compared; they do not make multiple writers
  agree." A genesis can name certifiers and a threshold; `Head.certified` checks distinct listed
  signers; but "the deployed Store has no certificate producer" `[READ nano:docs/TRUST.md:9-13]`.
- **Hiding:** ruled out for v1. "the operator is a trusted vat → ... no blinding; host sees every byte;
  stated with its threat model; the member-sealing design (b2) pre-committed behind its trigger"
  (ember, 10-18, as recorded) `[READ nano:decisions/protocol.md:86-89]`. Trigger: "The first World in
  which a member who is not the operator writes, from a device that member controls, content they would
  not show the operator."
- **Signatures:** pure Ed25519, hybrid considered and closed (section 5).
- **State of it:** 22 conformance rows against the real host over sockets, kernel simulation of 64 seeds
  at deployed parameters, "no deployment exists" `[READ nano:README.md:40-63]`. By 26 October ember
  wanted to "upgrade to actually metamodelling agreement ... so that we can start scaling nanodregg
  towards minidregg ambitions" `[READ, doc claim HISTORY.md:227]`; the tree's last commit is the next day.

---

## 10. What pqois should reuse, learn, avoid

| Item | Verdict | Why |
|---|---|---|
| `World`/`Turn`/`admit` shape: typed cells, guarded patches, explicit read footprint, nullifier set, fail-closed single function, named refusals | **Reuse the design** | It is proved to be what the Host runs (`host_submit_is_step`), and the footprint (`Turn.footprint`, plan binding with `footprintStale`) is the conflict relation pqois needs. Restate it; nano's law 11 says restate from the theorem, do not copy. |
| A global system cell written by every turn (journal, head, height clock, meter) | **Avoid as is** | It makes every turn conflict with every other. Owned-object fast paths need per-object versions, a per-payer meter, and a clock that is not the single log's height. |
| Receivers decide authority; `admit` does not; followers re-derive from the signed call | **Reuse** | Order signed calls, not turns; every replica derives the turn. This is already the shape of "execute after ordering". |
| Recorded refusals as steps (nano), "Rejection has no post-state unless explicitly modeled as a charged committed effect" (`PROJECT.md:110`) | **Learn; decide early** | With execution after ordering, an ordered call that then refuses must be charged or the chain is free to spam. |
| `Pred.CoordinationDial` and the tier ladder | **Learn (and finish, or drop the claim)** | A sound classifier for "this guard needs no ordering" exists with its negative teeth (a debit ceiling forces ordering; `any` is non-confluent). It was never consumed in two systems. |
| 2024/677 hash-only ACS / ASKS / cover gather | **Adopt as the candidate for setup-free beacon and proposer-sealed release; reimplement** | Post-quantum by construction, no setup, O(kappa n^3), expected O(1) rounds. The tree holds two predicate repairs and one erratum pqois would otherwise rediscover. |
| `native/private-backend` code | **Avoid importing** | n <= 16, n = 3f+1 only, variable-time, no transport, no GOD, never multi-host, small sweeps, no formal model. |
| The Byzantine schedule harness design (`vaba/byz.rs`): seeded schedules, safety oracles, a mode that runs the literal printed predicate, quorum-lowering mutants | **Reuse the method** | It found real defects in a published protocol's pseudocode. |
| `hybrid_kem.rs` combiner (both secrets and the whole transcript into one cSHAKE256; seed-derived keys; refuse old suites by name) | **Reuse** | In use across four consumers, known-answer tested. Check the seeded ML-KEM known-answer test runs in whichever crate owns it (the review found it ran in only one). |
| Hybrid signatures on user calls | **Learn** | Both trees signed hybrid at the client and verified Ed25519 only. pqois must have the two flipped-half refusal rows against the real verifier from day one (`nano:decisions/client.md:140-142`). |
| ML-DSA-65 signature lists as certificates | **Avoid** | 3.3 KB per signer. |
| Commit-reveal sealed market | **Learn** | Clean law-level theorems; the non-reveal option is the motivating gap for threshold release. |
| Private-room release order (bind commitment, read back, then disclose; dead drafts burn their epoch) | **Reuse the pattern** | Any key release has the same "a ciphertext that left custody cannot be unsent" problem. |
| Re-genesis as the migration story | **Avoid for a public chain; learn the constraint** | Ids, heights, receipts and external payment memos do not carry. A chain needs versioned formats that load, which nano's law 1 forbids. |
| "No fsync anywhere" | **Do not inherit without a decision** | Section 7. |
| Commit certificate = ordering evidence only (R12) | **Reuse** | It keeps "the committee agreed" from being read as "the change was authorized"; it is the typed form of the external-judge question. |
| Process: one owner per layer, decisions with critique and meta-critique, size ratchet, no composed gate ahead of the surfaces, name the kill list | **Reuse** | The record of what stopped the previous two systems is specific and measured. |

---

## 11. Answer to the cold question

*What does minidregg (and nanodregg) have for confidentiality, post-quantum client cryptography, the
admission/execution model, and membership or migration; how far did each get; which rulings bind pqois?*

- **Confidentiality.** Three separate things, at three depths. (1) Private rooms: client-side sealing
  with founder-signed epoch keys and hybrid X25519 + ML-KEM-768 wraps; built, unit-tested, used on the
  single-validator demo; hides content from the operator, not metadata; Ed25519 authority. (2) Blinded
  private cells: hiding from other readers (the Host knows everything); statements, a private root
  format and Keccak/cSHAKE circuits landed; the zero-knowledge opening circuit was never started.
  (3) The MPC backend: a real implementation of hash-only asynchronous agreement (2024/677: ASKS, cover
  gather, VABA, ACS) and asynchronous MPC pieces (2024/1666: dZK, ACSS-Id, Sh2t-Id, TripleKing) over
  GF(2^128), n <= 16, static f < n/3; it executed a private adder among four holders in one process and
  passed a curious-holder transcript check; it has no transport, no guaranteed output, was never joined
  to the Host and never ran on two machines. nanodregg ruled hiding from the operator out.
- **Post-quantum client crypto.** Hybrid KEM everywhere and working. Hybrid Ed25519 + ML-DSA-65
  signatures exist in the SDK and in the traffic-mix enrollment, and ML-DSA-65 alone signs agreement
  votes; but the Host admits Ed25519 keys only, and nanodregg considered and closed hybrid. No
  admission path in either tree has ever verified a post-quantum signature on a user call.
- **Admission/execution.** One Lean function over a map of typed cells, with guarded patches, read
  footprints, nullifiers, a meter and named refusals; proved to be what the deployed Host executes;
  serialised by a single ordered append with compare-and-swap; one total order per world. A classifier
  for coordination-free guards exists and is unused. The dominant operational lesson is law 17: cost
  must not grow with history, and it repeatedly did.
- **Membership/migration.** User membership is sponsor enrollment with paid turns. Validator membership
  change does not exist outside a research library. Migration is re-genesis plus re-authoring; ids and
  history never carry.
- **How far, in one line:** a proved single-sequencer kernel with a working demo for six weeks, an
  agreement engine that ran as four processes on one host, and a privacy stack whose strongest piece is
  a paper-faithful in-process reference.
- **Rulings that should bind pqois:** R1 (nothing lands beside), R3 (both poles), R5 (one executable
  tower, wire-first), R7 (pessimistic number, proven parameters), R9 (never slower over time), R11
  (Lean decides, native returns bytes), R12 (certificate orders, does not authorize), R14 (computation
  and disclosure are separate effects), R16 (exact-retry semantics), R18 (cSHAKE256 roots, no algebraic
  root hash), R25 (hybrid with no dual path and no mislabelled downgrade), R26 (replicas re-derive from
  signed calls), R28 (critique and meta-critique). "No fsync anywhere" should be re-decided.

---

## 12. What contradicts or strains the pqois sketch

1. **"Owned objects need no total order."** Mini's representation gives every turn a write to the
   system cell and uses the single log's height as the clock and the validity window. The footprint
   machinery supports the idea; the state layout does not. The dial's own tooth says value with a floor
   forces ordering, so an "owned" balance is only order-free while exactly one key can debit it.
2. **"Asynchronous execution after ordering."** Mini admits before it orders (the proposer admits,
   each replica validates at its verified tip), and a stale pre-state is a refusal with no post-state.
   Ordering first changes what a refusal is and who pays for it.
3. **"Hash-based votes and compact certificates."** The existing certificate is a list of ML-DSA-65
   signatures; the only hash-only agreement in the tree (2024/677) has no transferable certificate at
   all, by design: it replaces signatures with reliable broadcast and agreement, which is O(n^2)
   messages per broadcast. Hash-only and compact-transferable pull in opposite directions.
4. **"Accountability with an external judge."** Mini's agreement helper keeps two evidence regimes,
   ML-DSA signatures and pairwise HMACs (`joint-agreement-crypto/src/main.rs:26-45`); MACs are not
   third-party-checkable, and the transferable COMMIT witness lives only in ResearchWip
   (`docs/GENERIC-SIMPLEX-NATIVE.md:8-10`). And R12 limits what any certificate proves to a judge.
5. **"Chain-owned threshold keys" and a beacon from released keys.** Nothing here ever generated a
   distributed key. The route this tree suggests is hash-only (ASKS/ACSS over GF(2^128)), which yields
   a beacon and per-proposer release keys but not a threshold ML-KEM key.
6. **Durability.** The no-fsync ruling versus a validator's obligation to remember its vote.
7. **Scale of ambition versus record.** nanodregg's charter treats proof systems, host-hiding and
   multi-node agreement each as "a measured failure of the trees before it". pqois proposes multi-node
   agreement plus sealing plus threshold keys at once. The record says the pieces that shipped were the
   ones with one owner, a fixed bar and continuous deployment.

---

## 13. What I did not read

- The agreement engine itself (`Kernel/GenericSimplex*.lean`, `FinalityGate`, `ReplicatedSettlementFinality`,
  most of `docs/GENERIC-SIMPLEX-NATIVE.md` and `docs/DISTRIBUTED-DESIGN.md`): L23's lane. I read only the
  status and deployment paragraphs cited above.
- Rust bodies beyond headers and constructors for `acss_id.rs`, `sh2t_id.rs`, `dzk.rs`, `triple_king.rs`,
  `field_network*.rs`, `sealed_outbox.rs`, `private_send.rs`, `reconstruction.rs`; I read `vaba.rs`
  lines 1-260 and the harness's structure and test names, not every schedule.
- Lean bodies of `Kernel/Private*.lean`, `Kernel/Joint*.lean` (headers and imports only),
  `Assurance/PerSlotKeyConfinement.lean`, `Assurance/TwoRegimeQueryBudget.lean` (headers),
  `Kernel/World.lean` past line 760 (declaration index only).
- `docs/RATCHET-LOG-DESIGN.md` beyond its decision section; `docs/AUTHORITY-CELL-LAYOUT.md` beyond the
  problem and layout; `docs/ZK.md` beyond Part 1's first clause; `docs/PRIVATE-CELLS-STATE.md` past line
  110; `docs/COORDINATION-2026-10-27.md` sections 3-7; the FN documents beyond grep hits;
  `docs/review/.../private-backend.md` sections 4-6 beyond grep hits and its two shard files.
- `board/seats/*.md` other than `privacy.md`; `docs/decisions/D-0001`, `D-0002`, `D-0005`.
- nanodregg: `DECISIONS.md` (frozen ledger), most of `decisions/*.md` (I read CLIENT-11, PROTOCOL-3,
  PROTOCOL-4, the headings of `protocol.md`, and grep hits), `proposals/`.
- 2024/677 §5-6 pseudocode line by line (I read definitions, Lemmas 3.2-3.4, 4.2, 4.5, 5.1, 5.4, 5.5,
  the overview and the evaluation prose); 2024/1666 beyond the abstract, Theorem 1, §3 and the section
  structure. I did not verify the Lemma 4.5 counterexample by running the test.
- No session transcripts: every ember quotation is second-hand through `HISTORY.md` or the charters.

## 14. Files added to paperbin / WANTED

None added. Both cited papers are already in the ePrint mirror
(`~/archive/IACR-eprint-mirror/2024/677.pdf`, `.../2024/1666.pdf`) and are not in paperbin.
Text extracts are in `C-work/` (`2024-677.txt` layout, `2024-677-flow.txt` reading order,
`2024-1666.txt`). Nothing appended to WANTED.md. No web searches were made.
