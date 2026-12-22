# 02. Consensus and finality: subquadratic and sampling-based protocols

2026-12-21. Survey lane B of the L1/L0 landscape. Read-only; nothing was built or run except one public RPC query (Avalanche validator list) and web fetches.

Tags: `[READ source, place]` = I read that text; `[READ abstract]` = abstract or first page only; `[READ via X]` = X's description of an older paper I did not open; `[SEARCH]` = search-result snippet, page not opened; `[RECALL]` = my memory, unchecked; `[INFERRED]` = my reasoning; `[RAN]` = a command I ran. Paper files are in the scratch directory listed in §15 unless a paperbin or mirror path is given. "ePrint Y/N" means `~/archive/IACR-eprint-mirror/Y/N.pdf`.

What the earlier lane already covers, and I do not redo: the Simplex family, DAG BFT, multiple proposers, Alpenglow and Quantumglow, post-quantum votes and certificates, accountability. See `~/dev/pqois/docs/prior-art/report.md` §5.1 to §5.3 and notes `D1`, `E`, `F` in the same directory.

---

## 0. Answers in brief

**The cold question: is there a known way to reach Byzantine agreement among a very large set with far less than n² communication, under post-quantum assumptions, and what does it give up?**

Yes, on paper, in three different ways. None is deployed with post-quantum cryptography, and each gives up something pqois currently assumes.

1. **Polylogarithmic bits per party, everyone agrees, static adversary, synchrony.** Fernando, Gelles and Komargodski (ITCS 2024; journal version October 2026) give Byzantine agreement, broadcast and leader election where every party sends poly(λ, log n) bits in polylog(n) rounds, tolerating a (1/3 − ε) fraction of *statically* corrupted parties, assuming a PKI, a common reference string and the hardness of LWE `[READ LIPIcs.ITCS.2024.46, abstract and Thm 1.1]`. Boyle, Cohen and Goel get the same shape from one-way functions alone (Lamport signatures) if the PKI is generated honestly by a trusted party, or from collision-resistant hashes plus SNARKs with linear extraction in a bulletin-board PKI `[READ ePrint 2020/130, §1.1, Thms 1.1, 1.3, 1.4]`. It gives up: adaptive security, partial synchrony, practicality (batch arguments from LWE and recursive proofs), and it is one-shot agreement built on a communication tree whose original analysis was found incomplete and repaired in 2025 `[READ ePrint 2025/1016, abstract]`.
2. **Õ(√n) bits per party, adaptive adversary, no computational assumption at all.** King and Saia: synchronous, private channels, memory erasures, fewer than (1/3 − ε)n adaptive corruptions, polylog rounds, success with probability 1 − 1/n^c `[READ paperbin 2010-king-saia…1002.4561, §1.1 to §1.3, §4 to §6]`. Information-theoretic, so post-quantum as long as the private channels are (ML-KEM). It gives up: partial synchrony, deterministic safety, and it is a theory protocol with polylog factors like log⁹ n `[READ ePrint 2026/998, Table 2 row KS11]`.
3. **Sublinear number of speakers per round (sortition), adaptive adversary, partial synchrony.** Chen–Micali/Algorand, and Abraham et al. without erasures: a random committee of λ speakers per step is elected privately by a VRF; total communication is n · λ · polylog, and every node still *receives* λ messages per step `[READ arXiv 1805.03391, §1, Thm 2, §4.2]`. Hash-based and lattice VRFs exist (about 3 KB and 5 KB proofs against 80 B) `[READ ePrint 2021/302, Table 1]`. It gives up: resilience drops to (1/3 − ε) with ε set by the committee size; the committee size is fixed by the security level and not by n (2,000 to 10,000 in Algorand `[READ ePrint 2017/454, Fig. 3, Thm 2 of App. C]`), so it only pays when n is well above that; and it needs either erasures or eligibility bound to the vote's content.

**What the lower bounds say is unavoidable** (§2): deterministic protocols need Ω(f²) messages; randomised ones need Ω(f²) if the adversary can erase messages already sent; with only a public random string and public channels, Ω(t²) even against an ordinary adaptive adversary; and in partial synchrony with only a public random string and incompressible signatures, Ω(n·t) transmissions *even in fault-free synchronous runs* `[READ ePrint 2026/479, Thms 1, 2, 13]`. So a design whose only tools are hashes, MACs and ordinary signatures (pqois today) cannot be subquadratic. Subquadratic needs at least one of: private per-node setup used for secret self-selection (a VRF), private channels plus erasures, succinct proofs that compress a set of signatures, a static adversary, or giving up agreement or termination for a small fraction of honest nodes.

**Sampling protocols** (Avalanche's Snow family, §6) use O(k) messages per node per round and O(log n) rounds with no setup beyond a way to sample validators, but the published proofs give fast termination only against O(√n) Byzantine nodes, the 2024 consistency proof assumes f < n/5 and a static adversary, and guaranteed liveness against a larger adversary is obtained by falling back to a quorum protocol. As of December 2026 the Avalanche primary network (615 validators) still runs Snowman; Simplex is an experimental engine for separately-validated L1s.

**In deployment nobody runs a subquadratic protocol with every validator counted.** Ethereum gets scale from BLS aggregation and has no post-quantum equivalent ready; its December 2026 draft EIP-8558 proposes to cope by letting only 6,144 large validators plus 2,048 sampled ones attest per epoch. Solana's Alpenglow (Votor live on mainnet since 2026-10-21) is all-to-all with about 650 validators. Algorand is the only deployed private-sortition chain and has no post-quantum VRF yet (paper expected early 2027).

**For pqois at n ≈ 100 to 1,000 known validators** the literature does not offer a protocol that beats all-to-all with small unsigned messages; committee sampling at a negligible failure probability needs committees as large as the validator set. The subquadratic results start to matter above several thousand validators, and the decision that would bring them in is the membership design (piece 01), not the consensus design `[INFERRED, §11]`.

---

## 1. Family map (orientation only)

| Family | Examples | Communication per decision | Where it is covered |
|---|---|---|---|
| Leader-based, partial synchrony, all-to-all votes | PBFT, Tendermint, Simplex, Generic Simplex, Alpenglow/Votor, ICC | O(n²) messages; O(n) per node | prior-art `report.md` §5.1, note `E` |
| Leader-based, linear with a threshold or aggregate signature | HotStuff, HotStuff-2, Jolteon, Kauri | O(n) messages per view if the certificate is O(1) size | this file §8; post-quantum certificate options in prior-art note `F` §2 |
| DAG | Narwhal/Bullshark, Mysticeti, Cordial Miners, blocklace | O(n²) block references per round; amortised over many transactions | prior-art `D1`, `report.md` §5.1 |
| Asynchronous | HoneyBadger, Dumbo, FIN, hash-only ACS | O(n²) to O(n³) | this file §7 |
| Committee / sortition | Algorand BA*, Chen–Micali, Abraham et al., Dfinity threshold relay, Pando, Ethereum committees and Orbit | n · (committee size) | this file §5 |
| Almost-everywhere, tree-based | King–Saia–Sanwalani–Vee, King–Saia, Gelles–Komargodski, Boyle–Cohen–Goel, Fernando–Gelles–Komargodski | Õ(1) to Õ(√n) per node | this file §3, §4 |
| Sampling / metastable | Slush, Snowflake, Snowball, Snowman, Frosty; majority dynamics | O(k) per node per round, O(log n) rounds | this file §6 |
| Longest chain, dynamically available | Bitcoin, Ouroboros, sleepy consensus, LMD-GHOST half of Gasper | one block per slot gossiped to all | this file §9 |
| Federated (each node picks whom it trusts) | Stellar SCP, Ripple; asymmetric quorums | all-to-all within quorum slices | not covered here; `~/paperbin/2019-losa-gafni-mazieres-stellar-consensus-pbqs-disc19.pdf` and `2021-cachin-zanolini-asymmetric-asynchronous-byzantine-consensus-2005.08795.pdf` are local and unread by me; membership lane (piece 01) |

Gossip overlays, peer sampling and expanders belong to piece 10; Sybil resistance and membership to piece 01. Below I say what each protocol *needs* from those layers and stop.

---

## 2. Lower bounds, and what they permit

Notation: n parties, f or t corrupted. "Strongly adaptive" = the adversary may corrupt a party after seeing it send a message and delete that message before delivery ("after-the-fact removal", "takeback"). "Adaptive" without qualification = it may corrupt at any time but cannot retract messages already sent. "Static" = corruptions fixed before the run.

**Dolev–Reischuk (1985).** Any *deterministic* broadcast protocol needs Ω(f²) messages from honest parties, and Ω(n·t) signature transmissions in the authenticated setting, even against a static adversary and even if the faulty parties only omit messages `[READ via arXiv 1805.03391 §3; ePrint 2026/479 Table 1 rows 1 and 2; ePrint 2022/730 §1]`. I did not open the 1985 paper. The proof idea as retold by Abraham et al.: if few messages are sent, some party receives fewer than f/2 messages; corrupt the senders of those, and that party cannot distinguish two runs.

**Randomisation alone does not escape it against a strongly adaptive adversary.** Abraham, Chan, Dolev, Nayak, Pass, Ren, Shi (PODC 2019; arXiv 1805.03391, read §1, §2, §3 statement, §4.2, §7 statement, §9.4): "If a protocol solves Byzantine Broadcast with 3/4 + ε probability against a strongly adaptive adversary, then in expectation, honest nodes collectively need to send at least (εf)² messages" (Thm 4). It holds "even when making common (possibly very strong) assumptions such as proof-of-work and random oracles" and against an omission-only adversary (§1). Every known subquadratic adaptive protocol therefore assumes no after-the-fact removal.

**Some private setup is needed if few nodes speak.** Same paper, Thm 13: in the plain authenticated-channel model with no setup, no protocol solves broadcast with C multicasts with probability above 5/6 under C adaptive corruptions; the bound "applies to a more general class of protocols in which at most C nodes send messages" and holds with a random oracle or erasures. They note King–Saia escapes because many nodes speak.

**Ducros, Loss, Rambaud (ePrint 2026/479; read abstract, §1.1, Thms 1 to 3 as stated in §1.1 and §2, Table 1, Thm 13).** Three bounds against an ordinary adaptive adversary (no takeback):
- Thm 1: synchronous broadcast with only a common reference string as setup and *public* channels: if forever-honest parties send at most (εt)² messages in expectation, success probability is at most 1/2 + 8ε. Arbitrary communication patterns, erasures allowed. This rules out randomised recursive-committee protocols without private setup.
- Thm 13 (stated informally as Thm 2): Byzantine agreement in partial synchrony with a plain CRS, pairwise authenticated channels and signatures treated as incompressible tokens: if, in the run where the network is synchronous from the start, nobody is corrupted and all inputs are equal, the protocol uses at most εnt/3 transmissions (signatures plus plain messages, part ii), then success probability is at most (2+ε)/3 + ν/3. "Our lower bound demonstrates that some form of additional setup is necessary to reach subquadratic BA", pointing at the VRF-plus-NIZK setup of Abraham et al.
- Thm 3: for any erasure-free protocol in which the time an honest party first speaks and the time it decides are independent of its input bit, an adaptive adversary can force, with probability 3p − 2, that some honest party decides only after t other honest parties have spoken. The two known ways around it are erasures (Algorand) and message-dependent eligibility (Abraham et al.).

**Per-party (balanced) lower bounds.** Holtby, Kapron, King (2008): if each party must fix whom it listens to before a round, some party sends Ω(n^(1/3)) messages `[READ via King–Saia §2]`. Gelles and Komargodski (STOC 2024; ePrint 2023/1139, read abstract, §1.1, §1.2, Table 1): in the full-information model with static filtering, "there must be an honest party that sends or processes at least Ω(t/√n) messages" (Thm 2), matching their Õ(√n) protocol. Boyle, Cohen, Goel (ePrint 2020/130, Thms 1.5, 1.6): no single-round boost from almost-everywhere to everywhere agreement with o(n) messages per party exists in the CRS model, nor in a PKI model if one-way functions do not exist.

**Asynchrony.** Blum, Katz, Liu-Zhang, Loss (TCC 2020; ePrint 2020/851, abstract only): "some form of setup is needed for (non-amortized) subquadratic BA tolerating Θ(n) corrupted parties". Feng, Mai, Tang extend this to asynchronous common coins `[READ ePrint 2026/998, "Necessity of Trusted Setup" paragraph]`.

**Unknown participation.** Tang and Ye (ePrint 2026/960, abstract only): sleepy Byzantine agreement and atomic broadcast need Ω(N²L) bits, N eligible parties, input length L.

**What is permitted, in one list** `[INFERRED from the theorems above]`:

| Escape | What it costs | Who uses it |
|---|---|---|
| Static adversary | a committee or tree, once known, is a target | KSSV, Gelles–Komargodski, Boyle–Cohen–Goel, Fernando–Gelles–Komargodski, public-beacon committees (Dfinity, Ethereum) |
| Private setup for secret self-selection (VRF), plus erasures or content-bound eligibility | a VRF; (1/3 − ε) resilience; many receivers per message | Chen–Micali, Algorand, Abraham et al., Cohen–Keidar–Spiegelman, Asynchronous Algorand |
| Private channels plus erasures, many speakers | synchrony; Õ(√n) per party | King–Saia 2010/2011 |
| Succinct proofs over sets of signatures | recursive SNARKs or batch arguments; PKI + CRS | Boyle–Cohen–Goel (second construction), Fernando–Gelles–Komargodski; in practice Ethereum's EIP-8530 |
| Give up agreement or termination for a o(1) or ν fraction of honest parties | those parties are isolated and do not know it (classical a.e.), or do not terminate | Dwork–Peleg–Pippenger–Upfal, KSSV, Bacho et al. 2026 |
| Accept an error probability that is a parameter, not negligible in n | probabilistic finality | Snow family, probabilistic quorums, longest chain |
| Amortise over many decisions | first decision still quadratic; setup reused | Blum et al. (amortised variant), "Repeated Agreement is Cheap" (ePrint 2025/826, abstract only), DAG protocols |

---

## 3. The almost-everywhere line (no cryptography, or only private channels)

**How it works.** Arrange the n parties into a tree of small committees ("nodes"), each party appearing in polylog many of them. Committees at each level run an election (Feige's lightest-bin protocol plus a small agreement) and promote winners, until a root committee is reached whose bad fraction is close to the population's. Parties talk only to polylog many others, so a o(1) fraction of honest parties can be surrounded by faulty ones and cut off: the result is *almost-everywhere* agreement, a notion from Dwork, Peleg, Pippenger and Upfal (1988) for bounded-degree networks. A second phase tries to bring the isolated parties back ("almost-everywhere to everywhere"), and that is where the cost and the setup assumptions concentrate.

| Result | Model | Faults | Per-party communication | Rounds | Agreement | Notes |
|---|---|---|---|---|---|---|
| King, Saia, Sanwalani, Vee (SODA/FOCS 2006) | synchronous, full information, static | 1/3 − ε | Õ(1) bits | Õ(1) | all but O(1/log n) fraction | `[READ via ePrint 2023/1139 §1.2 and Table 1; ePrint 2025/1016 abstract]` |
| King, Saia (DISC 2009); Braud-Santoni, Guerraoui, Huc (PODC 2013) | same | 1/3 − ε | amortised Õ(1), but some parties send Ω(n) | Õ(1) | everywhere | "based on a novel, unbalanced, almost-everywhere to everywhere Agreement protocol" `[SEARCH: ACM abstract of doi 10.1145/2484239.2484243]`; unbalanced per `[READ ePrint 2020/130 abstract; 2023/1139 §1.2]` |
| King, Saia (PODC 2010, JACM 2011) | synchronous, rushing, **adaptive**, private channels, erasures | 1/3 − ε | Õ(√n) bits | polylog | everywhere, w.h.p. 1 − 1/n^c | `[READ paperbin 1002.4561 Thms 1 to 4, Alg. 3, 4]` |
| King, Lonargan, Saia, Trehan (ICDCN 2011) | static, full information | 1/3 − ε | Õ(√n), balanced | Õ(1) | everywhere | next-message function needs super-polynomial computation `[READ via 2023/1139 §1.2, fn 5]` |
| Gelles, Komargodski (STOC 2024) | static, full information, static filtering | 1/3 − ε | Õ(√n) bits sent and processed, balanced | Õ(1) | everywhere, negligible error | tight by their Ω(t/√n) bound `[READ ePrint 2023/1139 Thms 1, 2]` |
| Gelles, Komargodski (SCN 2024) | same | constant < 1/3 | Õ(1) if everyone is honest, Õ(√n) otherwise | Õ(1) | everywhere | "all an adversary can gain … is that honest parties will need to work harder" `[READ ePrint 2023/751 abstract]` |
| Bhangale, Liu-Zhang, Loss, Nayak, Yandamuri (2025) | synchronous, full information | 1/3 − ε, ε = O(1/ln ln n) | polylog(n) bits | polylog | all but o(1) know the leader | repairs KSSV: "two mechanisms related to 'silencing' parties and dealing with 'bad nodes' are at odds with each other, which is why the existing analysis is insufficient" `[READ ePrint 2025/1016 abstract, Thm 1]` |

**King–Saia 2010 in more detail** (the paper ember pointed at; read §1 to §3 opening, §4, §5, §6; skipped the appendix proofs and most of §3's procedures).
- Model (§1.1): fully connected, IDs common knowledge, private coins, "all communication channels are private", sender identity known to the recipient, "no other cryptographic assumptions"; adaptive adversary up to a (1/3 − ε) fraction; synchronous with a rushing adversary; bad processors may flood.
- Thm 1: Byzantine agreement w.h.p. in polylogarithmic time with Õ(n^(1/2)) bits per processor. Thm 2: almost-everywhere agreement (a 1 − 1/log n fraction of good processors) with Õ(n^(4/ε')) bits per processor for a parameter ε' and time O(log^(4+ε')n / log log n).
- Why the tree survives adaptive corruption (§1.3): "instead of electing processors, we elect arrays of random numbers", and the arrays are secret-shared, re-shared among more processors as they move up the tree, and "erased from the current processors' memories" (§3). So the adversary learns too late which shares mattered. This is where private channels and erasures are used.
- Almost-everywhere to everywhere (§4, Alg. 3): each processor sends a·log n requests per label to random processors with random labels in [1, √n]; the almost-agreeing majority then jointly generates a random label k; only requests with label k are answered; a processor decides when (1/2 + 3ε/8)·a·log n of the answers to its best label agree. The secrecy of who asked whom (private channels) is what stops the adversary from overloading honest responders. Each run costs Õ(√n) bits per processor. Lemma 9 bounds the chance that too many responders are overloaded by 4/(ε log n); Lemma 7 as printed gives that same expression as the success probability, which I read as a slip for the failure probability. A failed run leaves processors undecided, not wrong (Lemma 7 part 2), and the run is repeated O(log n) times.
- Their open problems (§6): o(√n) per processor or a matching lower bound against an adaptive adversary; the asynchronous model; "a practical Byzantine agreement algorithm for real-world, large networks". As far as I found, the first is still open for adaptive adversaries (the √n lower bounds above are for static filtering or for single-round boosts); the second was answered with cryptography, not without (§7).

**What it needs from other layers.** A complete list of members with identities (the tree is computed from it); synchrony; for the adaptive version, pairwise private channels. Peer discovery and the sparse overlay itself are piece 10's subject. One 2025 result there is directly relevant to the Dwork et al. substrate: constant-degree networks with polylogarithmic-work almost-everywhere reliable transmission tolerating a constant fraction of faults `[SEARCH: arXiv 2501.00337 abstract]`.

**Deployment and pain.** None deployed. The pain is in the literature itself: the 2006 protocol's analysis had a gap for nineteen years.

**Post-quantum status.** No computational assumption in any row of the table. Private channels need a post-quantum KEM (ML-KEM) and nothing else. This is the only family that is unconditionally post-quantum.

**Strongest known version.** Static: Gelles–Komargodski (balanced Õ(√n), tight in its model). Adaptive: King–Saia 2010/2011 (Õ(√n), synchronous, erasures).

---

## 4. Polylog bits per party with cryptography: succinctly reconstructed signatures and batch arguments

**How it works.** Start from a KSSV-style tree that gives almost-everywhere agreement on a value y and a seed s. The root committee signs (y, s); signatures are aggregated *up* the tree so that the result is a short certificate that a majority signed. Then every party uses s and its own identity to pick polylog recipients and forwards the certified (y, s) once; an isolated party that receives it can check the certificate and that the sender was supposed to contact it, and outputs y `[READ ePrint 2020/130 §1.2]`. The whole difficulty is the certificate: a multi-signature is short but its verification needs the list of signers, which is Θ(n) bits. Boyle, Cohen and Goel name the needed object a **succinctly reconstructed distributed signature (SRDS)**.

**Boyle, Cohen, Goel (PODC 2021 / J. Cryptology; ePrint 2020/130; read abstract, §1.1 in full, part of §1.2, theorem statements).**
- Thm 1.1: given a βn-secure SRDS, β < 1/3, an n-party βn-resilient BA that "terminates after polylog(n) rounds, and where every party sends/processes polylog(n) · poly(κ) bits".
- Adversary: static during the protocol; adaptive only during setup (§1.1).
- SRDS construction 1 (Thm 1.3): one-way functions in a *trusted* PKI. Each party's key is generated honestly; with overwhelming probability all but polylog(n) verification keys are sampled obliviously with no signing key (Lamport signatures allow this), so only a random polylog-size set can sign and aggregation is concatenation. In effect the trusted setup performs a secret sortition.
- SRDS construction 2 (Thm 1.4): collision-resistant hashes, digital signatures and "SNARKs with linear extraction" (proof-carrying data for logarithmic-depth DAGs), in a CRS plus bulletin-board PKI model where corrupt parties choose keys after seeing honest ones. Each tree node proves "I verified this many distinct base signatures below me".
- They explain why Algorand's VRF sortition does not transfer: it needs a fresh public random string independent of corrupt keys (the previous block hash), which a one-shot protocol does not have (§1.1).
- Limits: Thms 1.5 and 1.6 (above), and Thm 1.7: an SRDS built from multi-signatures in a natural way implies average-case SNARGs for a "Subset-f" problem.

**Fernando, Gelles, Komargodski (ITCS 2024, LIPIcs 287 art. 46; Distributed Computing, 1 October 2026; read abstract, §1 through Thm 1.1 and the "context" paragraph).** "Assume a public-key infrastructure (PKI), a common reference string (CRS), and the hardness of LWE. Then, there are n-party protocols for Byzantine agreement, broadcast, and committee or leader election … secure against a probabilistic polynomial-time adversary that statically corrupts up to 1/3 − ε fraction … terminates within poly(log n) rounds and each party sends poly(λ, log n) bits overall." Built from multi-hop non-interactive batch arguments (BARGs) for NP. I did not check whether the CRS is a uniformly random string or structured.

**Related, not read beyond titles:** Locally Verifiable Distributed SNARGs (ePrint 2024/1385), Distributed SNARGs Resilient to Corrupt Verifiers (ePrint 2026/2068), Scalable Composition of Byzantine Agreements under Reorder Attacks (arXiv 2609.09623, abstract read: composition thresholds n > max{3t, 2c+2t+1} when c channels can be reordered).

**Cost.** Asymptotically Õ(1) per party. Concretely nobody has measured one. The practical analogue of an SRDS is a hash-based SNARK that aggregates signatures recursively; the earlier lane reports 185 to 230 KiB per aggregate and 0.4 to 2.6 s proving for leanXMSS with leanVM (prior-art `report.md` §5.2). A party that sits in polylog tree nodes and handles one such proof in each therefore moves megabytes, which at 952 B per plain hash-based vote is more than receiving one vote from each of several thousand validators `[INFERRED from those figures; no source measures a tree of proofs]`.

**What it buys.** The only known everywhere-agreement protocols with polylog communication *per party* (balanced), and a certificate of the decision that a third party can check.

**Pain.** None in deployment (there is none). Theory-side: static adversary only; synchronous only; "whether balanced sub-quadratic BA is possible even in the partially synchronous model" is posed as open `[READ ePrint 2026/998, introduction, attributing the question to Boyle et al.]`.

**Post-quantum status.** Construction 1 of Boyle et al. is hash-only but needs a trusted dealer for keys. Construction 2 is post-quantum if the SNARK is (hash-based SNARKs are; "linear extraction" for recursive hash-based proofs is a heuristic assumption, as it is everywhere recursion is used). Fernando et al. rest on LWE, a standard post-quantum assumption.

**Strongest known version.** Fernando–Gelles–Komargodski for assumptions; Boyle–Cohen–Goel for the framework.

---

## 5. Committee and sortition protocols

**How it works.** For each step of an agreement protocol, a small random committee speaks in place of everyone. If the committee is chosen from a public random value, an adversary who can corrupt quickly corrupts the committee (static or slowly-adaptive security only). If each node privately evaluates a verifiable random function on (round, step) and speaks only if the output is below a threshold, attaching the proof, the committee is unknown until it has spoken. A member is then corrupted too late to stop its message (no after-the-fact removal) and, with one-time ("ephemeral") keys that it erases after signing, cannot be made to sign a second message for that step. That replaceability of every speaker is what Chen and Micali call *player replaceability*.

### 5.1 Theory

- **Chen–Micali, "Algorand" (arXiv 1607.01341).** Not read here beyond the description of it in Abraham et al. §4.2 and §1.1: VRF from a random oracle plus unique signatures; "memory-erasure model (referred to as ephemeral keys in their paper) and a forward-secure signing scheme"; tolerates f < (1/3 − ε)n `[READ via arXiv 1805.03391 §1.1, §4.2]`.
- **Abraham et al. (arXiv 1805.03391), Thm 2.** With a PKI and standard assumptions: synchronous BA with expected O(χ·polylog κ) multicast complexity, expected O(1) rounds, negl(κ) error, f < (1 − ε)n/2 adaptive corruptions; partially synchronous BA with the same multicast complexity, expected O(Δ·polylog κ) time, f < (1 − ε)n/3. No erasures and no random oracle. The device is **vote-specific eligibility**: "node i is eligible to send a Vote message for the bit b in round r iff VRF(Vote, r, b) < D", so seeing i vote for b tells the adversary nothing about whether i may vote for 1 − b (§4.2). The VRF is built from a PRF, a perfectly binding commitment to the PRF key as the public key, and a NIZK, instantiated in the paper from bilinear groups (§9.2 Thm 14, §9.4). "Multicast complexity C" means C nodes each send to everyone, so total communication is n·C and *every node receives C messages per step*: sortition removes speakers, not listeners.
- **Chan, Pass, Shi, "Consensus through Herding" (Eurocrypt 2019; ePrint 2019/251, abstract only).** State machine replication, adaptive, without erasures or proof-of-work: "in every round, every node tries to cast a vote for what it views as the most popular item so far: such a voting attempt is … successful with a certain probability. Importantly, the probability that the node is elected to vote for v is independent from the probability it is elected to vote for v′ ≠ v." The authors present it as inspired by social herding. I did not read its bounds.
- **Ducros–Loss–Rambaud Thm 3** (§2) explains why exactly these two devices exist: without erasures, eligibility must depend on the message.
- **Player replaceability against accountability.** Sheng, Wang, Nayak, Kannan, Viswanath, "Player-Replaceability and Forensic Support are Two Sides of the Same (Crypto) Coin" (ePrint 2022/1513, first half of the abstract only): the two properties are "both desirable … yet, none of the" existing protocols had both. I did not read how they combine them. This matters for pqois's "evidence a third party can check".
- **Fait Accompli committee selection** (Gaži, Kiayias, Russell; ePrint 2023/1273): title says it improves the size-security trade-off of stake-based committees. Not read.

### 5.2 Algorand BA*

Gilad, Hemo, Micali, Vlachos, Zeldovich (SOSP 2017; ePrint 2017/454; read §1, the parameter discussion around Fig. 3, Fig. 4 values, App. C Thm 2 statement).
- Sortition by VRF weighted by stake; expected committee τ_step = 2,000 with vote threshold 0.685·τ for ordinary steps and τ_final = 10,000 with threshold 0.74·τ for the final step, chosen so that with 80% honest stake the probability of a safety violation is 5×10⁻⁹ per round; "as h approaches 2/3, the committee size grows quickly" (text around Fig. 3; App. C Thm 2).
- Safety under "weak synchrony", liveness under "strong synchrony" (§1 of the paper's overview).
- Measured in the paper: about 22 s to confirm with 50,000 users; simulation up to 500,000 users on 1,000 VMs.
- What the VRF must provide: uniqueness (one output per key and input, so a node cannot grind its own eligibility), pseudorandomness until revealed (the committee is secret until it speaks), public verifiability, and a seed that is unpredictable when keys are registered. Algorand takes the seed from recent blocks; Boyle et al. note that this is a blockchain-model assumption (§4 above).
- Deployed state, as of 2026-12: rounds every 2.8 s `[SEARCH: algorand.co staking page]`; 2,021 M ALGO staked in consensus in Q2 2026 `[SEARCH: Algorand transparency report Q2]`; elliptic-curve VRF and Ed25519 votes. The Foundation's post-quantum roadmap says an ECC VRF "would no longer guarantee membership anonymity before a member vote is cast (though our published research shows that Algorand's VRF appears to prevent attackers from falsely claiming committee membership)", that a replacement construction is under analysis with a paper "expected for publication by early 2027", and that Falcon is "the strongest candidate" for consensus messages, probably as a hybrid with Ed25519 `[READ https://algorand.co/blog/algorand-post-quantum-cryptography-roadmap, sections "Verifiable Random Function" and "Post-quantum consensus"]`. The current committee sizes in the node software I did not check.
- Pain observed: none recorded here. I did not search for Algorand incident reports, so this is an absence of reading, not a finding.
- Needs from membership: a weight per key (stake in Algorand). With equal-weight known validators the same mechanism works unchanged. Stake-weighting by a native token is ruled out for pqois by ember; the mechanism itself is not.

### 5.3 Dfinity / Internet Computer

- Hanke, Jalalzai, Williams (arXiv 1805.04548, abstract only): a random beacon from "a unique-deterministic, non-interactive, DKG-friendly threshold signatures scheme. The only known examples of such a scheme are pairing-based and derived from BLS"; the beacon drives leader ranking and "continuous quorum selections", i.e. public committee selection.
- Internet Computer Consensus (Camenisch et al., PODC 2022; ePrint 2021/632, abstract only): leader-based, partial synchrony, probabilistic leader change every round, optimistic responsiveness, block dissemination integrated. All subnet nodes notarise and finalise; scale comes from many subnets, not from sampling inside one.
- Deployed state: subnets of roughly 13 to 40 nodes `[RECALL]`; notarisation and finalisation with BLS multi-signature shares and a threshold-BLS beacon `[SEARCH: ICP developer docs, forum]`. Post-quantum: two 2026 developer-forum threads ask for a migration plan for threshold BLS; I found no committed plan `[SEARCH: forum.dfinity.org threads 75099 and 76737, titles and first lines only]`.
- Post-quantum status: the design depends on a unique threshold signature, which has no post-quantum instantiation of comparable size; prior-art `report.md` §5.2 and §5.8 cover the options.

### 5.4 Ethereum: attestation committees, aggregation, and the December 2026 post-quantum fork in the road

- **Today's mechanism.** Every validator attests once per 32-slot epoch; per slot up to 64 committees with target size 128; 16 self-selected aggregators per committee combine BLS signatures; finality after two epochs under Casper FFG `[READ consensus-specs phase0 beacon-chain.md and validator.md constants; the two-epoch statement is RECALL]`. The scale (hundreds of thousands of validators) rests entirely on BLS aggregation: one aggregate signature and a bitfield per committee.
- **Pain that happened.** 2023-05-11 and 05-12: finality delayed 4 and then 9 epochs; "some consensus clients, including Prysm, could not process valid attestations with an old target checkpoint in an optimal way", forcing recomputation of old states `[SEARCH: Offchain Labs (Prysm team) post-mortem, summary and root cause as quoted in the snippet]`. The cause was attestation-processing load, which is specific to having very many attesters.
- **Single-slot finality research.** D'Amato and Zanolini (ePrint 2023/280) and 3SF (arXiv 2411.00558) were downloaded or located and not read. The lean-consensus roadmap's first devnet used "modified 3SF-mini" `[SEARCH: leanroadmap.org]`.
- **State as of 2026-12-21** `[READ https://pq.ethereum.org/plan/, fetched today; the page labels its roadmap "Review draft of 15 December 2026 … Not yet checked against published sources"]`. Target: post-quantum by H1 2027. Two paths, "neither is chosen yet"; a public Q&A on the 22 December consensus call, a decision then or at the first call of 2027.
  - **PQ Gasper, draft EIP-8530** (created 2026-12-03): replace BLS with XMSS; "because XMSS has no native aggregation, … STARK proofs replace aggregate signatures"; aggregation committees of four pre-assigned validators per attestation committee; committees and subnets reduced from 64 to 16; sync committees removed because "their 512 signatures per slot would add about 1.2 MB to each block"; RANDAO reveals become a per-slot secret opened against a Merkle "VRF root" in the validator record; a proposer that cannot merge proofs in time includes one committee's attestations only `[READ raw EIPS/eip-8530.md, abstract, "RANDAO Reveals", "Aggregation Committees", rationale, "Prover Capacity"]`. It waits on the leanVM prover being frozen, verified and audited (end of July 2027 on the plan page).
  - **PQ Orbit, draft EIP-8558** (created 2026-12-11, D'Amato and Terence): no proof aggregation. "At most CORE_SIZE + ORBIT_SIZE validators attest in each epoch, and blocks carry their signatures directly." CORE_SIZE = 6,144 chosen by effective balance, sticky; ORBIT_SIZE = 2,048 "drawn uniformly without replacement and without regard to effective balance, using a seed from the RANDAO mix", redrawn each epoch. "An XMSS signature is 1,894 bytes." "Justification and finalization count only the target votes of the core"; orbit attestations are included and paid at a scaled rate. Security section: if every core seat holds 2,048 ETH the core holds about 12.6 M ETH and two conflicting finalised checkpoints make about 4.2 M ETH slashable; a validator outside the core "is drawn about once every 98 epochs" with 200,000 outside; the sync committee is dropped; "the cost is that less total stake contributes to economic finality … intended as an interim design" `[READ raw EIPS/eip-8558.md, abstract, motivation, parameters, attesting set, core, orbit, justification, security considerations]`.
  - Devnets: pq-devnet-2 "ran with 65,536 validators" with leanXMSS and leanVM aggregation (retired 8 December); orb-devnet-0 live 17 December and finalising `[READ pq.ethereum.org/plan devnet table]`.
- **Reading** `[INFERRED]`: the largest deployed validator set, facing the absence of a post-quantum aggregate signature, has two candidate answers and they are exactly the two escapes of §2: succinct proofs over signature sets, or a committee chosen in public (static security, justified there by stake and slashing rather than by secrecy). Orbit's sampled part deliberately does not count for finality.
- Needs from membership: a stake-ordered registry and a beacon (RANDAO, biasable by withholding a block, as EIP-8558 says).

### 5.5 Solana Alpenglow (Votor)

Covered in prior-art note `E` and `report.md` §5.1: all validators vote directly, BLS-aggregated certificates, O(n²) messages per slot, simulated 63.8 Mbit/s of vote traffic per node at n = 1,500 with 200 ms slots, and the hash-based Quantumglow variant at 129 Mbit/s. New here: Votor replaced TowerBFT on mainnet at epoch 1064, 2026-10-21 about 13:36 UTC; Rotor is not part of that activation `[SEARCH: solana.com/upgrades/alpenglow and solana.com BLS-pubkey page snippets]`. Admitted validators went from 657 at epoch 1064 to 643, with a "validator admission ticket" fee `[SEARCH: stakefish blog, December 2026, a validator operator's analysis of RPC data]`. It is not a subquadratic protocol; it is the current reference point for "all-to-all at about 650 nodes with 100 to 150 ms finality". I found no post-activation incident report and did not search hard for one.

### 5.6 Pando

Wang, Wang, Zhang, Duan (ePrint 2024/664, abstract and contribution list only): partially synchronous BFT by committee sampling, claimed adaptively secure, O(κ) committee, atomic broadcast with O(|M|n + κ²n) communication and O(κn) messages, a reported throughput figure of 62.57 ktx/s; the paper says earlier committee-sampling work "works for impractically large n". Not read further; no deployment known to me.

### 5.7 Costs, in one place

- Total communication n·λ per step instead of n²; per-node *receive* load λ per step; per-node *send* load n·(λ/n) = λ in expectation, but lumpy (a committee member sends to all).
- λ is set by the gap ε between the corruption bound and 1/3 and by the target failure probability: of order (1/ε²)·log(1/error) `[INFERRED from Chernoff bounds; Algorand's 2,000 and 10,000 at 80% honest are the worked example]`. At n ≤ λ the committee is everyone.
- Post-quantum bytes per committee message: a hash-based one-time vote signature (952 B, prior-art note `F` §1.3) plus a VRF proof. X-VRF, hash-based from XMSS, stateful: 64 B public key, proofs 2.63 to 3.01 KB; LB-VRF, Module-SIS/LWE, few-time: 3.32 KB public key, 4.94 KB proof; against 80 B for the elliptic-curve VRF. X-VRF key generation takes 48.9 s to about 58 h and the evaluator keeps 1 MB to 4 GB, depending on tree height 15 to 27 `[READ ePrint 2021/302, Table 1 and abstract; ePrint 2020/1222 abstract: "VRF value of only 84 bytes and a proof of around only 5 KB … about 3 ms for evaluation and about 1 ms for verification"]`. An indexed hash-based VRF evaluates and verifies in 0.02 ms `[READ ePrint 2022/993 abstract]`; a key-updatable hash-based VRF over layered XMSS appeared in 2026 `[READ ePrint 2026/052 abstract]`. A 2,000-member step at about 4 KB per message is about 8 MB per step delivered to every node `[INFERRED arithmetic]`.
- Whether those post-quantum VRFs are secure under selective opening of keys, which Abraham et al. require, I did not check.

**Strongest known version.** Abraham et al. for assumptions (adaptive, no erasures, partial synchrony, near-optimal resilience); Algorand for deployment.

---

## 6. Sampling and metastable protocols

**How it works.** No committee and no quorum. In each round every node asks k random nodes for their current preference and adopts the majority colour if at least α of the k agree (Slush). Snowflake adds a counter: decide after β consecutive rounds with an α-majority for the same colour. Snowball adds confidence counters; Snowman applies this to a chain of blocks; Avalanche applied it to a DAG of transactions. The dynamics are *metastable*: a balanced population is tipped by sampling noise and then converges quickly.

### 6.1 What is proved

- **Team Rocket, Yin, Sekniqi, van Renesse, Sirer (arXiv 1906.08936v2; abstract and first page only).** Claims: probabilistic safety with a tunable ε; "each node requires O(1) communication overhead per round and O(log n) rounds in expectation"; "does not require accurate knowledge of all participants"; evaluation 3,400 tps and 1.35 s confirmation.
- **Amores-Sesar, Cachin, Tedeschi (arXiv 2210.03423; abstract and first page).** First pseudocode specification of the DAG protocol; "Avalanche … can tolerate only up to O(√n) malicious parties"; "the analysis reveals a vulnerability that affects the liveness of the protocol" with a proposed fix.
- **Amores-Sesar, Cachin, Schneider (arXiv 2401.02811; abstract, contributions, §2 model).** Slush needs Ω(log n / log k) rounds even with no adversary (Thm 1) and reaches stable consensus in O(log n) rounds "even when an adversary can influence up to O(√n) parties" (Thm 2), generalising bounds for the Median and 3-Majority dynamics in the gossip model. For Snowflake and Snowball, "a negligible probability of failure (w.r.t. β) and a latency to finalize a value that is at most polynomial in β are mutually exclusive" (Thm 3); they propose a variant (Blizzard) with all-but-negligible security in O(β + log n) rounds (Thm 4). Raising k above about 20 buys only a log k speed-up. Model: synchronous rounds, an F-bounded adversary that sets the opinions of F undecided parties per round.
- **Buchwald, Buttolph, Lewis-Pye, O'Grady, Sekniqi, "Frosty" (arXiv 2404.14250v6; abstract, §1, §2).** First formal description and consistency proof of Snowman, for a variant called Snowflake+, with a *static* adversary controlling f < n/5, synchronous model, signatures and PKI, and concrete parameters (example: n = 500, k = 80, α = 41, β = 12; error terms of order 10⁻²⁰ per event, union-bounded). "Liveness attacks exist in the case that a Byzantine adversary controls more than O(√n) processors"; "malicious liveness attacks on Avalanche have not been observed to date". Frosty adds a liveness module: on a stall, an epoch change "temporarily implements some standard quorum-based protocol", "temporarily forgoing the communication complexity advantages". The bound f < n/5 "is chosen only so as to give as simple a proof as possible".
- **Majority dynamics as the underlying theory.** The Median rule (Doerr et al., SPAA 2011) and 3-Majority (Becchetti et al.) reach almost-everywhere stable consensus in O(log n) rounds against an adversary that corrupts about √n nodes per round `[RECALL for the original statements; READ via arXiv 2401.02811 "Overview and Contributions" that Slush's bound generalises them]`. The √n in all of these is the size of the sampling fluctuation in a balanced population: an adversary of that size can hold the population at the tipping point `[INFERRED]`. Piece 10 owns the wider epidemic and biological literature.

### 6.2 What Avalanche mainnet runs, as of 2026-12

- Primary Network: Snowman with default parameters K = 20, AlphaPreference = 15, AlphaConfidence = 15, Beta = 20 `[READ avalanchego master snow/consensus/snowball/parameters.go, DefaultParameters]`. These are not the parameters of the Frosty proof (k = 80).
- 615 validators on 2026-12-21. Counting own stake plus delegated stake, the 29 heaviest hold more than one third and the 84 heaviest more than two thirds (26 and 76 on own stake alone) `[RAN platform.getCurrentValidators on api.avax.network; summed the "weight" and "delegatorWeight" fields]`. Sampling is by stake weight including delegation `[RECALL]`.
- Simplex: "Introduced Simplex consensus engine and parameters (experimental)" in v1.14.2, with `simplexParameters` selectable per subnet and BLS quorum certificates `[READ avalanchego RELEASES.md, v1.14.2 section and the "Simplex QuorumCertificate and BLS aggregator" entry]`. The design note says Simplex was picked "for Subnet only Validators" because it has no view-change subprotocol and was peer-reviewed `[READ ava-labs/simplex README, now deprecated in favour of avalanchego/graft/simplex]`. The Helicon upgrade (2026-09-22) activated asynchronous C-Chain execution and staking changes, not a consensus change `[READ RELEASES.md v1.15.0]`. The ACP index has no proposal to move the Primary Network to Simplex `[READ avalanche-foundation/ACPs README table]`. So the move to Simplex is for small separately-validated L1s, and the network Ava Labs argues is the scalable case stays on sampling.
- Frosty's liveness module: I did not check whether it is implemented in avalanchego.

### 6.3 Costs, benefits, pain

- Cost: O(k) messages per node per round; rounds are sequential, so latency is (log n + β) network round trips. No setup other than the validator list. Byzantine tolerance well below n/3 for the proved results.
- Buys: per-node load independent of n; no leader for the agreement step; no certificate to build.
- Does not give: a transferable proof of finality. A node's decision is a local event backed by its own samples, so an outside verifier or bridge needs a separate signature scheme over accepted blocks (Avalanche Warp uses BLS signatures by validators; ACP-75 "Acceptance Proofs" exists in the ACP index and I did not read it) `[INFERRED; ACP title READ]`. It also gives no slashing evidence: a Byzantine node answers different queriers differently and no two answers are signed contradictions unless the protocol signs every response.
- Pain that happened: 2024-02-23, block finalisation on the Primary Network stalled for about six hours; "Avalanche Validators provision a stake-weighted bandwidth allocation for each peer and this buggy logic led to each node saturating their allocation with useless transaction gossip. This dynamic prevented pull queries issued by the validator from being processed", fixed in v1.11.1 `[SEARCH: The Block quoting Avalanche's incident report]`. That is an implementation bug, but it is specific to the family: sampling consensus is made of queries that compete with other gossip for per-peer bandwidth `[INFERRED]`.
- Needs from membership: the ability to draw (weighted) uniform samples from the current validator set, which in Avalanche is a registry on the P-Chain. The 2019 paper's claim of tolerating inexact membership is not something the later analyses formalise.

**Post-quantum status.** Queries and responses need only authenticated channels. Nothing in the agreement step uses a VRF, a threshold signature or a coin. The post-quantum problem is entirely in the missing finality certificate.

**Strongest known version.** Frosty (proof, fallback) and Blizzard (better security/latency trade-off); neither is shown to be what mainnet runs.

---

## 7. Asynchronous protocols with reduced communication

**Quadratic-or-worse baselines.** HoneyBadger (ePrint 2016/199, not reopened): reliable broadcast plus n binary agreements with a threshold-signature coin and threshold encryption. Dumbo (ePrint 2020/841, not reopened) reduces the agreement instances; FIN (CCS 2023; ePrint 2023/154, abstract only) is signature-free with O(1) time, observing that the parallel binary-agreement phase "occupies about 95%∼97% of the total runtime" at 16 to 64 replicas. JUMBO and later Dumbo descendants: not read.

**Hash-only asynchronous protocols** (the post-quantum ones):
- Das, Duan, Liu, Momose, Ren, Shoup (ePrint 2024/677, abstract): asynchronous common subset "whose security is only based on cryptographic hash functions modeled as a random oracle", O(κn³) communication, expected O(1) rounds, no trusted setup, evaluated on up to 128 machines.
- Feng, Lu, Tang (ePrint 2024/1710, abstract): hash-based multi-valued validated agreement and common subset with Õ(n²) communication, expected constant rounds, adaptive adversary up to n/3 *with* after-the-fact removal.
- HashRand (ePrint 2023/1755, abstract): asynchronous random beacon from a hash function and pairwise secure channels, O(λ n log n) bits per node per beacon.
- Mizrahi, Wattenhofer (arXiv 2603.02071, abstract): PKI-free asynchronous weak common coins below n³: Õ(n^2.5) perfectly secure for t ≤ (1/4 − ε)n, and Õ(n^(7/3) κ) from hashing for t ≤ (1/3 − ε)n, succeeding with constant probability.
So with hashes only, asynchronous agreement is at Õ(n²) today, and a hash-only common coin is at Õ(n²) or above.

**Subquadratic asynchronous results** (all need a VRF, a dealer, or discrete-log threshold cryptography):

| Result | Adversary | Faults | Total / per node | Setup and assumptions | Balanced | Source |
|---|---|---|---|---|---|---|
| Cohen, Keidar, Spiegelman, "Not a COINcidence" (DISC 2020) | delayed-adaptive (no after-the-fact removal; defined by causality) | n ≈ 4.5 f | Õ(n) words, O(1) expected time, agreement and termination w.h.p. | trusted PKI, VRF-based coin and committee sampling | no (per FMT Table 2) | `[READ arXiv 2002.06545 abstract, §1, §2 model, comparison table]` |
| Blum, Katz, Liu-Zhang, Loss (TCC 2020) | adaptive | f < (1 − ε)n/3 | subquadratic expected | trusted dealer; threshold FHE, UC-NIZK, erasures per FMT Table 1; or amortised with no setup | no | `[READ ePrint 2020/851 abstract; ePrint 2026/998 Table 1]` |
| Abraham, Chouatt, Damgård, Gilad, Stern, Yakoubov, "Asynchronous Algorand" (2025) | weakly adaptive (no claw-back) | < (1/3 − ε)n | expected O(n·polylog n) bits, expected constant rounds | "just a VRF setup and secure erasures"; idealised PKE, signatures, VRF, PVSS | not stated in what I read | `[READ ePrint 2025/303 abstract, Thm 1.1]` |
| Feng, Mai, Tang (2026) | weakly adaptive | coin (1/2 − ε)n; binary agreement (1/3 − ε)n | O(λ n^1.5 (γ + log n)) total, Õ(√n) per node; coin in two rounds | trusted dealer distributing private keys; random oracle, algebraic group model, one-more discrete log | **yes, first balanced** | `[READ ePrint 2026/998 abstract, Table 1, Table 2]` |
| Bacho, Kamp, Loss, Nielsen, Obremski (2026) | **strongly adaptive, with takebacks** | t ≤ (1 − δ)n/3 | expected O(nκ²) bits total, Õ(κ²) max per honest party; expected O(1) rounds | trusted setup, recursively shared BLS key, random oracle, algebraic one-more CDH | yes | `[READ ePrint 2026/2627 abstract and first page of §1]` |

The Bacho et al. result avoids the Abraham et al. bound by relaxing *termination*: "at least a (1 − ν) fraction of the honest parties terminate, while agreement and validity hold for every honest decision", and "every honest decision carries a transferable justifier". This is a stronger notion than classical almost-everywhere agreement, where the left-out parties may decide wrongly. A second result in the same paper gives full agreement with the same costs against adaptive corruptions without takebacks.

**Deployment.** No asynchronous subquadratic protocol is deployed that I know of. HoneyBadger-family protocols run at tens to low hundreds of nodes in papers.

**Post-quantum status.** The two 2026 balanced results rest on discrete-log or pairing assumptions and trusted dealers. Cohen–Keidar–Spiegelman and Asynchronous Algorand are post-quantum if the VRF (and for the latter the PVSS and encryption) are. A hash-only subquadratic asynchronous coin is not known.

**Strongest known version.** For assumptions close to pqois: Asynchronous Algorand (VRF + erasures). For communication: Bacho et al.

---

## 8. Probabilistic quorums, sample-based broadcast, aggregation trees, and linear protocols

**Probabilistic-quorum BFT.** ProBFT (Avelãs, Heydari, Alchieri, Distler, Bessani; arXiv 2405.04606; abstract, §1, theorem list): leader-based, partial synchrony, static adversary, f < n/3; each replica sends its prepare and commit to a VRF-chosen sample of o·l·√n recipients and decides on q = l·√n matching messages; O(n√n) messages, three communication steps, safety and liveness "with high probability"; "using only a fraction (e.g., 20%) of messages exchanged in PBFT". No deployment. It needs a VRF only so that a Byzantine sender cannot choose its recipients; under a static adversary a hash of (seed, sender, view) would do the same job `[INFERRED]`. The price is that safety is probabilistic and two quorums intersect only with high probability, so a conflicting pair of decisions carries no guaranteed set of double-signers.

**Sample-based reliable broadcast.** Guerraoui, Kuznetsov, Monti, Pavlovic, Seredinschi, "Scalable Byzantine Reliable Broadcast" (DISC 2019; arXiv 1908.01738; abstract and the sampling-oracle paragraphs): replaces quorums with random samples and obtains "the first Byzantine reliable broadcast protocol with logarithmic per-process communication and computation complexity", each property holding except with a fixed small probability. It assumes "a sampling oracle that returns the identity of a process" uniformly, noting that under slow churn "a (nearly) uniform sampling mechanism is still achievable". Broadcast is enough for payments without total order (prior-art note `D2`), so this is the scalable counterpart of consensus-free transfer. Needs from membership: Byzantine-resistant uniform peer sampling (piece 10). Post-quantum: signatures only.

**Gossip and tree aggregation of votes.**
- Handel (Bégassat, Kolad, Gailly, Liochon; arXiv 1906.05132; abstract): Byzantine-tolerant aggregation over a binary tree of peer levels with "polylogarithmic time, communication and processing complexity"; "4000 signatures are aggregated in less than 900 milliseconds with an average per-node communication cost of 56KB" on 2,000 AWS instances. It supports "any associative and commutative aggregation function"; the instantiation is BLS.
- Kauri (Neiheiser, Matos, Rodrigues, SOSP 2021): tree-based dissemination and aggregation with pipelining for HotStuff-style protocols, BLS aggregation `[RECALL; not fetched]`.
- Hashgraph (Baird 2016): gossip-about-gossip builds a DAG of events and votes are computed locally from it ("virtual voting"), asynchronous BFT with f < n/3 `[RECALL; not fetched]`. Hedera's mainnet consensus nodes "are currently permissioned; operated by the Hedera Council" `[SEARCH: docs.hedera.com operators page]`. It saves vote messages, not gossip: every event still reaches every node.
- Post-quantum: Handel and Kauri need an aggregate that is associative, commutative and short. No post-quantum signature has one natively. The replacement is a proof of "I hold k valid signatures from this set", merged recursively, which is the SRDS of §4 and Ethereum's EIP-8530 aggregates `[INFERRED]`.

**Linear protocols with a threshold signature.** HotStuff (arXiv 1803.05069) and HotStuff-2 (ePrint 2023/397) get O(n) messages per view because the leader relays one constant-size certificate `[RECALL; not reopened]`. With signature lists the leader relays n signatures to n replicas, which is the Ω(n·t) of Ducros–Loss–Rambaud Thm 13 again. Post-quantum replacements, all covered in prior-art note `F` §2: plain lists; hash-SNARK aggregates (185 to 230 KiB); lattice aggregates (Aerie, Dovetail, about 60 to 110 KB); Threshold Raccoon (12.7 KiB, interactive, names no signers); no constant-size option. A black-box impossibility result for threshold-signing standard hash-based signatures (ePrint 2026/2194) and a threshold hash-based construction from threshold PRFs (PRAWNS, ePrint 2026/2142) are listed in the mirror index; the first is not in the mirror, the second I did not read. Dufay and Wattenhofer (arXiv 2611.06479, abstract) show that without threshold signatures synchronous agreement at t < n/2 can still beat cubic: O(κ^1.303 n^2.303) bits deterministically.

---

## 9. Longest-chain and dynamically available protocols (brief)

- **What they buy.** Agreement without knowing who is online: safety and liveness as long as honest participants outweigh adversarial ones among those awake (proof-of-work: Bitcoin backbone, `~/paperbin/2014-garay-kiayias-leonardos-bitcoin-backbone-2014-765.pdf`; proof-of-stake: Ouroboros Genesis, ePrint 2018/378; the sleepy model, ePrint 2016/918) `[RECALL; none reopened]`. One block per slot is gossiped to everyone, so communication per decision is linear in n and Abraham et al. count Nakamoto consensus among the subquadratic adaptive protocols, "assuming idealized proof-of-work" `[READ arXiv 1805.03391 §1]`.
- **What they cost.** Confirmation is probabilistic and slow (settlement analyses: `2020-dembo…everything-is-a-race`, `2022-guo-ren…`, `2020-gazi-kiayias-russell…` in paperbin, not reopened); and no protocol can be both live under dynamic participation and safe under partition, which is why Ethereum pairs LMD-GHOST with a finality gadget (ebb-and-flow, ePrint 2020/1091) `[RECALL]`.
- **Recent quorum-style sleepy protocols** reach constant expected latency (ePrint 2022/404, 2022/1448, 2025/1856, 2026/1873; titles only) but Tang and Ye show cubic communication in prior designs, give O(nNL + nNκ + nN log N), and prove an Ω(N²L) lower bound `[READ ePrint 2026/960 abstract]`. Dynamic availability does not come with subquadratic communication.
- **Post-quantum.** Proof-of-work is hash-based already. Proof-of-stake longest chain needs a VRF for private leader election (Ouroboros Praos) or accepts public leaders; the same VRF question as §5.
- **Relevance to pqois.** With n ≥ 3f+1 known validators there is no need for it; it would return only if membership became open and unknown (piece 01).

---

## 10. Options table

| Approach | Systems / papers | Cost | What it buys | Pain (things that happened) | Post-quantum status |
|---|---|---|---|---|---|
| All-to-all votes, known validators | Simplex family, Tendermint, Alpenglow/Votor (mainnet 2026-10-21, about 650 validators), ICC | O(n²) messages; each node receives n votes per step | deterministic safety at n ≥ 3f+1, partial synchrony, accountable if votes are signed | Votor: none found. Earlier lane: 129 Mbit/s per node of hash-based votes at n = 1,500, 200 ms slots (simulation) | Works with hashes and MACs only (Generic Simplex). No compact certificate |
| Linear with aggregate or threshold signature | HotStuff family, Kauri, Handel, Ethereum BLS committees | O(n) messages if the certificate is O(1) | scale to 10⁵–10⁶ signers (Ethereum) | Ethereum 2023-05-11/12 finality delays from attestation-processing load | Depends on BLS. Replacement is a hash-SNARK aggregate (EIP-8530, waits on leanVM) or giving up full participation (EIP-8558) |
| Public committee from a beacon | Dfinity groups, Ethereum committees, EIP-8558 Orbit, most sharded designs | n·λ; committee known in advance | simple; no VRF | committee is a target; Orbit counts only the core for finality | Hash-only possible (commit-reveal beacon); security is static or economic |
| Private sortition (VRF) | Algorand BA*, Chen–Micali, Abraham et al., Pando, Asynchronous Algorand | n·λ·polylog; λ ≈ 2,000–10,000 at 80% honest; every node receives λ messages per step | adaptive security (no after-the-fact removal), (1/3 − ε) resilience, partial synchrony or asynchrony | none recorded here | VRF needed. Hash-based (≈3 KB) and lattice (≈5 KB) VRFs exist; Algorand's own candidate expected 2027 |
| Almost-everywhere trees, no cryptography | KSSV, King–Saia, Gelles–Komargodski | Õ(1) (a.e.) to Õ(√n) (everywhere) per party; polylog rounds | no computational assumption; King–Saia is adaptive | no deployment; 2006 analysis gap repaired 2025 | Unconditional (private channels via ML-KEM) |
| Trees plus succinct certificates | Boyle–Cohen–Goel, Fernando–Gelles–Komargodski | Õ(1) per party asymptotically; unmeasured | everywhere agreement, balanced, checkable certificate | no deployment | LWE (BARGs), or hash-SNARK recursion, or one-way functions with a trusted key dealer |
| Sampling / metastable | Snowman on Avalanche (615 validators, 29 of them holding over a third of weight), Frosty, Blizzard | O(k) per node per round, O(log n + β) rounds | per-node cost independent of n; leaderless agreement step | 2024-02-23 six-hour stall (gossip bug starving queries); liveness proofs only for O(√n) adversary; proof at f < n/5 static | Agreement step needs only authenticated channels. No transferable finality proof |
| Probabilistic quorums | ProBFT | O(n√n) messages, 3 steps | fewer messages at moderate n | no deployment | VRF or hash for recipient sampling; signatures |
| Sample-based reliable broadcast | Guerraoui et al. (Murmur/Sieve/Contagion) | O(log n) per process | consensus-free dissemination and payments at scale | no deployment | signatures only; needs uniform peer sampling |
| Asynchronous, hash-only | Das et al., Feng–Lu–Tang, HashRand, FIN | Õ(n²) to O(n³) | no timing assumption, no setup | none deployed at scale | Hash-only today |
| Asynchronous, subquadratic | Cohen–Keidar–Spiegelman, Blum et al., Feng–Mai–Tang, Bacho et al. | Õ(n) to Õ(n^1.5) total | asynchrony below n² | none deployed | VRF-based ones are post-quantum if the VRF is; the 2026 balanced ones use discrete log or BLS and a dealer |
| Longest chain / sleepy | Bitcoin, Ouroboros, sleepy BFT | one block per slot to all; sleepy BA Ω(N²L) | unknown and fluctuating participation | slow probabilistic confirmation; no finality under partition | proof-of-work yes; proof-of-stake needs a VRF or public leaders |

---

## 11. What would a deeply subquadratic pqois consensus need

### 11.1 The smallest set of primitives the known protocols use

Collected from §2 to §8; "used by" lists the families that cannot do without it.

| # | Primitive | Used by | Post-quantum instantiation today | Cost |
|---|---|---|---|---|
| P1 | A member list with keys registered before the randomness that selects among them (bulletin-board PKI) | everything except the pure full-information tree protocols | yes: hash commitments on chain | on-chain registry; Boyle et al.'s cheapest construction needs the keys dealt honestly |
| P2 | Authenticated channels; private channels for King–Saia | all | yes: ML-KEM + MACs | — |
| P3 | A public seed that is unpredictable when keys are registered and refreshed per epoch or round | sortition, tree and committee assignment, recipient sampling | yes: commit-reveal with hash trees (EIP-8530's RANDAO replacement; biasable by withholding); HashRand (O(λ n log n) bits per node per beacon, asynchronous) | quadratic per beacon if unbiasable, so per epoch rather than per slot |
| P4 | Secret self-selection: a VRF | every *adaptively* secure subquadratic protocol except King–Saia | yes: X-VRF (≈3 KB proof, stateful), LB-VRF (≈5 KB, few-time), indexed hash VRF; generic PRF + commitment + hash-SNARK | 30 to 60 times the 80 B elliptic-curve proof; selective-opening security of these not checked by me |
| P5 | Either erasure of per-step signing secrets, or eligibility bound to the message content | same as P4 (Ducros et al. Thm 3) | yes: one-time hash signatures per (round, step) are ephemeral keys if the secret can be deleted after use | key trees must be derived so that used leaves are forgotten |
| P6 | A short proof that many members signed, mergeable up a tree | polylog-per-party everywhere agreement; any outside-checkable certificate at large n; Handel/Kauri-style aggregation | yes in principle: hash-SNARK recursion, or LWE batch arguments | measured single aggregates 185–230 KiB, 0.4–2.6 s to prove (prior-art `report.md` §5.2); a tree of them is unmeasured |
| P7 | A sparse communication structure that most honest nodes are well connected in (tree of committees, sampler, expander) | all almost-everywhere protocols; Bacho et al.'s dissemination | combinatorial, no cryptography | piece 10 |
| P8 | A quadratic fallback that the adversary can force but not profit from | Frosty; Gelles–Komargodski optimistic protocols | whatever the base protocol is (Generic Simplex) | worst case stays n² |
| P9 | For asynchrony: a common coin below n² | all asynchronous subquadratic results | only via a VRF (Cohen–Keidar–Spiegelman) or threshold cryptography that is not post-quantum; hash-only coins are at Õ(n²) or above | open |

The minimum for a *static* adversary is P1, P2, P3, P7 (public committees or a KSSV tree), plus P6 if every party must be reached with polylog bits. The minimum for an *adaptive* adversary is P1 to P5, which is Algorand's set, or P2 with private channels, erasures and synchrony, which is King–Saia's.

### 11.2 Three observations specific to pqois `[INFERRED]`

1. **pqois's current toolset is exactly the setting of the newest lower bound.** Hashes, MACs, one-time signatures and a public registry are "CRS plus incompressible signatures" in the sense of Ducros–Loss–Rambaud Thm 13, which gives Ω(n·t) transmissions in partial synchrony even when nothing goes wrong. Going below n² therefore requires adding P4 (a VRF), or P6 (succinct proofs), or changing the adversary or timing model. A cleverer message pattern on the current primitives cannot do it.
2. **Committee size does not shrink with n.** With the security level and honest fraction fixed, the committee is thousands of members (Algorand: 2,000 per step and 10,000 for the final step at 80% honest and 5×10⁻⁹). At about 4 KB per post-quantum committee message that is about 8 MB per step delivered to every node, against n × 952 B for one all-to-all hash-signed vote. The two are equal near n ≈ 8,000. Below that, flat voting is cheaper *and* deterministic. Ethereum's Orbit numbers tell the same story from the other side: 8,192 attesters × 1,894 B is about 15.5 MB of signatures per epoch, 485 KB per slot.
3. **The release share has its own floor.** A threshold-release share on COMMIT at threshold n − f over all validators means every node that opens the payload collects n − f shares: Θ(n) per node per slot regardless of how agreement was reached. A subquadratic consensus would have to hand the release key to a committee (the YOSO line: ePrint 2021/210, 2021/1290, 2025/2313, 2026/919, none read) or aggregate shares, and the sibling lanes L12 and L19 showed how delicate the timing of shares already is. This couples the consensus-scale question to the encrypted-mempool design.

### 11.3 Open problems between the literature and a design

1. **Is polylog-per-party everywhere agreement possible against an adaptive adversary, under any assumption?** Balanced Õ(1) results are static (Boyle–Cohen–Goel; Fernando–Gelles–Komargodski). Adaptive balanced results stop at Õ(√n) (King–Saia unconditionally; Feng–Mai–Tang asynchronously with discrete log). The √n lower bounds known are for static filtering or one-round boosts.
2. **Can the almost-everywhere tree line work in partial synchrony?** Every result in §3 and §4 is synchronous. Feng–Mai–Tang report the question of balanced subquadratic agreement in partial synchrony as posed by Boyle et al. and answer it only in a dealer model with discrete-log assumptions.
3. **Is there a post-quantum VRF with selective-opening security, many-time use and a proof near 1 KB?** Closest: X-VRF, LB-VRF, iVRF (ePrint 2021/302, 2020/1222, 2022/993), a 2026 lattice ring VRF (ePrint 2026/772, title only), and Algorand's unpublished candidate.
4. **Can a sortition protocol give third-party-checkable evidence of misbehaviour?** Closest: Sheng et al. (ePrint 2022/1513) on player replaceability and forensic support; Civit et al., "Scalable Accountable Byzantine Agreement" (ePrint 2025/1277, abstract: a generic transformation adding forensic support and accountability with subquadratic additive overhead). Neither read in full.
5. **What does repeated agreement cost?** All the scalable results are one-shot. Is the tree or committee rebuilt per decision, and what does a static tree reused for a chain concede to a slowly adaptive adversary? Closest: "Repeated Agreement is Cheap" (ePrint 2025/826), amortised broadcast (ePrint 2023/038), neither about trees.
6. **Is there a hash-only asynchronous common coin below n²?** Closest: Mizrahi–Wattenhofer (Õ(n^(7/3)), constant success probability), HashRand, Feng–Lu–Tang.
7. **Can a sampling protocol be live against Θ(n) Byzantine nodes without a quadratic fallback, and can its finality be made transferable without an aggregate signature?** Closest: Frosty, Blizzard. For the second half I found nothing.
8. **How large is a tree of post-quantum aggregates in practice?** Nobody has measured an SRDS. Closest measurable thing: Ethereum's pq-devnets (65,536 validators with leanVM aggregation, December 2026), whose numbers I did not obtain.
9. **Does almost-everywhere termination with a transferable justifier (Bacho et al.) have a post-quantum instantiation?** Their construction is a recursively shared BLS key. The property itself (a (1 − ν) fraction terminates, everyone who decides is right and can prove it) fits a chain better than classical almost-everywhere agreement, because a node that did not terminate can be handed the proof later.
10. **Which honest nodes get left out, and can an adversary choose them?** In almost-everywhere protocols the isolated o(1) fraction is determined by the adversary's placement. For a chain with a fixed validator set that is a targeted-censorship question; I found no paper that treats it as one. Abraham–Stern (ePrint 2022/730, abstract) connect Dolev–Reischuk-style bounds for "all-but-m" crusader broadcast to eclipse attacks, which is the nearest.

---

## 12. Open variables for pqois

Each is a choice this piece leaves open, with the options worth keeping and what would decide. None is recommended here.

**V1. The validator-count regime the protocol is designed for.**
- (a) Hundreds, flat all-to-all (the current working direction).
- (b) Thousands to tens of thousands with a committee per slot.
- (c) Unbounded, with almost-everywhere agreement and succinct certificates.
- Decides: the membership design from piece 01 (how many members there can be without token staking), and a byte budget per slot. Observation 2 of §11.2 puts the crossover between (a) and (b) near 8,000 for hash-based votes. (b) and (c) conflict with "n ≥ 3f+1 known validators" only in resilience: they tolerate (1/3 − ε).

**V2. If a committee: chosen in public or in private.**
- (a) Public, from a beacon (Orbit, Dfinity): hash-only, static or economic security.
- (b) Private, by VRF (Algorand, Abraham et al.): adaptive security, needs P4 and P5.
- (c) No committee but private recipient sampling (ProBFT, King–Saia's request labels).
- Decides: whether the threat model includes an adversary that corrupts or denial-of-services named validators within a slot. Without staking there is no slashing to make a public committee economically safe, which weighs against (a) as Ethereum justifies it. A measured post-quantum VRF with a selective-opening proof would decide (b).

**V3. What a third party is shown as proof of finality when n is large.**
- (a) A list of signatures from everyone (current; fine to about 10³).
- (b) A hash-SNARK aggregate (EIP-8530 style; SRDS).
- (c) Signatures of a sampled committee (compact-certificate style; Orbit's core).
- (d) Nothing transferable; verifiers sample (Snow style).
- Decides: bridge and light-client requirements (other pieces), and measured prover cost. (d) conflicts with "accountability evidence a third party can check".

**V4. Adversary and erasure model.**
- (a) Static or slowly adaptive.
- (b) Adaptive without after-the-fact removal, with erasures (one-time hash keys make this cheap).
- (c) Strongly adaptive, accepting almost-everywhere termination (Bacho et al.) or n².
- Decides: an explicit statement of what a validator's operator can lose and how fast. Prior-art `report.md` §5.2 already notes that one-time keys make restart dangerous; erasures add a second durability requirement (forgetting must be as reliable as remembering).

**V5. Timing model on the scalable path.**
- (a) Partial synchrony throughout (sortition protocols only).
- (b) Synchrony for a scalable optimistic path with a partially synchronous fallback.
- (c) Asynchrony (needs a VRF-based coin).
- Decides: whether a synchronous-only fast path can be made safe to be wrong about; the almost-everywhere line offers nothing for (a) today (§11.3 question 2).

**V6. One protocol or two.**
- (a) A single quadratic protocol.
- (b) A cheap common-case protocol with a quadratic fallback (Frosty; Gelles–Komargodski optimistic; Thunderella, not read).
- Decides: proof and implementation budget. The fallback boundary is where Frosty needed its most careful argument ("interactions between the different modes of operation do not impact consistency").

**V7. Whether the release threshold is over all validators or a committee.**
- (a) All validators, n − f (current working direction; Θ(n) per node per slot).
- (b) A per-epoch or per-slot committee holding the release key.
- Decides: L12/L19's leak analysis redone for a committee, and the cost of handing a key between committees with post-quantum primitives. Not this lane's subject; flagged because it bounds what any consensus-side saving can achieve.

**V8. Sampling-based agreement as a component.**
- (a) Not at all.
- (b) As a pre-agreement or mempool-convergence step in front of a quorum protocol.
- (c) As the agreement itself with a quorum fallback.
- Decides: whether its tolerance (O(√n) for fast liveness; f < n/5 proved for safety) is acceptable anywhere in the design, and whether (b) reduces what the quorum protocol has to carry. (c) conflicts with n ≥ 3f+1 and with checkable evidence.

---

## 13. Where this differs from the brief or the prior-art report

- **Brief: "Frosty by Buchwald/Lewis-Pye/Roughgarden et al."** The authors on arXiv 2404.14250v6 are Buchwald, Buttolph, Lewis-Pye, O'Grady and Sekniqi. Roughgarden is not an author.
- **Brief: "what Avalanche mainnet actually runs in 2026 including any move to Simplex".** The Primary Network runs Snowman. Simplex is an experimental per-L1 engine since avalanchego v1.14.2 and the ACP index has no proposal to change the Primary Network.
- **Prior-art `report.md` §1 item 1 and §5.2: "No compact post-quantum quorum certificate exists".** Still true for constant size and for anything deployed. In theory, polylog-size certificates under LWE or from recursive hash-based proofs do exist (§4), for a static adversary. And §5.2's leanXMSS-plus-leanVM row is now a draft Ethereum EIP (8530) with a competing draft (8558) that avoids aggregation; EIP-8558 gives the XMSS signature as 1,894 bytes, which is a different scheme and size from the 952 B WOTS-TS figure the prior-art report takes from Alpenglow.
- **Prior-art `report.md` §5.2: DQS shows consensus can run with no aggregate on the critical path.** Consistent with the lower bound in §2: removing certificates removes bytes per message, not the n² message count.
- **The foundation of the almost-everywhere line had an unproved step.** Any design that cites King–Saia–Sanwalani–Vee should cite the 2025 repair (ePrint 2025/1016) with it.
- **Solana.** The prior-art notes treat Alpenglow as specified and simulated; Votor has been live on mainnet since 2026-10-21 according to solana.com snippets I did not open.
- **Asynchronous Algorand (ePrint 2025/303).** The abstract says "< (1/3 − ε)n"; Thm 1.1 as printed says "f < (1/3 + ε)n". I take the abstract as intended and did not resolve it.

---

## 14. What I did not read

Papers named in the lane brief that I did not open, relying on later papers' descriptions:
- Dolev and Reischuk 1985; Dwork, Peleg, Pippenger, Upfal 1988; King, Saia, Sanwalani, Vee 2006 (both papers); King–Saia DISC 2009; King, Lonargan, Saia, Trehan 2011; Braud-Santoni, Guerraoui, Huc 2013 (ACM abstract only, via search); Holtby, Kapron, King 2008.
- Chen–Micali (arXiv 1607.01341, downloaded, unread); Chen, Gorbunov, Micali, Vlachos (ePrint 2018/377, converted, unread).
- HoneyBadger, Dumbo and successors (abstract-level or recall only); JUMBO not located.
- Kauri and Hashgraph (recall only); HotStuff and HotStuff-2 (recall only).
- 3SF (arXiv 2411.00558) and D'Amato–Zanolini single-slot finality (ePrint 2023/280): not read; leanroadmap.org seen only as a search snippet.

Read only as abstracts or first pages: Boyle–Cohen–Goel beyond §1.1 and part of §1.2; Gelles–Komargodski (both) beyond §1; Fernando–Gelles–Komargodski beyond Thm 1.1; Bhangale et al. 2025/1016; Bacho et al. 2026/2627; Feng–Mai–Tang 2026/998 (abstract, both tables); Blum et al. 2020/851; Cohen–Keidar–Spiegelman beyond §2; Asynchronous Algorand; all four Avalanche papers beyond their introductions; ProBFT; Scalable Byzantine Reliable Broadcast; Handel; Pando; the post-quantum VRF papers; "Consensus through Herding"; Sheng et al. 2022/1513; Tang–Ye 2026/960; Abraham–Stern 2022/730; Internet Computer Consensus; Dfinity.

In Abraham et al. I read §1, §2, the Thm 4 and Thm 13 statements, §4.2 and §9.4's opening, not the proofs or the protocols of §5 and §6. In Ducros–Loss–Rambaud I read the abstract, §1.1, the start of §2.1, Table 1, and Thm 13's statement, not the proofs or §5.1's signature model. In King–Saia I skipped the appendix and most of §3.

Claims left at `[RECALL]`: Ethereum's two-epoch finality; ICP subnet sizes; Avalanche stake-weighted sampling; the Median and 3-Majority statements; Hashgraph and Kauri descriptions; HotStuff's linearity; everything in §9 except the Tang–Ye abstract and the Abraham et al. remark.

Claims left at `[SEARCH]`: Alpenglow activation date and Solana validator counts; Algorand round time and stake; the Avalanche 2024-02-23 incident (a news article quoting the incident report); the Ethereum May 2023 post-mortem; ICP post-quantum forum threads; Hedera's permissioned status; Braud-Santoni's abstract; arXiv 2501.00337.

Not checked at all: Algorand's current committee sizes and any Algorand or ICP incidents; whether Frosty's liveness module is in avalanchego; whether the LWE batch-argument CRS is transparent; selective-opening security of the post-quantum VRFs; measured numbers from Ethereum's pq-devnets; the content of ACP-75; the outcome of Ethereum's 22 December 2026 call (tomorrow); post-activation incidents on Solana.

Thin parts of this piece: §8 (aggregation trees, Hashgraph, HotStuff) and §9 (longest chain) are mostly orientation; §5.3 (Internet Computer) is abstract-level; the federated family is a pointer only. The pq.ethereum.org page describes its own roadmap as an unchecked review draft, and the two EIPs are days old and provisional.

One ePrint paper wanted and not in the mirror: 2026/2194 (already on the WANTED list per the prior-art report); I added nothing to WANTED.md.

---

## 15. Files

Written:
- `~/dev/pqois/docs/landscape/02-consensus-scalable.md` (this file).
- `<scratch>` (title search over the ePrint mirror's `live.jsonl`).
- `<scratch>` (pdftotext output: `e<year>-<num>.txt` for ePrint papers, `a<arxiv-id>.txt` for arXiv, `kingsaia.txt`, `fgk-lwe.txt`).

Downloaded to `<scratch>`:
- arXiv PDFs: 1607.01341, 1805.03391, 1805.04548, 1906.05132, 1906.08936, 1908.01738, 2002.06545, 2210.03423, 2401.02811, 2404.14250, 2405.04606, 2411.00558, 2603.02071, 2609.09623, 2611.06479.
- `fgk-itcs2024-lwe.pdf` (LIPIcs.ITCS.2024.46).
- `avalanchego-RELEASES.md`, `ava-simplex-README.md`, `ACPs-README.md`, `snowball-parameters.go`, `avax-validators.json` (platform.getCurrentValidators, 2026-12-21).
- `eip-8530.md`, `eip-8558.md`, `eip-8483.md` (ethereum/EIPs master), `phase0-beacon.md`, `phase0-validator.md` (consensus-specs), `pq-eth-plan.html` and `.txt`.
- `algorand-pq-roadmap.html` and `.txt`; `solana-alpenglow.html` and `.txt` (page is script-rendered; nothing usable).

Added to `~/paperbin/` (each with a `.txt` beside it; none was there before):
- `2016-chen-micali-algorand-1607.01341.pdf`
- `2018-hanke-jalalzai-williams-dfinity-consensus-system-1805.04548.pdf`
- `2019-abraham-chan-dolev-nayak-pass-ren-shi-communication-complexity-byzantine-agreement-revisited-1805.03391.pdf`
- `2019-begassat-gailly-kolad-liochon-handel-multisignature-aggregation-1906.05132.pdf`
- `2019-guerraoui-kuznetsov-monti-pavlovic-seredinschi-scalable-byzantine-reliable-broadcast-1908.01738.pdf`
- `2019-rocket-yin-sekniqi-vanrenesse-sirer-snow-avalanche-metastability-1906.08936.pdf`
- `2020-cohen-keidar-spiegelman-not-a-coincidence-subquadratic-async-ba-2002.06545.pdf`
- `2022-amores-sesar-cachin-tedeschi-when-is-spring-coming-avalanche-security-analysis-2210.03423.pdf`
- `2024-amores-sesar-cachin-schneider-analysis-of-avalanche-consensus-2401.02811.pdf`
- `2024-avelas-heydari-alchieri-distler-bessani-probft-probabilistic-bft-2405.04606.pdf`
- `2024-buchwald-buttolph-lewispye-ogrady-sekniqi-frosty-snow-liveness-2404.14250.pdf`
- `2024-damato-saltini-tran-zanolini-3-slot-finality-ethereum-2411.00558.pdf`
- `2024-fernando-gelles-komargodski-scalable-distributed-agreement-from-lwe-itcs2024.pdf`
- `2026-mizrahi-wattenhofer-subcubic-coin-tossing-asynchrony-without-pki-2603.02071.pdf`
- `2026-dufay-wattenhofer-optimal-subcubic-byzantine-agreement-plain-pki-2611.06479.pdf`

ePrint papers read from the local mirror (not copied): 2017/454, 2019/251, 2020/130, 2020/851, 2020/1222, 2021/302, 2021/632, 2022/730, 2022/993, 2022/1513, 2023/154, 2023/751, 2023/1139, 2023/1755, 2024/664, 2024/677, 2024/1710, 2025/303, 2025/826, 2025/1016, 2025/1277, 2026/052, 2026/479, 2026/960, 2026/998, 2026/2627.
