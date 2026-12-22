# pqois: timed release, and whether any post-quantum time lock is fair to ordinary hardware

Research lane, 21 December 2026. The question, from ember: "i think pq time locks are inefficient or something? … designing for ASICs doesn't seem right to me, vs the little man." The use is the liveness fallback of `thresholds-and-overlap.md` §2 (T&O below): a secret held n-of-n, or at a high threshold, that must open at a deadline even if a holder withholds.

Tags. `[READ x, lines a–b of N]`: I read those lines of the extracted text. `[READ via X]`: a sibling file or an earlier lane read it and I rely on that. `[SNIPPET]`: a search-result excerpt only. `[RAN]`: output of `scripts/timed/timed_costs.py`. `[INFERRED]`: my reasoning. `[RECALL]`: from memory, unchecked.

---

## 0. Answers in brief

1. **Yes, they are inefficient, and the inefficiency is a theorem for the conservative kind.** A puzzle built from hashes alone costs its maker as much work as the delay it buys (Mahmoody–Moran–Vadhan; it survives quantum solvers). The measured instance, leanSeal, costs 0.70 seconds of a ten-core laptop per second of delay, and that figure rests on a guess about a chip nobody has built. The same paper says the guess could be wrong by 2.7 times, which would cut every delay by that factor with no evidence left behind.
2. **No post-quantum time-release primitive is fair to ordinary hardware.** For every sequential function I found, custom silicon is faster than a laptop core: 6.6 times for chained SHA-256 as assumed by its own authors (2.4 to 8 across their circuit model, 18 at the figure they say is not ruled out), 4 to 7 for class-group squaring (shipped), 19 for RSA squaring on an FPGA (measured) and hundreds on a projected ASIC. Functions bound by memory latency are level across commodity machines (within 2 to 4.5 times) and their own specification concedes 10 to 45 times to a wafer of on-die SRAM.
3. **The cost of the asymmetry falls on the maker.** Opening needs one fast honest solver, since a solved key is public. Making needs every maker to pay for the fastest chip that might exist. A laptop core opens a hash puzzle 5.6 delays late; a maker who wants one day of secrecy pays 16.8 laptop-hours and cannot prove the puzzle is well formed (a proof costs over a thousand times the build).
4. **The sublinear post-quantum puzzles are not a way out yet.** The isogeny puzzle builds a "one-hour" lock in 2.9 minutes, where the hour is measured in SageMath on one laptop and rests on a sequentiality conjecture published this year. The lattice puzzles evaluate the delay function under homomorphic encryption and have no implementation. Both put the delay in big-integer or lattice arithmetic, where the hardware gap is largest and least measured.
5. **Verifiable delay functions and proofs of sequential work are clocks. They hold no secret and release nothing.** Encrypting to a clock needs witness encryption or delay encryption. Witness encryption for NP became implementable this year at 7.88 GiB per ciphertext, on pairings. No post-quantum form is practical.
6. **The only time-release that is post-quantum, cheap for every role and independent of hardware is release by chosen authorities on a clock**: construction A's clock lane. Maker, authority and opener all run on a phone. Its trust is "fewer than a quorum of the authorities I named release early", which a participant can diversify. A hardware bet cannot be diversified by anyone.
7. **Recommendation: skip puzzles for the deadline fallback.** Use the conditioned form with a clock atom. Keep the one- or two-second pad for blind simultaneous release, where it solves a different problem (the informed veto). Offer a short pad (up to about a minute) as an opt-in template for participants who will accept no authority at all. §6 has the detail.

---

## 1. What is being asked of time

### 1.1 The shapes a deadline open can take

Policy language as in T&O §2.2. S is the holder set, R a standing authority, W a delay.

| Shape | Policy | Who makes the timed part | When its clock starts |
|---|---|---|---|
| Clock fallback | AllOf(S) OR (t′-of-S AND clock(R, D)) | R's committed calendar; nobody computes | at height D of R's home chain |
| Stall fallback | AllOf(S) OR (t′-of-S AND stall(R, lane, D)) | as above | at D, and only if no release is on record |
| Timed pad at dealing | AllOf(S) OR pad(W) | the dealer | when the pad is first exposed |
| Decaying threshold | AllOf(S) OR (t′-of-S AND pad(W)) | the dealer | when the pad is first exposed |
| Blind escrow at release | each holder posts its share under pad(ω), ω of a second or two | each holder | when it posts |

Three properties separate the rows `[INFERRED]`.

- **A pad's clock starts at exposure, and D − t₀ of secrecy costs D − t₀ of work.** A pad cannot wait for the deadline and then run for a second. A holder who means to withhold will not make one, so the dealer makes it at dealing, and it runs for the whole life of the secret.
- **A pad cannot be conditional.** It opens whether or not anyone stalled (T&O §2.3, last line). "Timed pad at dealing" is therefore a second way in from the first moment, open to anyone with a fast chip and no corrupt holder at all. "Decaying threshold" is the sound form: the pad hides extra shares, so its solver still needs t′ holders.
- **Blind escrow does nothing for a holder that never posts.** It removes the informed veto. It is not a deadline mechanism.

So the comparison that matters is between two atoms in the same position: clock(R, D) and pad(W). Either one, opened early, lowers the threshold from n to t′ and leaves no evidence.

### 1.2 Two numbers describe every computational lock

Let ℓ* be the time of one sequential step on the fastest hardware that exists or could be built, ℓ_cpu the same on an ordinary core, and P the maker's throughput in steps per second across all its cores (or its GPU).

- **Latency advantage** A = ℓ_cpu / ℓ*. An honest core opens A times later than the fastest chip. A lock can be both private until t₁ and open by t₂ only if A ≤ (t₂ − t_start)/(t₁ − t_public) `[READ via T&O §2.3, Naraghi Thm 2]`.
- **Maker cost per second of delay**, for a hash-only lock, is 1/(P·ℓ*) seconds of the maker's machine `[READ leanSeal §5.2]`. The product P·ℓ* is the figure of merit: commodity throughput times best-possible latency. At the assumed chip it is 1.4 for a laptop CPU as measured (1.6 from raw hash rates) and 10 for a laptop GPU `[RAN §A]`.

The maker's problem is throughput, where commodity GPUs help. The opener's problem is latency, where nothing commodity helps `[INFERRED]`.

### 1.3 Who the little man is

- **As maker**: pays 1/(P·ℓ*) per second of delay, for a chip that may not exist. This is the cost that cannot be shared or cured.
- **As opener**: opens A times late on its own, but needs only one honest fast solver anywhere, because a solved key is public and checked with one hash `[READ leanSeal §2]`. Chia cured this side by shipping ASICs (§3.4).
- **As the one who is harmed when the bet fails**: an early read by a faster chip is silent, unattributable and irreversible, the worst row of T&O §2.7.

---

## 2. What is proved

| Statement | Model | Source |
|---|---|---|
| No puzzle from a random oracle needs "more parallel time to solve than the total work required to generate". A matching construction exists: "one round of n parallel queries" to make, "n rounds of serial queries" to solve. | Classical ROM | `[READ MMV11, lines 9–30 of 556]` |
| The same with a quantum solver: for an n-query classical generator the attack "only asks O(n) (also classical) queries". The MMV chain "is also secure against quantum solvers who ask n − 1 rounds". | QROM | `[READ eprint 2023/932, lines 1–140 of 2,007]` |
| A puzzle that is itself a quantum state escapes: "generation in one oracle round, solving in at most T oracle rounds". The puzzle is a product of BB84 states, so it needs quantum senders and solvers and cannot be posted on a classical ledger `[INFERRED]`. | QROM, quantum puzzle | `[READ eprint 2026/2387, lines 1–40 of 1,332]`; `[SNIPPET arXiv 2609.38894]` |
| "VDFs do not exist in the random oracle model", which "rules out black-box constructions" from one-way functions, permutations and collision-resistant hashes. Extended to private-coin and expensive setup. | ROM | `[READ eprint 2024/766, lines 1–42 of 1,603; eprint 2025/1773, lines 1–42 of 1,566]` |
| Delay encryption from hashes: "with a cheap setup, the delay is limited by the cost of one encryption". With a long setup, a unique checkable slot key would be a VDF. "No method is known that opens independent puzzles for less than one full solve each." | ROM | `[READ leanSeal §8.1, lines 1238–1258 of 1,849]` |
| Proofs of sequential work do exist from hashes, with Θ(T) prover hashing and O((λ log T)/δ) communication, and Cohen–Pietrzak's is secure against quantum provers. | ROM, QROM | `[READ eprint 2026/2569, lines 1–42 of 1,009]`; `[SNIPPET eprint 2020/1305 abstract]` |
| The foundations of timed cryptography "are not well understood": analyses do not compose, and some treat a trapdoor function's steps as random-oracle steps. | position paper | `[READ eprint 2024/1529, lines 1–45 of 529]` |

Reading `[INFERRED]`: from hashes one gets a lock with linear maker work and a clock (PoSW) with a cheap check, and nothing in between. Anything better is an algebraic assumption plus a sequentiality assumption.

---

## 3. The options

### 3.1 Chained hashes (Mahmoody–Moran–Vadhan; leanSeal)

The maker runs n chains of m SHA-256 steps in parallel and hides each chain's start under the previous chain's end. An opener must run them in series.

Measured and stated by its authors `[READ leanSeal, lines 1–350, 652–802, 1238–1330, 1632–1735 of 1,849]`:

- One chain step: 23.2 ns on an Apple M4 core, 37.4 ns on an EPYC 9554P core. The fastest published SHA-256 core is 13.0 ns (7 nm synthesis, "not a fabricated chip"). A circuit model for a chip built for chains gives 2.9 to 9.7 ns; "no such chip has been built".
- The design point is ℓ* = 3.5 ns, "3.7 times faster than the fastest published design that we know of" and "6.6 times faster than one core of the M4 laptop". "We do not claim 3.5 ns is a lower bound." At 1.3 ns, "the advantage A = 10 that Appendix C does not rule out", the 30-second reference puzzle "opens in 11.2 s, before the deadline". Drake's earlier figure for RSA delay functions was A_max = 10.
- Bitcoin miners say nothing about ℓ*: they run near threshold voltage for energy per hash; Bonanza Mine would take 40 to 47 ns per compression.
- Maker: "about 0.70 seconds of a laptop's time, with all its cores busy, per second of delay (0.097 on the M4 Max GPU, amortized over a batch that takes hours)". A 30 s lock is 2³³ hashes, 21 s to build, 452 B, 3 min 21 s to force on one laptop core.
- "No efficient check of puzzles is known, and a malformed puzzle is cheaper than a well-formed one." The paper's answer is a bond and a bisection game.
- Quantum: the idealised puzzle keeps its delay in the QROM; "carrying this over to leanSeal's exact encoding has not been done; our bound is classical".
- "Waiting for today's finality makes every cost sixty times larger"; the puzzle "should not wait in a public mempool".
- The code was written and audited by AI models; "no human cryptographer has reviewed the code or the format". The paper is from October 2026 and is not peer reviewed. An Ethereum call on 9 December raised leanSeal as an alternative and nobody present could speak to it `[SNIPPET ethereum-magicians.org, Encrypt The Mempool #13]`.

What a delay W costs at ℓ* = 3.5 ns `[RAN §A]`:

| W | hashes | build, laptop CPU | build, laptop GPU | forced open, one core | if the chip is 1.3 ns, hidden for | proof of good form |
|---|---|---|---|---|---|---|
| 2 s | 5.7 × 10⁸ | 1.4 s | 0.2 s | 13 s | 0.7 s | 28 min |
| 12 s | 3.4 × 10⁹ | 8.4 s | 1.2 s | 80 s | 4.5 s | 2.8 h |
| 30 s | 8.6 × 10⁹ | 21 s | 2.9 s | 3.3 min | 11 s | 7.0 h |
| 10 min | 1.7 × 10¹¹ | 7 min | 58 s | 66 min | 3.7 min | 5.9 d |
| 1 h | 1.0 × 10¹² | 42 min | 5.8 min | 6.6 h | 22 min | 35 d |
| 1 d | 2.5 × 10¹³ | 16.8 h | 2.3 h | 6.6 d | 8.9 h | 845 d |
| 30 d | 7.4 × 10¹⁴ | 21 d | 2.9 d | 199 d | 11 d | — |

The last column uses the fastest published prover for batched SHA-256, 338,000 compressions per second multithreaded, "a 170× overhead over native execution" single-threaded `[READ eprint 2026/1329, lines 1168–1170 of 2,292]`. The prover has a hash-chain mode and was measured on an M4 Max `[READ same, grep hits at lines 13, 1014–1035, 1123]`. A proof that a 30 s puzzle is well formed takes 7 hours against 21 s to build it, over a thousand times as long `[RAN §A]`. Cut-and-choose is no better: checking an opened puzzle means recomputing its chains `[INFERRED]`.

Verdict `[INFERRED]`: sound assumption (the most conservative available), honest paper, and usable up to about a minute. Past ten minutes the maker's cost, the opener's lag and the unverifiability all grow in step, and a deadline a day out is not a laptop's job.

### 3.2 Algebraic post-quantum puzzles

**Lattices.** Encryption time log T with a one-time public-coin preprocessing, or √T without, assuming "any sequential function f" and circular small-secret LWE `[READ eprint 2025/047, lines 1–30 of 1,493 and grep hits]`. The construction alternates reusable garbled circuits with FHE evaluation of the step circuit (its §5–6, seen only through grep), so the solver runs the delay function under FHE. No parameters, no implementation. Bitansky–Garg improve √T to T^ε `[READ via eprint 2026/2306, line 118]`. A 2026 paper gives the first lattice delay encryption, from decomposed LWE and a space-bounded sequential function, also without parameters `[READ eprint 2026/2094, lines 1–60 of 1,851 and grep hits]`. A black-box compiler turns any puzzle into a timed commitment, giving "the first TC that is plausibly post-quantum secure" on paper `[READ eprint 2024/1786, lines 1–30 of 1,703]`.

**Isogenies.** Generation in √T·poly(log T, λ), security in the QROM "under a new conjecture about the sequentiality of pushforward isogeny computations", and a SageMath prototype: "for a one-hour target delay, total puzzle generation, including setup, takes 2.9 minutes serially", 302 KB; one day, 13.7 min and 1.37 MB. The authors: "production deployment would require careful parameter tuning and benchmarking of the sequential computation on powerful or dedicated hardware, which is beyond our scope" `[READ eprint 2026/2306, lines 96–175 and 1660–1790 of 3,139]`.

The "hour" is an hour of SageMath on an M3. If the fastest solver is F times faster than that, an hour of real secrecy needs a target of F hours, and generation grows by √F `[RAN §B]`:

| real secrecy | F = 1 | 10 | 100 | 1,000 |
|---|---|---|---|---|
| 1 h: build | 2.9 min | 9.2 min | 29 min | 92 min |
| 1 h: size | 0.30 MB | 0.93 MB | 2.9 MB | 9.3 MB |
| 1 d: build | 14 min | 45 min | 2.4 h | 7.5 h |

F is unknown. It contains the gap from SageMath to tuned code and the gap from a CPU to a chip, and the second is the large one for big-integer modular arithmetic (§3.4). Even at F = 1,000 the maker pays less than for the hash chain: 92 core-minutes against 420 for an hour, 7.5 core-hours against 168 for a day. So √T is a real gain for long delays. Its price is a conjecture a few months old, megabytes per puzzle, and an honest solver who is F times slow: at F = 1,000 the SageMath solver needs 42 days for the hour `[INFERRED]`, `[RAN §B]`.

**Isogeny timed commitments.** Non-interactive timed commitments and timed public-key encryption from "verifiable random functions, trapdoor delay functions and NIZK proof systems", instantiated from isogenies, with commitments of 2,328 bits `[READ eprint 2026/057, lines 1–45 of 2,033 and grep hits]`. I did not read which sequentiality assumption it uses or its setup.

### 3.3 Delay functions and proofs of sequential work

These certify that time passed. None releases a secret `[INFERRED]`: turning a delay function's output into a key needs a maker who knows the output early (which is a puzzle) or delay encryption.

| Family | State | Post-quantum |
|---|---|---|
| RSA and class-group squaring (Wesolowski, Pietrzak; Chia) | deployed | no `[RECALL]` |
| Isogeny VDF with pairings (De Feo–Masson–Petit–Sanso) and delay encryption (Burdges–De Feo) | "the use of isogenies does not magically make our functions post-quantum (in fact they can be broken with a discrete logarithm computation)"; "quantum annoying" at best; trusted setup | no `[SNIPPET eprint 2019/166, 2020/638]` |
| Isogeny walks proved by a SNARK; a "weak" algebraic isogeny VDF; Gordias (Richelot chains) | research; "practical implementation … poses significant challenges" | claimed `[SNIPPET eprint 2021/1289, 2023/1197]`; Gordias unread |
| Lattice VDF, Papercraft | implemented: "executes in over 6 minutes and can be verified in just 7 seconds", proof 15.38 MB, "prover runtime around 4 hours" | plausibly; a new lattice sequentiality assumption `[READ eprint 2025/879, lines 1–25, 137–138 of 1,710]` |
| Algebraic (MinRoot, VeeDo, Sloth++) | "the latency of exponentiation can be reduced using parallel computation, against the preliminary assumptions"; the Ethereum project "has been put on hold following our results" | no for the field arithmetic `[READ eprint 2024/873, lines 1–25, 255–256, 1533 of 2,136]` |
| Hash chain plus a hash-based SNARK | the chain is sequential and the proof is parallel: at 338,000 proved compressions per second on ten cores, keeping pace with one CPU evaluator takes about two hundred cores, and with a 3.5 ns chip several thousand | plausibly `[INFERRED from eprint 2026/1329]` |
| Proofs of sequential work | optimal constructions known (§2) | yes in the QROM |

**How the two big efforts ended.** Ethereum: after an attacked RSA setup ceremony and then MinRoot, "At present we do not recommend using VDFs within Ethereum"; "honest users must employ high-end ASICs to establish a fast baseline"; the episode "highlights our lack of understanding of what attacks to look for when designing VDFs" `[SNIPPET ethresear.ch, statement on the MinRoot report, 2023]`. In October 2025, Buterin: "Currently there is no VDF construction that fully meets Ethereum researchers' requirements" `[READ via eprint 2025/637, lines 1227–1231, which quotes his post]`. Chia: shipped. ASIC timelords went live in October 2023 at about a million iterations per second, "approximately four times the speed of the fastest non-ASIC timelords", and were distributed to community operators in 2024; "any user with a CPU can be a timelord" as a fallback `[SNIPPET docs.chia.net/chia-blockchain/architecture/timelords; chia.net blog, 10 June 2024]`. Chia's answer to the hardware gap was to build the fastest chip and hand it out. Its function is not post-quantum.

### 3.4 Hardware asymmetry, and the attempts to remove it

Measured or stated latency advantage of the best hardware over an ordinary core:

| Function | Ordinary core | Best hardware | Advantage | Basis |
|---|---|---|---|---|
| Chained SHA-256 | 23.2 ns (M4) | 13.0 ns published core; 2.9–9.7 ns model; 3.5 ns assumed; 1.3 ns not ruled out | 1.8; 2.4–8; 6.6; 18 | `[READ leanSeal Table 4, App. C]`, `[RAN §A]` |
| The same, as Solana saw it | — | "most likely will be within 30%"; elsewhere "under 5x–10x" with cooling | 1.3 to 10 | `[SNIPPET solana.com Proof of History; solana-labs issue 388]` |
| Class-group squaring | 135k–260k ips | 1.0M ips ASIC | 3.8–7.4; 17 against the ASIC's own host CPU | `[SNIPPET Chia docs and issue 17863]`, `[RAN §D]` |
| RSA-2048 squaring | 1,287 ns (i7-6700, GMP, LCS35 in 3 y 3 mo) | 66 ns FPGA (2 months); "low single digits of nanoseconds" projected ASIC | 19 measured; 250–1,300 projected | `[SNIPPET Rivest's LCS35 slides; CSAIL news; Supranational]`, `[RAN §C]` |
| RSA-1024 squaring | — | 25.2 ns FPGA, contest winner | — | `[SNIPPET VDF Alliance round 2]` |
| MinRoot field squaring | — | 0.9 ns, 12 nm ASIC | — | `[READ eprint 2024/873, lines 255–256]` |
| Memory read, commodity DRAM | 40–50 ns DDR5 | HBM3 1.3× faster; on-die SRAM 1–5 ns | 1.3; 10–45 | `[READ PoSME, grep hits of 666]`, `[SNIPPET IETF draft-condrey-posme-00 §5.5.1]` |

Three ideas for levelling the field, and where each stands.

**Memory latency.** The oldest form of ember's objection is Abadi, Burrows, Manasse and Wobber (2003): "the disparity in client CPU speed constitutes one of the significant obstacles to widespread adoption of any scheme based on a CPU-bound moderately hard function". Across five machines a CPU-bound task varied 17.5 times and their memory-bound one 4.5 times; "although the clock speeds of the machines vary by a factor of 12, the memory read times vary by a factor of only 4.2" `[READ Abadi et al., lines 100–118, 1095–1182 of 1,309]`. PoSME (April 2026, one author, not reviewed) makes a sequential version: pointer chasing over a 1 GiB mutable arena, hashing under 3% of a step, a claimed "∼2× ASIC bound", GPUs 14 to 19 times slower than a CPU `[READ PoSME, abstract and grep hits]`. Its paper compares DRAM with DRAM. Its IETF draft concedes the rest: "Optimal ASIC designs that integrate massive SRAM (1-5ns access) could achieve a 10-45x advantage over commodity DDR5", with wafer-scale integration as "the existence proof" `[SNIPPET draft §5.5.1]`.

So memory latency is level among machines one can buy, and not against a funded adversary, unless the arena is too large for any on-die memory (tens of gigabytes), which nobody has analysed `[INFERRED]`. One property is worth a measurement: a maker's core waits on memory and can keep about ten cache misses in flight `[RECALL]`, so it could run that many walks at once and P·ℓ* could be several times better than for SHA-256 even at equal A. A read-only shared table (Dwork–Goldberg–Naor's form) rather than PoSME's mutable arena would let all of a maker's chains share memory. This is a research bet, §7.

**CPU-shaped work.** RandomX makes the work look like a general-purpose processor. Its auditors: the advantage "is hard to quantify (and even to define rigorously)"; a simple VLIW design "allows for IPC execution rates of RandomX rivaling that of Conventional CPU"; the goal is "not to make ASIC implementations … impossible - merely, to make them economically unviable" `[SNIPPET Kudelski and X41 audit reports, 2019]`. That is an economic argument about throughput per dollar. A lock needs a bound on the latency of one chain, against an adversary who needs one chip.

**Hand out the chip.** Chia's route. It fixes the opener's side. It does not help a maker, who must still budget for a faster chip than the public one.

**Physics.** A puzzle whose step is a response from a physical unclonable function anchors delay to "the intrinsic, hardware-bounded evaluation latency of silicon" `[SNIPPET arXiv 2607.17328 abstract]`; it needs the device, so it is a hardware token. Delay from signal travel between satellites has "a known lower bound given the physical distance" `[READ eprint 2023/405, lines 1–28 of 3,876]`; it needs satellites. A trusted enclave's clock is outside its trusted base and can be manipulated by its host `[SNIPPET arXiv 2507.20851, 2512.10732]`.

### 3.5 Witness encryption over a public chain

Liu, Jager, Kakvi and Warinschi encrypt to the statement "a valid chain of length x exists", so that "even receivers with relatively weak computational resources should immediately be able to decrypt after the deadline, without any interaction". The chain is a "computational reference clock" and the assumption is that nobody can "outperform the huge computational resources" of the miners `[READ eprint 2015/482, lines 20–26, 112–229 of 2,324, partly by grep]`. This is the one design where the delay is the chain's clock and no party holds a key.

It needs extractable witness encryption. In 2026 that became implementable: Praxis encrypts to a Groth16 verifier on BN254, "ciphertext is 7.88 GiB, encryption takes 2³⁴·² base-field multiplications", proved "extractable in the bilinear generic group and random oracle models under Module-SIS" `[READ eprint 2026/2971, lines 1–24 of 5,562]`. It is built on pairings, so it is not post-quantum. Other 2026 routes are generic-group constructions `[SNIPPET eprint 2026/2063]` or have ciphertexts of "hundreds of terabytes" `[SNIPPET eprint 2026/175]`. PQ-WOMBAT is post-quantum witness encryption for a narrow statement, an opening of a Module-SIS Merkle tree whose root the encryptor already holds; it is laconic encryption and carries no notion of time `[READ eprint 2026/3366, lines 1–40 of 1,748]`.

Signature-based witness encryption is the practical relative: encrypt to "t of these keys will sign this tag". McFly does it with BLS `[READ eprint 2022/433, lines 8–30 of 2,782]`. A 2025 paper gives a lattice form from GPV preimage sampling, with a Ring-LWE variant for large messages `[READ eprint 2025/443, grep hits of 1,712]`. That is an authority clock (§3.7), with signatures as the release.

### 3.6 Proof of work as a clock

Without witness encryption, a chain's work can still be the lock if the key itself is what the miners break. DecryptChain gives each epoch a public key that "acts as the public puzzle whose solution is the matching trapdoor", a discrete logarithm sized by a difficulty adjustment; "if decryption takes longer than the calibrated target time, the committed ciphertexts simply remain pending" `[READ eprint 2026/1195, lines 1–215 of 1,327]`. An earlier design has miners recover per-block keys `[SNIPPET arXiv 2205.09020]`.

- Post-quantum: no. The puzzle is a discrete logarithm. A post-quantum version would need an encryption key that is breakable by exactly a chosen amount of parallel search; I found none `[INFERRED]`.
- Maker cost: one encryption. This is the only computational lock where the maker pays nothing for the delay.
- Fairness: the worst of all the options. Parallel search is what mining hardware exists for. The Bitcoin network's 10²¹ hashes per second is 2 × 10¹² laptops `[RAN §F]`. Whoever holds the most hardware reads first, and a solver can read and stay silent. The trust statement is "nobody controls more search than the difficulty assumes", a statement about capital.

### 3.7 Authorities on a clock

| Form | Reach into the future | Post-quantum | Setup | Notes |
|---|---|---|---|---|
| drand tlock: threshold BLS as IBE, identity = round | any round | no: "neither BLS nor the IBE scheme … are 'quantum resistant'"; "no quantum resistant scheme that we're aware of" | DKG among about 22 nodes | a threshold "could generate all future random values"; if the League stops, later ciphertexts never open `[SNIPPET drand/tlock README; docs.drand.love]`, `[READ via L16 §19]` |
| Threshold lattice IBE | any identity | yes | trusted dealer; 3 rounds; an agreed active set | 28.5 KB ciphertext; about 41 KB per releaser per slot by L1's own estimate `[READ via L1 report, lines 1–40 of 117]` |
| One lattice IBE per authority (GPV signatures as releases) | any identity | yes | none shared | n ciphertexts per message; signer must be deterministic per tag `[INFERRED from eprint 2025/443 §4.1]` |
| **Construction A: a committed calendar of ML-KEM keys per authority; clock lane** | to the end of the calendar | yes | none shared; authorities "never coordinate" | 1.1 kB per authority in the header; a release is 64 B and is checked with a hash `[READ via T&O §2.2, participant-trust.md §1, integration.md]` |

The clock in construction A is the home chain's height: a clock lane has exactly one outcome, "reached", admitted by `Resolver::tick` when `height >= deadline`, and an operator releases "only after its own local commit of the block that admitted the outcome" `[READ pqtr-sched src/lanes.rs, lines 1–192 of 192]`. So the delay already depends on the chain's clock and on no computation.

**Accountability.** An early read by a quorum that shares one key leaves nothing: a quorum "can sell the adversary a decryption key that reveals nothing about the identity of the traitor parties" `[READ eprint 2023/1724, lines 4–30 of 2,986]`. Repairs: threshold traitor tracing, with an LWE candidate that is "plausibly post-quantum secure" `[READ eprint 2025/2154, lines 6–30 of 3,277]`; self-incriminating proofs of decryption `[READ eprint 2024/794, lines 12–30 of 2,834]`; informer bounties `[SNIPPET eprint 2018/1166]`. With independent keys there is something simpler `[INFERRED]`: an authority's slot seed opens against that authority's own committed calendar, so a seed exhibited before the clock evidence exists convicts exactly one authority. It convicts only if exhibited; a coalition that reads quietly is still invisible. A missed release at the deadline is public and attributable per authority.

**Storage on a chain.** A 2025 design releases a stored value only if it was included and the time has passed, from threshold IBE and batch threshold decryption `[READ eprint 2025/2048, lines 1–30 of 1,077]`. That is the stall-versus-clock distinction of §1.1, with pairings.

**Lattice assumptions.** On 30 November 2026 Anthropic published quasi-polynomial quantum algorithms for some module-lattice problems of polylogarithmic rank, described by the authors as "galactic" and "not practical for the parameter sets of ML-KEM and ML-DSA" `[SNIPPET the paper's abstract; Cloud Security Alliance, 17 December]`. I did not read the paper. It is a reason to keep releases checkable by hashes alone and to keep the hash-only pad in the catalogue: it is the one option here whose secrecy rests on no lattice.

---

## 4. Comparison

A is the latency advantage of the best chip over a laptop core. "Chain clock" asks whether the delay can follow a chain's height instead of a computation.

| Option | Maker pays | Opener: laptop against best chip | Rests on | Post-quantum | Chain clock | State |
|---|---|---|---|---|---|---|
| Chained hashes | 0.70 laptop-s per second of delay (GPU 0.1); 452 B | A = 6.6 assumed, 2.4–18 possible | sequential hashing, and a guess at ℓ* | yes for the ideal puzzle; exact encoding classical | no | code, unreviewed by people |
| Isogeny puzzle | 174 s × √(F·hours); 0.3 MB × the same | F unknown; large for field arithmetic | a 2026 sequentiality conjecture; endomorphism-ring hardness | conjectured | no | SageMath prototype |
| Lattice puzzle, delay encryption | log T to √T in theory | FHE evaluation of the delay function | circular small-secret or decomposed LWE; a sequential function | plausibly | no | theory |
| RSA or class-group puzzle | milliseconds | A = 4–7 (class groups); 19 to 10³ (RSA) | repeated squaring | no | no | deployed |
| Memory-latency chain | unmeasured; perhaps below hashing | A ≈ 2 among bought machines; 10–45 against on-die SRAM | DRAM physics; unreviewed | plausibly | no | one preprint |
| VDF or PoSW | — | — | — | varies | it is a clock | releases nothing |
| Witness encryption to a chain | 7.88 GiB, 2³⁴ multiplications | one proof | pairings, generic group, Module-SIS | no | yes | implemented 2026 |
| Proof-of-work key | one encryption | A is the ratio of capital | discrete logarithm; honest share of search | no | its own | paper |
| Threshold lattice IBE | 28.5 KB | 2.7 MB of releases per slot at t = 67 | Hint-RLWE, NTRU; trusted dealer | yes | yes | paper with parameters |
| **Clock lane, construction A** | n encapsulations; 1.1 kB per authority | one hash and a decapsulation | fewer than a quorum of the chosen authorities release early; ML-KEM | yes | yes | Rust in pqtr |
| Token, satellite, enclave | — | — | a device or a vendor | varies | no | research |

---

## 5. Is anything fair to the little man?

Not among the computational locks. The reasons, in order of weight `[INFERRED]`:

1. **The maker pays for the best chip that could exist.** For hashes this is a theorem about work and a guess about silicon. EF chose 3.7 over a published core and concede 10. Nobody has built the chip, so the guess cannot be checked by buying one.
2. **A wrong guess fails silently and for everyone at once.** It is one global bet. No participant can hedge it by choosing differently, which is the opposite of pqois's premise.
3. **Levelling tricks level the wrong population.** Memory latency and CPU-shaped work make laptops, phones and servers alike. The adversary of a time lock is one party with one custom chip and no need for it to pay for itself.
4. **Sublinear makers come from algebra, and algebra is where chips win most.** 19 times on an FPGA for RSA squaring, measured, against 2 to 8 modelled for SHA-256.
5. **Long delays are out of reach either way.** A day of secrecy is 17 laptop-hours or 2.3 GPU-hours per secret, opens six days late on a laptop core, and cannot be checked.

What is fair is the clock lane: every role runs on a phone, any participant can be an authority (a friend's phone is the first row of `participant-trust.md` §1.2), and the trust is named, chosen and divisible. Its unfairness is social (who gets believed as an authority), and that is the question pqois exists to make a participant's own.

The computational lock has one property nothing else has: it needs nobody. That is worth something only where the delay is short enough to afford, so it belongs to seconds, not days.

---

## 6. Recommendation for the fallback

`[INFERRED]` throughout.

**6.1 Default.** Γ = AllOf(S) OR (t′-of-S AND a(R, D)), where a is `stall` when the secret should open late only if nobody released, and `clock` when it should open at D regardless. R is a participant-chosen standing authority under construction A: for a personal secret, k of m independently keyed authorities the participant names; for a pool, its arbiter. Nothing is computed. It works at any horizon inside R's calendar. This is T&O §2.1 rows 2 and 3 unchanged; this lane found nothing better for them.

**6.2 Skip puzzles as the deadline mechanism.** A pad in place of a(R, D) gives the same structure with worse terms on every axis but one: linear maker work (§3.1 table), a hardware bet nobody can diversify, no conditional form, no check of good form, and an opener lag of A − 1 delays. The axis it wins is "needs nobody".

**6.3 Against R disappearing, widen R; do not add a long pad.** Loss (T&O §2.7) is the failure a pad uniquely prevents. The affordable prevention is a second disjunct naming a different, wider authority with a later deadline: (t′-of-S AND clock(R₂, D₂)), R₂ being the widest quorum the participant accepts. It costs 1.1 kB per authority. A pad for D₂ a week out costs 4.9 laptop-days per secret.

**6.4 Where a pad stays.**
- *Blind simultaneous release*, ω of one or two seconds, per holder per release (T&O §2.3 b, §2.8 item 1). 1.4 s of a laptop CPU or 0.2 s of its GPU for ω = 2 s. Size it for the 1.3 ns chip: 3.8 s of CPU. A pad that is too short here brings back the informed veto and nothing worse, since no share is exposed before the event.
- *An opt-in "no authority" template* for the decaying threshold, AllOf(S) OR (t′-of-S AND pad(W)), W up to about a minute, for participants who will name nobody. The template must say that the threshold falls to t′ after W of the fastest chip's time whatever happens, that a laptop opens it 5.6 W later unless someone faster publishes, and that a malformed pad is found only when opened.
- *Belt and braces for a slot key*: (t′-of-S AND clock(R, D) AND pad(D − t₀)) makes an early release by R useless until the pad could have been solved. Worth it only when D − t₀ is seconds.
- *Not* the timed pad at dealing (T&O §2.3 c, §2.8 item 5): it is a holder-free way in from the first moment.

**6.5 Do not design for ASICs.** No custom hardware for pqois, no "public solver" role, no chip assumption in any default. If a pool wants a pad, the code is leanSeal's format with ℓ* as a visible parameter of the lane's founding record, so that a participant can see which chip it is betting against.

**6.6 Watch list.** (a) A circuit-level estimate of chained SHA-256 latency by hardware designers (leanSeal's own first open question). (b) Memory-latency chains with a shared read-only table. (c) The isogeny puzzle, if its conjecture gets cryptanalysis and a tuned solver. (d) Post-quantum signature-based witness encryption or per-authority lattice IBE, which would give construction A an unbounded reach. (e) Any post-quantum witness encryption for a hash-based quorum certificate, which would remove the authorities' keys altogether.

---

## 7. How each claim could be wrong, and a first test

| Claim | How it fails | First test |
|---|---|---|
| The SHA-256 advantage is 2.4 to 18 | A circuit trick beats the 10–17 FO4 round model (speculative carries, asynchronous logic), or the model is pessimistic and A is under 2 | Ask two hardware designers for a critical-path estimate of an unrolled, retimed round at 3 nm; compare with leanSeal's Appendix C |
| The maker's cost is 0.70 laptop-s per second | It rests on one paper's benchmark of one machine | Run leanSeal's Rust benchmark on the build host and on a phone; the phone is unmeasured even by the authors |
| A proof of good form costs 1,200 times the build | Flock's figure is for batches, and a chain may batch better; a spot-check of chains might suffice | Read Flock's hash-chain mode; try to break a spot-checked puzzle (a maker who corrupts one step in one chain) |
| Memory-latency chains are no fairer against custom silicon | A table too large for on-die memory (64 GiB) might hold A near 2 | Measure concurrent random-read throughput and single-walk latency on a laptop and a server at 1, 16 and 64 GiB; price 64 GiB of SRAM |
| A memory-latency maker is cheaper than a hashing one | Memory-level parallelism is lower than ten per core in practice | The same measurement gives P·ℓ* directly |
| The isogeny puzzle's F is large | A tuned C solver might be within 10 of an ASIC | Port the solver's inner loop to C on one core; that bounds the software part of F |
| No post-quantum witness encryption is practical | A 2026 paper I did not find | Search again after the mirror updates; read Hair–Sahai and eprint 2026/2063 for the post-quantum status of their templates |
| An early seed convicts one authority | The seed might be derivable from public data, or the calendar commitment might not bind the slot | Read `pqtr-sched/src/schedule.rs` and write the evidence check |
| Clock and stall atoms suffice for every deadline use | A use where no standing authority is acceptable and the horizon is long | Ask ember for one such use; I could not construct one that a wider R₂ does not cover |

---

## 8. What I read and what I did not

**Search.** 47 Kagi queries, saved with results in the scratch directory below. The semantic-scholar connector failed to connect in this session.

**Read in this lane** (lines of extracted text).
- Design: `thresholds-and-overlap.md` lines 21–45, 127–272, 505–530 of 530; `pqtr-sched/src/lanes.rs` 192 of 192; the L1 report lines 1–40 of 117; grep hits in the L16 report and in the other design files.
- leanSeal (Buterin, Dao, Drake, October 2026): lines 1–350, 652–802, 1238–1330, 1632–1735 of 1,849, about 700 lines. Not read: the proofs (Appendices A, B), the bond and auction (§6.3–6.4, Appendix D), the comparison section 7.
- Bounds: MMV11, 40 of 556; eprint 2023/932, 140 of 2,007; 2026/2387, 40 of 1,332; 2024/766, 42 of 1,603; 2025/1773, 42 of 1,566; 2026/2569, 42 of 1,009; 2024/1529, 45 of 529.
- Puzzles: eprint 2026/2306, lines 96–175 and 1660–1790 of 3,139; 2025/047, abstract and about 50 grep hits of 1,493; 2026/2094, lines 1–60 and grep hits of 1,851; 2024/1786, 30 of 1,703; 2026/057, 45 and grep hits of 2,033.
- Delay functions: eprint 2025/879, lines 1–25 and 137–138 of 1,710; 2024/873, abstract and three line ranges of 2,136; 2025/637, lines 1227–1231 only.
- Hardware: Abadi et al., lines 100–118 and 1095–1182 of 1,309; PoSME (arXiv 2604.15751), abstract and about 80 grep hits of 666; eprint 2026/1329 (Flock), lines 1168–1170 and about ten grep hits of 2,292.
- Clocks without puzzles: eprint 2015/482, about 30 lines of 2,324; 2026/2971 (Praxis), lines 1–24 and grep hits of 5,562; 2026/3366, 40 of 1,748; 2026/1195 (DecryptChain), lines 1–215 of 1,327; 2022/433, 2025/2048, 2023/405, 2023/1724, 2024/794, 2025/2154: abstracts; 2025/443: about 30 grep hits of 1,712.

**Snippets only.** Everything tagged `[SNIPPET]`: the Chia documentation and blog, Rivest's LCS35 slides, the Supranational and VDF Alliance pages, Solana's posts, the Ethereum Foundation statement on MinRoot, the RandomX audits, the PoSME IETF draft, the drand documentation, the Anthropic lattice paper, arXiv 2607.17328, 2205.09020, 2604.04744, and eprint 2019/166, 2020/638, 2021/1289, 2023/1197, 2018/1166, 2020/1305, 2026/175, 2026/2063.

**Not read.** Any proof. The lattice puzzle's construction sections. Bitansky–Garg. Lai–Malavolta 2024/540 and SALSAA 2025/2124 beyond titles. Dwork–Goldberg–Naor. The Hair–Sahai witness encryption paper. Gordias (eprint 2026/3346, past the mirror; in `WANTED.md`). "Separating Verifiable Delay Functions and Time-Lock Puzzles" (EUROCRYPT 2026; title seen). Naraghi's paper and timed secret sharing, which I used only through T&O. `pqtr-sched/src/schedule.rs`.

**Not done.** No measurement of my own: every hardware figure is someone else's, and the leanSeal figures are from one unreviewed paper whose code was written and audited by AI models. No cryptanalysis. The isogeny scaling in §3.2 and every statement about memory-walk makers are arithmetic on assumptions, not results. Nothing here is a protocol specification.

## Files

- This file: `~/dev/pqois/docs/design/timed-release.md`
- Arithmetic: `~/dev/pqois/docs/design/scripts/timed/timed_costs.py` and `timed_costs.out`
- Scratch (clearable): `<scratch>` (`kagi/q01–q47.txt`, `txt/` extractions, `dl/` downloads)
- Added to `~/paperbin/`, each with a `.txt`: leanSeal (2026, from its repository); MMV11; PoSME 2604.15751; Physical Time-Lock Puzzles 2607.17328; Abadi–Burrows–Manasse–Wobber 2005; and from the ePrint mirror 2023/932, 2025/047, 2024/766, 2025/1773, 2026/1195, 2015/482, 2026/057, 2025/879, 2024/873, 2024/1529, 2024/1786, 2026/2094, 2026/2569, 2026/1329.
- `WANTED.md`: one optional line, eprint 2026/3346.
