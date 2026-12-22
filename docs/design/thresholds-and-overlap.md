# pqois: thresholds near n, seats in several committees, and folding in what arrived

> **Partly retired (2026-12-21).** The sampled holder bodies, gears, k-seat overlap and folding into sampled signers are withdrawn; the p + s = n − 1 law, the conditioned fallback and most of the liveness ledger are kept. Details: `retired-sampling.md`.

2026-12-21. Research lane. Nothing here is built or proved. Companion files in this directory: `committees.md` (a bare "C §n" refers to it), `limits.md`, `participant-trust.md` (PT), `architectures.md`. NR is the negatives-revisited report, L12 and L13 are consensus-release lane reports. Scripts and their outputs are in `scripts/overlap/` (run with `python3 -I`).

ember's questions (2026-12-21):

> "I do wonder about secrecy at n-1, or even n-of-n. ... i was also wondering about constructions where maybe you're put into multiple committees? i'm also curious about whether certain committees including optimistic/overlap information from other committees 'that arrived while we were still working' (rather than forcing more rounds or waiting), could do for security..."

and, added while the lane ran:

> "liveness is an important property and we should explore how to restore t and anything we're missing that might help from ~/swarm/research.py"

Standing context: foundational research; trust chosen by the participant, from a web of trust to a quorum; no $DREGG staking; an early negative tests a crude version.

**Tags.** `[RAN x §y]` is output of `scripts/overlap/x`, section y (q1, q2, q3 abbreviate `q1_secrecy_liveness`, `q2_overlap`, `q3_fold`); a model, not a measurement. `[READ src, lines a–b of N]` means I read those lines of the extracted text in this lane. `[READ via X]` means a lane file I read says so. `[WEB]` is a page fetched in this lane into scratch, read in full unless an extent is given, and not peer reviewed. `[SNIPPET]` is a search excerpt only. `[RECALLED]` is memory. `[INFERRED]` is my reasoning, checked by nobody.

**Symbols.** A body has n holders (or c seats). r is the number of shares that reconstruct; p the largest coalition that learns nothing; s the number of holders that may be silent. φ is the share of a pool that colludes, a the share that is silent for any reason. ρ = r/c. "lg" is log₂ of a probability. "Dead" means a secret does not open; "broken" means it can be read before its event.

---

## 0. Answers in brief

**Question 1, secrecy against n−1.**
1. The trade is one equation and it has no exception inside one body: **p + s = n − 1** for a perfect sharing (p + s + g = n − 1 with a ramp gap g, and 2e more for every uncorrected wrong share). Secrecy against n−1 means r = n and s = 0. The same law holds for computation: a protocol that guarantees output against t corruptions cannot keep privacy against n − t `[READ Katz 2006/455, lines 85–95 of 1,100]`. Every point on the dial hands some coalition of size min(r, n−r+1) ≤ ⌈n/2⌉ either an early read or a veto `[WEB Naraghi 2026, Thm 4(c)]`.
2. Every escape adds a second resource: a second body, time, money, or the freedom to retry. The one that costs least secrecy is a **conditioned fallback**: open with all n, OR with t′ of the same n together with a "this stalled" key from a standing arbiter. Against any coalition that lacks the arbiter's quorum the secret is still n-of-n. For 26 any-trust seats with a 20-of-26 fallback behind a 171-seat arbiter: lg broken −41.2 (unchanged; the fallback branch alone is −134.7), lg dead −12.1 at 5% silent against −0.4 bare `[RAN q1 §E]`.
3. Near n−1 is cheap when silence is rare. A sampled holder body of 63 seats opening at 49 is 2⁻⁴⁰ against a third of the pool and dead with probability 2⁻²¹ at 5% silent; 111 at 92 is 2⁻⁴⁰ against **half** the pool `[RAN q1 §B, §I]`. C's design D3 holds seeds in a body of 800 at 363, which is 2⁻¹⁰ at φ = 0.4. A dialled body of 171 at 137 is 2⁻⁸⁷ there, with a fifth of the share traffic (§1.3).
4. n-of-n means two different things. Among **principals** it is unanimous consent and the veto is the point. Among **custodians** the veto is a defect. They want different repairs (§1.2).

**Liveness restoration** (§2, the ledger). Fifteen mechanisms, each with what it restores, what it assumes and what it costs. Short form: retry in place for anything with no private input; a conditioned fallback or a sender-named fallback authority for held secrets; hash-chain timed escrow for the last-mover veto and for short-lived slot keys (4–13 core-seconds per maker for a 2 s window, 24–79 for 12 s `[RAN q1 §D]`); gears under a standing arbiter for attestation (mean 58–136 seats per slot at 3–10% silent, and still live at 25%, where a fixed 171 at 137 stalls 93% of the time `[RAN q1 §G]`); pruning by audit; never a redraw of the sample. A stall is visible, attributable after the fact and reversible; a leak is none of those. So margin belongs on secrecy and safety, and liveness is bought back with mechanisms that fail in public.

**Question 2, several committees.**
5. Overlap is a sampler. If every member holds k seats under random seating, an adversary who sees the whole seating before choosing a third of the members can capture at most about 4.2/k of the 171-seat, quorum-0.8 committees: 55% at k = 1 (disjoint seating), 26% at k = 16, 10% at k = 43, 3.6% at k = 128, at any n `[RAN q2 §C]`. A greedy attacker in simulation gets 55% → 14% as k goes 1 → 16, and 6% on a projective-plane seating `[RAN q2 §D]`. This repairs C §2.3's worst case (two layers hold only while φ < τ₁·τ₂) for any rule that counts committees.
6. It never protects a named committee, it multiplies a corrupt member's reach by k, and it breaks the independence that depth and bribery cuts rely on. In a pool of 1,000, eight consecutive assemblies have 745 distinct members, and the depth-8 cut falls from 824 seats to about 449 people. Seats that fail together are worse still: 171 seats in failure domains of two fall from 2⁻⁴¹ to 2⁻²³ `[RAN q2 §B, §E]`. So signer seats stay disjoint, once per epoch, as C has them, and k-fold seating is for jobs where one honest seat suffices (watching, linking, a newcomer's first duties).
7. Intersection is the wrong tool at scale. For two sampled bodies to share an honest member except with probability 2⁻⁴⁰ they need 204 seats at n = 10³ and 6,449 at n = 10⁶ `[RAN q2 §A]`; strict Byzantine quorum systems need quorums of at least √((2b+1)n) `[READ Malkhi–Reiter–Wool, Thm 4.1 and Cor. 4.2]`. A sampled assembly is safe because it is individually good, not because it meets another.

**Question 3, folding in what arrived.**
8. Yes, and the gain is large because of one asymmetry: **attesting that a digest is the unique one for its tag costs 32 bytes to share; checking the digest's content does not share.** In C's design D1 the 171 signer seats of a shard do not check content (watchers do). So a signer's one vote can name the digests of all J shards that reached it. Then either one body of 171 signers serves every shard (J times fewer votes at the same per-tag security), or the same J×171 votes give every tag the union: at J = 10 the conflict cut rises from 103 seats to 711 and the tolerated silent share from 19.9% to 29.2%, in the same slot, with no added round `[RAN q3 §H]`.
9. What cannot be done by counting: let a larger, later window finish what a smaller one stalled on, while the smaller one keeps its own finality rule. Two rules for one tag are mutually safe only if the later one demands a quota of the earlier one's seats (§4.4). This is C §2.5 in general form.
10. Dangers: a folded vote attests uniqueness and nothing about validity; an equivocating batcher with network control can wedge its own tag (never others, with per-position certificates); pipelining on unfinished predecessors must be bounded.

**Two findings that change `committees.md`** (§5).
- With a private lottery the number of seats in an assembly is random. For an expected 171 seats and an absolute quorum of 137, lg P[two conflicting certificates] is **−6.9, not −40.7** `[RAN q3 §G]`. The 171-seat figure needs an assembly of exactly 171 seats. Fixes: public balanced sortition; a two-stage constant-size lottery `[READ eprint 2026/919, lines 125–136 of 2,222]`; a roster certified one step ahead (§2.5); or the fold, which reaches 2⁻⁴⁰ with random counts at an expected 1,710 seats.
- D1's signers are per shard and need not be.

---

## 1. Secrecy against n−1, and opening only when all n agree

### 1.1 The trade

One body, n holders, a sharing with privacy p and reconstruction r > p. Release must succeed with s holders silent, so r ≤ n − s.

| Sharing | Budget | Source |
|---|---|---|
| perfect (r = p + 1), shares individually checkable | p + s = n − 1 | L12 §0: "if release must succeed with f parties silent, secrecy can hold against at most n − f − 1" `[READ L12, 391 of 391]` |
| ramp or packed, gap g = r − p − 1 used to pack g + 1 values | p + s + g = n − 1 | L12 §6 `[READ]` |
| wrong shares corrected by decoding, e of them | p + s + g + 2e = n − 1 | NR §9: every n/3 and n/4 cap "is the price of correcting errors or of multiplying shares. None is a privacy limit" `[READ NR, 406 of 406]` |

| n | r | secrecy against p | survives s silent | smallest coalition that can read early or block |
|---|---|---|---|---|
| 4 | 3 | 2 | 1 | 2 |
| 7 | 5 | 4 | 2 | 3 |
| 26 | 26 | 25 | 0 | 1 |
| 100 | 67 | 66 | 33 | 34 |
| 100 | 90 | 89 | 10 | 11 |
| 100 | 100 | 99 | 0 | 1 |

`[RAN q1 §A]`

The same law binds computation. Katz: "any protocol with full security when t parties (out of a total of n parties) are corrupted will not guarantee privacy when n − t parties are corrupted; 'corrupted' can be taken to mean 'fail-stop'"; and the positive side, from Ishai et al., is full security for t and security with abort for s whenever t + s < n and t < n/2 `[READ 2006/455, lines 85–110]`. A 2024 protocol that runs almost everything in dishonest-majority committees still needs one honest-majority committee at the end, for the reason in the table: "we need decryption to work even if t key-holders don't participate, and if t > n/2, then the remaining n − t < n/2 < t key-holders are able to decrypt, which contradicts privacy" `[READ eprint 2024/2059, lines 158–165 of 1,636]`.

Two readings `[INFERRED]`:
- **The dial does not remove the option; it moves it.** With reconstruction r, a coalition of r reads early and a coalition of n − r + 1 blocks. Under the two assumptions that hold for every release scheme here (shares reconstruct in public; a coalition may wait until the others have published), a blocking coalition has by then seen the plaintext, so its veto is informed `[WEB Naraghi, Thm 4(b), lines 500–545 of 1,227]`. At r = n one holder has that position. This is the dark-market thread's "who learns first" (Cleve), restated for release.
- **Secrecy at n−1 is honest only as a statement about one body.** The escapes below all add a second way in or a second way to wait. The useful question is which coalition the second way is exposed to.

### 1.2 Two kinds of n-of-n

`[INFERRED]`

- **Holders are principals.** Four partners seal something that should open only if all four agree. Each veto is intended; this is PT §6.1's guard, a required atom per person. The failure to repair is a crash, not a refusal. The repair that keeps the veto where it belongs is that **each principal backs up its own share under its own policy** (its guardians, its second device). Opening needs, for every i, holder i or i's own backup quorum. With 26 principals each backed by 3 of 5 guardians (10% collusion, 5% silent each): lg broken −40.6 against −41.2 bare, lg dead −9.4 against −0.4, for 130 extra shares `[RAN q1 §J]`. Nobody's exposure was chosen by anyone else.
- **Holders are custodians.** A sampled any-trust body holds a slot key. Nobody wanted these 26 seats to have a veto. Here the dial, the fallback and time all apply, and the choice among them is §2.

A sender who "wants n-of-n among their chosen friends" should be asked which of the two they mean. The policy language can say either: `AllOf(friends)` is the first; `AllOf(friends) OR (3 of friends AND stall@R)` is the second.

### 1.3 The dial for a sampled holder body

Fewest seats c, and opening threshold r, such that P[r seats collude] ≤ 2⁻⁴⁰ and P[fewer than r answer] ≤ 2⁻ᴸ `[RAN q1 §B]`:

| φ | a | any-trust: c, P[all answer] | L = 10: c at r | L = 20: c at r |
|---|---|---|---|---|
| 1/3 | 1% | 26, 0.77 | 36 at 33 | 44 at 38 |
| 1/3 | 5% | 26, 0.26 | 49 at 41 | 63 at 49 |
| 1/3 | 10% | 26, 0.07 | 65 at 50 | 85 at 61 |
| 1/2 | 5% | 40, 0.13 | 88 at 76 | 111 at 92 |
| 1/2 | 10% | 40, 0.02 | 126 at 102 | 163 at 126 |
| 2/3 | 5% | 69, 0.03 | 181 at 162 | 232 at 202 |
| 0.8 | 5% | 125, 0.002 | 485 at 445 | 628 at 568 |
| 0.9 | 5% | 264, 0.000 | 2,894 at 2,712 | 3,837 at 3,578 |

This is C §2.1's quorum dial applied to a held secret, where the cut is r itself and not 2r − c. A bare any-trust body is unusable above 1% silent; a body two to three times larger keeps the same 2⁻⁴⁰ and opens reliably.

How such bodies bend when the pool is worse than assumed `[RAN q1 §I]`:

| Body | lg broken at φ = 1/3 | 0.40 | 0.50 | 0.60 | lg dead at a = 5% | 10% | 15% |
|---|---|---|---|---|---|---|---|
| 26 at 26 | −41.2 | −34.4 | −26.0 | −19.2 | −0.4 | −0.1 | 0.0 |
| 63 at 49 | −40.6 | −29.7 | −17.5 | −8.8 | −21.3 | −9.8 | −4.5 |
| 111 at 92 | −86.8 | −65.4 | −40.7 | −22.4 | −20.6 | −7.2 | −2.2 |
| 171 at 137 | −117.5 | −86.6 | −51.3 | −25.9 | −39.7 | −14.9 | −4.9 |
| 800 at 363 (C's D3) | −39.7 | −9.8 | 0.0 | 0.0 | below −1000 | −720 | −494 |

**Proposal for D3** `[INFERRED]`: hold each maker's seed in a dialled body (171 at 137, or 111 at 92) and not in 800 at 363. Secrecy stops sitting on a cliff, share deliveries per key fall from 800 to 111–171, and the liveness that is given up is bought back by §2's ladder. Each share needs to be checkable alone so that a wrong share is an erasure and names its sender: the maker posts a Merkle root over the hashes of the shares it dealt, 32 B per key plus a path per share at release. A maker whose shares do not rebuild its key is still caught only at release (NR §8.3's open point; unchanged).

### 1.4 What each primitive can offer

| Primitive | n−1 or n-of-n option | Liveness price | What restores it | Status |
|---|---|---|---|---|
| **Construction A** (per-authority keys, the sender shares the payload key) | any access structure today, n-of-n included; keys are generated locally, so there is no generation step to collude in `[READ L12 §7]` | every named authority must release; an operator that loses its master loses its atom | the sender writes the fallback into the policy (§2.2); 1,136 B per extra atom | built; the timing rule (release after local decision, L12 §1.3) applies |
| **Dealer-sampled slot keys** (NR §8.3, C's D3) | any-trust over the sender's k sampled makers (26 of 28), but the holder body is a second way in: secrecy is the weaker of the two | none from the makers; the holders' threshold | a dialled holder body (§1.3); or no holders and a timed pad (§2.3 c) | design; verifiable dealing open |
| **TSKE** (linear dealing) | the degree is a free parameter: "a linear generation has no multiplication of secrets, so the privacy of generation is the privacy of the sharing"; built at 2f `[READ pqtr-tske.md, lines 14–18, 50–57 of 250]` | at degree n−1 every validator's share is needed, and every dealer's contribution must be included | retry in place for dealing (no private inputs; bias at most one bit per corrupt dealer `[READ via limits.md §11]`); fallback for release | built at 2f; n−1 not tried |
| **Threshold ML-KEM** (jointly held FIPS 203 key) | generation needs a multiplication: f with guaranteed output, below n/2 with abort, 2f with OT (sketch), n−1 only by an additive protocol in a small any-trust set with silent OLE, about 41 kB per member per key `[READ NR §5, §9; L12 §4]` | generation aborts on one silent party; release is whatever the storage degree gives | retry in place for generation (an abort after the public key is visible biases the key and does not leak it); then reshare wide | research; blocked on dealer-free seed generation over F₃₃₂₉ |
| **C1** (release for an identity) | nothing in privacy stops t = n; v1 ran at 2f+1 `[READ NR §9]` | at zero redundancy a wrong share can be neither located nor attributed, and L12's fingerprints do not carry to C1 `[READ L12 §7]` | none cheap; a lattice proof per share | I would not offer it |
| **Anonymity shuffle** | an any-trust chain is n−1 by construction: 26 hops at φ = 1/3, 69 at 2/3 `[READ NR §1, §8.4]` | one stalled hop stops a pass | retry in place: sound for sealed cells (§2.4); about 10 passes expected and 27 at 2⁻⁴⁰ if every faulty hop aborts once `[RAN q1 §C]` | design; per-hop accountability unread |

---

## 2. Restoring liveness without giving back secrecy or safety

### 2.1 The ledger

"Restores" is what comes back. "Leaves exposed" is the coalition or event that the mechanism newly trusts.

| # | Mechanism | Restores | Assumes | Cost | Leaves exposed / fails when |
|---|---|---|---|---|---|
| 1 | **Dial** r below n (§1.3) | release with n − r silent | nothing | secrecy one for one; 2–3× the seats to keep 2⁻⁴⁰ | — |
| 2 | **Conditioned fallback**: all n, OR t′ of the same n AND a stall key from a standing arbiter R (§2.2) | release with n − t′ silent, late | R is live and keeps a clock (an absence decision) | one more atom (1.1 kB) and n wrapped shares; a deadline's delay on the slow path | t′ of the holders together with R's quorum |
| 3 | **Sender-named fallback authority** after a deadline (PT §4.8) | the same, with R chosen by the sender | the named authority | as 2 | whoever the sender named; nobody else's choice |
| 4 | **Holder-chosen backup** of each share (§1.2) | crashes of principals | each holder's own guardians | m extra shares per holder | per holder, its own guardians' quorum |
| 5 | **Decoupling**: privacy from a sample, liveness from a wide body (NR §8.3) | release without the sample | the wide body's threshold | one sharing per key to the wide body | the wide body is a second way in |
| 6 | **Timed escrow at release** (blind simultaneous release, §2.3 b) | removes the informed veto; survives a crash after escrow | honest solvers within a factor γ of the fastest sequential hasher; a body that fixes which escrows were on time | γ·ω core-seconds per holder per release (4–13 at ω = 2 s) | does nothing for a holder that never escrows |
| 7 | **Timed pad at dealing** (§2.3 c) | release by the clock with no holder body | γ as above; the key's useful life is at most W | γ·W core-seconds per maker per key; 452 B | opens at the deadline whatever happened: an ordering stall longer than W leaks; malformed pads are found only when opened |
| 8 | **Decaying threshold** (timed extra shares, §2.3 d) | r falls by one per period | γ | one puzzle per step, built by the sender | secrecy decays on the same schedule |
| 9 | **Retry in place** (§2.4) | output of generation or shuffling under a dishonest majority | no private inputs; synchrony to see who stopped; attributable messages | up to 1 + (faulty seats) attempts | the adversary picks among at most 1 + (corrupt seats) candidate outputs |
| 10 | **Gears** under a standing arbiter (GearBox; §2.5) | attestation liveness up to 25% silent and beyond | the arbiter | 58–136 seats per slot on average at 3–10% silent; about 4% of slots restart | an absence decision per restart |
| 11 | **Replacement tranches** (ELVES) | any-trust checking when checkers do not show | adding checkers cannot hurt | a tranche per no-show | not for held secrets (a share cannot be re-dealt without its holders) |
| 12 | **Pruning by audit**, and **a roster fixed one step ahead** (§2.5) | the margin eaten by members who left | tickets opened at epoch end; or synchrony for announcements | a heartbeat per member per epoch | safety margin slides with the true offline share |
| 13 | **Refresh and resharing** | margin of a long-lived secret as holders change | r current holders alive at each refresh | about a key generation per key per change `[READ via limits.md §3]`; asynchronous dynamic-committee schemes are O(n²) to O(n³) messages `[READ eprint 2025/880, abstract]` | nothing at r = n; restores margin, never a lost quorum |
| 14 | **Deposits and penalties** (§2.6) | nothing; prices the option | money on a ledger all parties accept; a deadline; a value cap | a bond at least as large as the largest single gain | open-ended secrets; anything $DREGG-staked is out |
| 15 | **Sender opens it** (commit–reveal) | release when the committee does not | the sender is online and willing | none | the sender holds the option to abort |

Skip votes with their own tickets (C §3.2's bit-specific eligibility) are sometimes listed here. They turn "the proposer failed" into a presence that a quorum can certify. They do nothing when the cause of the stall is too many silent seats, since the skip quorum fails for the same reason `[INFERRED]`.

### 2.2 The conditioned fallback

Policy, in L13's language: Γ = AllOf(S) OR ( t′-of-S AND stall(R, lane, deadline) ). R is any standing authority (C §2.5: a sampled assembly cannot certify an absence). R admits the stall outcome only if no release by S is on record at the deadline, and then releases a calendar key that unwraps a second, t′-of-n sharing held by the same holders.

| Policy (seats from a pool with φ = 1/3) | lg broken | lg dead, a = 5% | a = 15% |
|---|---|---|---|
| 26 of 26, bare | −41.2 | −0.4 | 0.0 |
| 26 of 26 OR [20 of 26 AND stall from an arbiter of 171 at 137] | −41.2 | −12.1 | −3.1 |
| the fallback branch alone | −134.7 | | |
| 26 of 26 OR the sender opens it (sender offline 20%) | −41.2 | −2.8 | −2.3 |
| holders 56 at 51 | −61.8 | −4.1 | −0.2 |
| holders 171 at 137 | −117.5 | −39.7 | −4.9 |
| D3: 26 of 28 makers, seeds held 800 at 363 | −33.7 | below −1000 | −494 |
| the same at φ = 0.40 | −9.8 | | |

`[RAN q1 §E]`

- Against every coalition that does not include R's quorum the secret is n-of-n. R alone holds no share.
- A corrupt holder can force the slow path. That costs everyone the deadline's delay and gains the holder nothing it did not have.
- With construction A the header is 26 encapsulations (29.5 kB), one atom for R (1.1 kB) and 26 wrapped 32-byte shares.
- The ladder generalises: gear g+1's shares are wrapped under R's "gear g stalled" key. That is GearBox for secrets, and the residual trust at every rung is "that rung's threshold together with R".
- If no standing body is acceptable, R can be replaced by time for short horizons (§2.3 d) or by the sender's own named authority (row 3).

### 2.3 Time

Hash-only time locks are the post-quantum option that exists. Their generator's work is linear in the delay; that is a theorem for random-oracle puzzles, and it survives quantum access `[READ eprint 2023/932, abstract]`. Lattice puzzles with log T or √T encryption assume circular small-secret LWE and a sequential function `[READ eprint 2025/047, abstract]`; an isogeny puzzle reports 2.9 minutes of generation for a one-hour delay under a new sequentiality conjecture `[READ eprint 2026/2306, abstract]`. I would build on hashes and treat the others as watch items.

The measured anchor is leanSeal `[WEB leanethereum.github.io/leanSeal, 64 lines]`: n chains of m SHA-256 steps built in parallel by the sender, each chain's start hidden under the previous chain's end, so that "The sender's parallel width becomes everyone else's delay". For a 30 s lock against an attacker at 3.5 ns per chained hash: a 452 B puzzle, 512 B added per sealed item, "21 s to build the puzzle on all cores of a MacBook Air (Apple M4)", 12 ms to open with the key; one M4 core needs 3 min 21 s to force it. Its stated limits are the ones that matter here: "No efficient check of puzzles is known"; "Excluded transactions become readable too"; and delay encryption (one computation opening everything sent to a slot) "is impossible from hashes alone when the setup is cheap".

Let γ be the adversary's sequential speed over the honest solver's. A lock that must stay closed for W seconds costs its builder γ·W core-seconds and is forced open γ·W seconds after a solver starts. It can be both private until t₁ and open by t₂ iff γ ≤ (t₂ − t_start)/(t₁ − t_public) `[WEB Naraghi, Thm 2, lines 305–345]`.

| W | builder core-seconds at γ = 2 | 3 | 6.6 |
|---|---|---|---|
| 2 s | 4 | 6 | 13 |
| 12 s | 24 | 36 | 79 |
| 30 s | 60 | 90 | 198 |
| 60 s | 120 | 180 | 396 |
| 10 min | 1,200 | 1,800 | 3,960 |
| 1 h | 7,200 | 10,800 | 23,760 |

`[RAN q1 §D]`

Four different uses, which should not be confused `[INFERRED]`:

- **(a) Sender-side, per ciphertext** (leanSeal as published). Fits a sender with no committee at all. Secrecy is temporary by construction, and the cost is per item.
- **(b) Holder-side, at release** (Naraghi's blind simultaneous release, `[WEB lines 600–700]`). After the event, each holder posts a commitment to its share with the share locked under a pad of a second or two, then reveals. A holder decides whether to release before any share is visible, and a holder that crashes after posting is opened by anyone. This removes the informed veto and gives all-or-nothing release: either every escrow is in and the secret opens, or nobody learned anything. It touches nothing before the event, so secrecy against n−1 is intact. It needs a body to fix which escrows were on time (an absence again), and it does nothing for a holder that never posts. It pairs with §2.2: the escrow makes n-of-n fair, the fallback makes it live.
- **(c) Maker-side, at dealing.** Each maker of a slot key posts, with the key, its seed locked under a pad of length W. No holder body exists: secrecy is "26 of the sender's 28 makers erased, and nobody hashes faster than assumed", and release is by sequential work. lg broken −33.8, the same as D3's maker side, with no 363-seat cut to bribe; lg dead −8.5 if 1% of makers post malformed pads and −2.6 at 5% `[RAN q1 §E]`. One key serves every sender in the slot, so the linear work is paid by 64 makers and not per ciphertext; at n = 10⁵ and W = 12 s that is 5% of one core per member. The price is that the key opens at the deadline whatever happened. A stall of ordering longer than W exposes sealed items that are not yet ordered. So (c) suits slot keys whose items are useless a few seconds later, and it couples secrecy to the chain's liveness.
- **(d) Decaying threshold.** The dealer adds time-locked extra shares that open one per period, so that "as time goes by and the reconstruction is not initiated" the threshold falls `[READ eprint 2023/1024, lines 150–166, 1140–1150 of 2,168]`. For 26 seats at 5% silent: P[open] 0.26, 0.62, 0.86, 0.96 after 0, 1, 2, 3 extra shares, with lg broken −41, −36, −31, −27 `[RAN q1 §F]`. It is n-of-n for as long as that matters and something weaker afterwards, with no arbiter.

Time cannot do conditional release. A key for (lane, commit) must never open if the lane fails; only an authority can decide that.

### 2.4 Retry in place

For a computation with no private inputs, an abort can be answered by removing whoever stopped and running again. Three rules `[INFERRED]`:

1. **Keep the sample; remove the faulty seat.** Honest seats never leave, so the one honest seat that secrecy needs is still there after any number of attempts. Attempts are at most 1 + (corrupt or crashed seats): for 26 seats at φ = 1/3, a = 3%, 10.2 expected and 27 at 2⁻⁴⁰ `[RAN q1 §C]`.
2. **Never redraw.** A fresh sample completes with probability 2⁻¹⁶ per attempt if the corrupt always abort, and every redraw is another chance at an all-corrupt sample.
3. **Retry only where a failed run showed nothing chosen by a user.** Key generation and shuffles of sealed cells qualify (NR §8.4, §9). The adversary sees up to 1 + (corrupt seats) candidate outputs and chooses among them, which matters for a beacon and not for an encryption key.

Published confirmation that this class escapes Cleve at the price of bias: round-robin sampling protocols compiled to O(√n) broadcast rounds "guarantee output delivery against any dishonest majority" and "permit a certain amount of adversarial bias in the output, as all sampling protocols with guaranteed output must" `[READ eprint 2022/257, abstract; the body, which covers verifiable mixnets, is unread and is the next read for the shuffle]`.

### 2.5 Standing-body mechanisms for attestation

**Gears.** GearBox's control chain "can 'take down' a deadlocked shard and spin up a new shard with a new random committee and a higher liveness threshold (and a lower safety threshold) ... Crucially, at no point safety is compromised" `[READ eprint 2021/211, lines 146–171 of 2,408]`. Reticulum is the two-gear case with unanimity at the bottom: process shards "expected to contain at least one honest node" vote unanimously inside control shards that hold an honest majority and act "as a lifeline to resolve disputes" `[READ arXiv 2310.11373, abstract]`. Six gears, each 2⁻⁴⁰ against a third of the pool, with the probability that a slot stalls `[RAN q1 §G]`:

| Gear | a = 3% | 5% | 10% | 15% | 20% | 25% |
|---|---|---|---|---|---|---|
| 26 at 26 | 0.547 | 0.736 | 0.935 | 0.985 | 0.997 | 0.999 |
| 56 at 51 | 0.007 | 0.060 | 0.493 | 0.864 | 0.979 | 0.998 |
| 91 at 78 | 0.000 | 0.000 | 0.068 | 0.504 | 0.894 | 0.990 |
| 171 at 137 | 0.000 | 0.000 | 0.000 | 0.033 | 0.470 | 0.930 |
| 427 at 321 | 0.000 | 0.000 | 0.000 | 0.000 | 0.006 | 0.507 |
| 2,566 at 1,797 | 0.000 | 0.000 | 0.000 | 0.000 | 0.000 | 0.000 |

A policy that shifts up after a stall and down after 20 clean slots settles at:

| a | mean seats per slot | slots that stall | fixed 171 at 137 stalls |
|---|---|---|---|
| 3% | 58 | 4.4% | 0.0% |
| 5% | 75 | 3.8% | 0.0% |
| 10% | 136 | 3.7% | 0.0% |
| 15% | 265 | 3.9% | 3.3% |
| 20% | 627 | 4.3% | 47% |
| 25% | 2,374 | 4.6% | 93% |

So a third of the seats in calm weather, and liveness where the fixed assembly has none. The 4% is the price of probing downward and can be traded against the hysteresis. Every restart is an absence decision by the arbiter. The unanimity gear is worth having only below 1% silent.

**Pruning.** With C §3.2's audit (a member opens an epoch's tickets at its end), "seated and silent" becomes a public fact. A member that misses three duties is found after 18 slots at n = 10³ and 17,544 at n = 10⁶; a heartbeat of one ticket opening per member per epoch costs 0.12 to 121 B per member per slot `[RAN q1 §H]`. Liveness faults can be proved against a node only with some synchrony: accountable liveness is achievable "if and only if x < 1/2 and f < n/2", x being the fraction of asynchronous time `[READ eprint 2025/693, abstract]`, and silence aimed at some recipients only is reported as unresolved `[SNIPPET arXiv 2609.18778]`.

**A roster fixed one step ahead.** Seats announce themselves one step before they vote, the previous body certifies the roster, and the quorum is a fraction of the roster. Members who are simply gone never enter the denominator, so long-term absence costs no liveness. The price is the sleepy-model one: the corrupt share of the roster rises as honest members sleep. For an expected 171 seats at quorum 0.8, lg unsafe is −37.9 with nobody offline, −22.8 with 20% of honest members offline, −10.5 with 40%; an expected 342 seats give −72, −43, −19 `[RAN q3 §J]`. Two cautions `[INFERRED]`: a roster's certifier can omit honest announcements, so signers must refuse a roster that lacks announcements they saw (an inclusion rule that needs synchrony); and a minimum roster size is needed so that asynchrony cannot shrink the honest part at will. This is where limits.md §3's theorem (no protocol has both accountable safety and liveness under dynamic participation) shows up in sizes.

### 2.6 Money

Bentov and Kumaresan: "an adversarial party that aborts on receiving output is forced to pay a mutually predefined monetary penalty" `[READ eprint 2014/129, abstract]`. Kiayias, Zhou and Zikas add robustness: "the adversary, after an initial round of deposits, is not even able to mount a denial of service attack without having to suffer a monetary penalty" `[READ eprint 2015/574, abstract]`. A public log with witness encryption or trusted hardware gives complete fairness `[READ eprint 2017/1091, abstract]`; witness encryption is not practical post-quantum (early-context §2).

What the recent work adds is how large the penalty must be. A withholder "that exercises rarely, in high-value states, looks like downtime, so the penalty must be sized to the largest single gain", and with fees that are refunded on reveal an attacker holding two earlier commitments makes wrong guesses nearly free `[WEB Naraghi, lines 80–86; Thm 3, Thm 4(d)]`. A YOSO paper reaches committees "of around 100 parties" for any constant corrupt fraction by exactly this route, time-lock puzzles that identify who failed and penalties on a fraud proof, and says the result "relies on cryptoeconomic incentives rather than absolute cryptographic guarantees" `[READ eprint 2026/919, lines 20–32, 98–110, 200–212]`.

For pqois `[INFERRED]`: a deposit fits a lane with a value cap, in an asset the parties to that lane accept (PT §4.7's bond cell). It does not fit an open-ended secret, and it cannot be a stake in $DREGG. What a pool member can lose without money is its vested record (C §6.2), which deters and compensates nobody.

### 2.7 A stall, a fork and a leak

| | Visible | Attributable | Reversible | So |
|---|---|---|---|---|
| Stall | to everyone, at once | after the fact, by the ticket audit | yes: escalate, restart, wait | spend margin here |
| Fork (two certificates) | once both are seen | yes: the double signers convict themselves | in part: the wider count overrides; what was accepted on one certificate is lost | size for 2⁻⁴⁰ |
| Leak (early read) | no | no: "early decryption by a coalition at or above the threshold leaves no evidence" (limits.md §9) | no | size for the worst pool you can imagine |
| Loss (never opens) | yes | usually | no | every n-of-n needs a named fallback or an explicit acceptance of loss |

Loss deserves its own row because it is a liveness failure that behaves like a safety failure for the sender. Sometimes it is wanted: dead-man's-switch schemes have a "delete" mode beside "release" `[READ eprint 2026/1352, abstract]`.

### 2.8 The ladder I would build

`[INFERRED]`
1. **Slot keys.** Makers any-trust and speak-once (as D3). Seeds held by a dialled body (171 at 137). Release by blind escrow (§2.3 b). If the body stalls, the arbiter's stall key opens a second sharing at a lower threshold in a larger gear.
2. **Attestation.** Gears, with the fold of §4 at each gear. Stalls go to the arbiter; equivocations do not need it.
3. **Generation and shuffles.** Any-trust samples with retry in place.
4. **A participant's own secrets.** Whatever policy they write. The default template for "all of my friends" is the conditioned form with a fallback they name, and principals back up their own shares.
5. **No timed pad at dealing** unless a pool wants release with no holder body and accepts that a long stall leaks.

---

## 3. Being seated in several committees

### 3.1 Three things "overlap" can mean

| Meaning | Example | Verdict here |
|---|---|---|
| Two bodies must **intersect** for safety | Byzantine quorum systems; chosen witness sets (PT §4.3) | right for small chosen sets; the wrong tool for sampled bodies at scale (§3.2) |
| Each member holds **k seats** in different committees | King–Saia-style quorum collections; overlapping shards | a sampler: bounds how many committees an adversary can take (§3.3); costs in §3.4 |
| Seats that **fail together** | one operator's fleet, one model family, one host | pure loss; count failure domains, not keys (§3.4) |

### 3.2 Intersection

A b-masking quorum system has any two quorums meet in 2b+1 servers, and its load (the access probability of the busiest server) satisfies L ≥ max{(2b+1)/c, c/n}, so L ≥ √((2b+1)/n) with quorums of size √((2b+1)n); the grid construction that meets this tolerates only b ≤ (√n − 1)/2 `[READ Malkhi–Reiter–Wool, arXiv cs/9908011, lines 1–60, 260–308 and Prop. 5.1, about 110 of 1,094]`. Against a constant corrupt fraction every strict quorum is a constant fraction of everyone. Projective planes and their boosted forms are the optimal-load end of this family and live in the b ≲ √n regime `[SNIPPET for boostFPP; not read]`.

Probabilistic quorum systems give up certainty: quorums of ℓ√n chosen at random intersect except with probability about e^(−ℓ²), which for self-verifying (signed) data is "resilient to the arbitrary failure of any constant fraction of the servers" at load O(1/√n) `[READ Malkhi–Reiter–Wool–Wright 2001, lines 168–198 of 1,424]`.

Sizes for an honest common member except with 2⁻⁴⁰ `[RAN q2 §A]`:

| n | expected common members of two 171-seat assemblies | seats for an honest overlap, φ = 1/3 | φ = 1/2 | strict masking, b = n/10 |
|---|---|---|---|---|
| 10³ | 29 | 204 | 236 | 449 |
| 10⁴ | 2.9 | 645 | 745 | 4,474 |
| 10⁵ | 0.29 | 2,040 | 2,355 | 44,723 |
| 10⁶ | 0.03 | 6,449 | 7,447 | 447,215 |

A sampled assembly of 171 does the same job at every n because conflicting certificates for one tag would both come from the same seats; nothing has to intersect. Intersection is the right frame exactly where different bodies may certify the same thing: a holder's chosen witnesses (PT §1.2's 2t − m − 1 column), and two finality rules over different windows (§4.4).

### 3.3 k seats each: overlap as a sampler

C §2.3: an adversary who sees the seating and then corrupts a share φ of members can make at most φ/τ of the committees bad "by counting alone", so two layers hold only while φ < τ₁·τ₂. That bound is attained when seating is disjoint: fill committees one by one. It stops being attained when members are scattered. King, Lonergan, Saia and Trehan build "a collection of n good quorums" in which "no processor is in more than O(log n) quorums", from an averaging sampler: a map H is a (θ, δ) sampler if for every set S at most a δ fraction of the committees it assigns contain more than |S|/s + θ of S, and random assignment with d = O(log(1/δ)/θ²) seats per committee is one with high probability `[READ King et al., quorum-building paper, lines 8–40, 120–132, 244–264 of 704]`. The quantifier is over every S, so the adversary may choose S after seeing H.

With explicit constants `[RAN q2 §C; INFERRED: a union bound over corrupt sets and captured sets]`: under random k-fold seating the captured fraction δ satisfies, roughly, δ ≤ H(φ) / (k · D(τ‖φ)), independent of n.

| Committee | counting bound (k = 1) | k = 4 | 16 | 43 | 64 | 128 | 256 |
|---|---|---|---|---|---|---|---|
| 171 seats, captured at 103, φ = 1/3 | 0.553 | 0.553 | 0.262 | 0.101 | 0.069 | 0.036 | 0.019 |
| same, φ = 1/4 | 0.415 | 0.415 | 0.128 | 0.049 | 0.033 | 0.017 | 0.009 |
| 100 seats, captured at 34, φ = 0.20 | 0.600 | 0.600 | 0.529 | 0.238 | 0.172 | 0.099 | 0.058 |
| any-trust 26, captured only if all 26, φ = 1/3 | 0.333 | 0.160 | 0.042 | 0.016 | | | |
| any-trust 40, φ = 1/2 | 0.500 | 0.271 | 0.072 | 0.028 | | | |

(Upper bounds on the fraction of committees captured; rows 4–5 from `[RAN q2 §F]`.)

A greedy attacker run against actual seatings (a lower bound on the adversary) `[RAN q2 §D, §F]`:

| Seating | committees | greedy captures | sampler bound | counting bound |
|---|---|---|---|---|
| random, n = 1,200, c = 30, captured at 18, k = 1 | 40 | 0.550 | 0.556 | 0.556 |
| k = 4 | 160 | 0.325 | 0.556 | 0.556 |
| k = 8 | 320 | 0.219 | 0.516 | 0.556 |
| k = 16 | 640 | 0.138 | 0.302 | 0.556 |
| projective plane, q = 23: 553 members, 553 committees of 24, each member in 24, any two committees share exactly one member; captured at 15 | 553 | 0.060 | | 0.556 |
| projective plane, q = 31: 993 and 993 of 32; captured at 20 | 993 | 0.045 | | 0.556 |

Readings `[INFERRED]`:
- A rule over committees ("fewer than half of the committees are bad") survives an assignment-aware adversary at φ = 1/3 once k is about 16, where disjoint seating fails at φ ≥ 0.30. This is the regime of C §2.4 item 6 without requiring everyone in every decision.
- A plane seats everyone in √n committees of √n. That is King–Saia's Õ(√n) per member, and it is the seating in which every pair of committees has exactly one linking member. It exists only at n = q² + q + 1; random k-fold seating is the general form.
- **It bounds how many, never which.** Any named committee of c seats falls to c corruptions whatever k is. Protection of a particular committee still comes from not knowing its seats until they speak (C §3.1), or from counting everyone.
- So k-fold public seating is a substitute for a private lottery only for global counts. It saves the 608 B ticket per vote and lets senders address seats.

### 3.4 What overlap costs

**A corrupt member's reach multiplies, and independence goes.** Confirmation depth (C §2.4 item 2) multiplies failure probabilities across K consecutive assemblies. That assumes K sets of different people `[RAN q2 §E]`:

| n | K | seats | distinct members | cut, counted in seats | cut, counted in people (approx.) |
|---|---|---|---|---|---|
| 10³ | 2 | 342 | 290 | 206 | 174 |
| 10³ | 8 | 1,368 | 745 | 824 | 449 |
| 10⁴ | 8 | 1,368 | 1,279 | 824 | 770 |
| 10⁵ | 8 | 1,368 | 1,359 | 824 | 818 |

C's rule "everyone seated once per epoch" is what makes depth lossless and makes the epoch's votes a vote of the pool. It should be kept for signer seats, and this is the reason.

**Seats that move together.** 171 seats at quorum 0.8, φ = 1/3, when seats come in failure domains of g `[RAN q2 §B]`:

| g | independent draws | lg P[103 corrupt seats] | P[stall] at 10% of domains silent |
|---|---|---|---|
| 1 | 171 | −40.7 | 0.000 |
| 2 | 85 | −22.8 | 0.002 |
| 3 | 57 | −16.2 | 0.010 |
| 5 | 34 | −10.6 | 0.048 |
| 10 | 17 | −7.0 | 0.083 |

In a society of agents this is the first-order risk: if seats come in operator-sized groups of five, 2⁻⁴¹ becomes 2⁻¹¹. Weight has to be per failure domain (PT §6.1), and a draw should refuse a second seat to a domain within one assembly.

**For secrets, overlap is only cost.** A member of two holder bodies sees two sets of shares. Nothing about secrecy is checked by a second pair of eyes.

**Duty.** k seats are k times the work, and a member seated in several concurrent committees is easier to locate.

### 3.5 Where overlap pays

1. **Jobs where one honest seat suffices.** More watchers can only help (C §6.3). Seating each watcher on k shards costs k downloads and gives the sampler bound above for free: at k = 16 an adversary who sees the seating can fully capture at most 4.2% of 26-seat watcher committees, against 33%.
2. **Links.** A member seated in A and in B carries what it saw in A into B at no message cost. This is what §4 turns into a rule: the linking information is a 32-byte digest.
3. **A newcomer.** The open stratum is where a new member can hold many seats on its first day. Its record grows k times as fast, and so would an adversary's, at the same cost per duty. The quota of C §6.3 bounds probation seats per assembly regardless of how many one identity holds.
4. **Rules that count committees**, when the seating must be public.

### 3.6 Design: two kinds of seat

`[INFERRED]`
- **Signer and holder seats:** once per epoch, disjoint, at most one per failure domain per assembly. Unchanged from C.
- **Watcher and link seats:** k-fold by a public sampler (hash of member, epoch, index), k = 8–16, open to the probation stratum in addition to a veteran core.
- No rule in the design asks two sampled bodies to intersect.

---

## 4. Committees that fold in what arrived from other committees

### 4.1 Who already does this

| System | What a message carries | What is counted | Lesson |
|---|---|---|---|
| Bullshark `[READ arXiv 2201.05677, about 10 lines of 2,186: grep hits]` | a vertex's edges to earlier vertices | edges as votes; parties interpret the DAG "without sending" anything more; "zero-overhead" | votes can be references |
| Mysticeti `[READ paperbin text, lines 12–34, 236–262 of 1,505, and the pattern paragraph]` | a block with "at least 2f + 1 distinct hashes of blocks from the previous round" | B′ supports B if B is "the first block encountered for validator A at round r" in a depth-first walk; "at most one of these equivocating blocks can gather support from 2f + 1 validators"; certificates are implicit | a deterministic first-seen rule makes an uncertified reference countable |
| Hashgraph `[READ SWIRLDS-TR-2016-01, lines 140–170 and 334–364 of 1,360]` | the gossip history itself | "Alice can calculate what vote Bob would have sent her"; an event strongly sees another through more than 2n/3 members and "can strongly see at most one" side of a fork | the limiting case: no votes at all |
| Chained HotStuff `[READ arXiv 1803.05069, lines 488–492 only]` | one vote per view | a vote for a block serves the later phases of its ancestors | pipelining |
| Goldfish and RLMD-GHOST `[READ eprint 2023/279, lines 14–34, 126–173 of 1,501]` | committee votes | "only votes from the most recent η slots"; strict expiry is not "compatible with any reasonable notion of resilience to asynchrony", no expiry is "not compatible with dynamic availability" | a window is a dial with a failure at each end |
| SpiralShard `[READ arXiv 2407.08651, about 180 of 2,160 lines]` | other shards' block headers inside a shard's blocks | a block is final after endorsement "in sequence from all other shards within the same endorsement group"; shards may be up to 2/3 corrupt; each group has "at least one honest shard" | the closest published design; it counts shards (AND over opaque outputs), so honest shards endorsing different forks stall it and it adds ordering rules |
| Avalanche `[READ via C §8]` | repeated small samples | consecutive agreeing polls | soft state; not a certificate |
| Lifefin `[READ arXiv 2511.15936, abstract]` | — | — | in DAG protocols "later-round vertices" needed to commit earlier ones "accumulate when commitment stalls": the dependency danger is real and was found in deployed designs |

`limits.md` §1 and §4 add two more warnings `[READ via limits.md]`: in uncertified DAGs short-term inclusion and hiding conflict with optimistic responsiveness, and block synchronisation is their measured weak point.

### 4.2 The asymmetry, and scheme F

In D1 a shard's signers "sign the root once ... unless a watcher posts an objection". They do not read the batch. A signature on a root is an attestation of uniqueness for a tag. Naming one more tag's root costs 32 bytes and requires only that the root arrived.

**Scheme F (fold).** Per slot, for a pool with J shards:
1. Each batcher posts (tag_j, root d_j) under a one-time key. Watchers per shard are as in D1.
2. There is one signer body of N seats for the slot, not one per shard. Each signer's single vote is a one-time signature over the Merkle root of its view vector v[1..J]: v[j] is the first batcher-signed root it received for tag j against which it has seen no valid objection, or empty.
3. A certificate for tag j is T signatures, each with a path showing v[j] = d_j. Signers' vectors may differ elsewhere. T = ⌈(N + m)/2⌉, where m is the smallest number with P[Bin(N, 1/3) ≥ m] ≤ 2⁻⁴⁰.
4. A tag with no certificate at the slot's end goes to the arbiter, alone.

Two certificates for one tag need 2T − N = m seats that signed two vectors under one one-time key. That is the whole safety argument, and it uses no timing assumption.

### 4.3 What it gains

`[RAN q3 §A, §H]`

| N (signer seats per slot, shared) | conflict cut m | T/N | tolerated silent | votes per shard-batch at J = 10 | J = 47 |
|---|---|---|---|---|---|
| 171 | 103 | 0.801 | 19.9% | 17.1 | 3.6 |
| 342 | 178 | 0.760 | 24.0% | 34.2 | 7.3 |
| 855 | 385 | 0.725 | 27.5% | 85.5 | 18.2 |
| 1,710 | 711 | 0.708 | 29.2% | 171 | 36.4 |
| 8,037 | 2,980 | 0.685 | 31.5% | 804 | 171 |

D1 today is 171 votes per shard-batch with cut 103 and 19.9%. Two ways to read the table:
- **Same security, J times cheaper.** N = 171 for the whole pool. At n = 10⁶ with 47 shards that is 171 signer votes per slot where D1 has 8,037.
- **Same votes, a much stronger certificate.** N = 171·J. At J = 10: cut 711 (6.9 times), stall point 29.2%. Kept at quorum 0.8 the same union is 2⁻³⁷¹ where one assembly is 2⁻⁴¹. No message is added and nothing waits.

P[an honestly proposed root is certified] `[RAN q3 §B, for the next-slot variant, which is the conservative count]`:

| a | D1 (137 of its own 171) | union of 1,881 seats |
|---|---|---|
| 15% | 0.967 | 1.000 |
| 20% | 0.530 | 1.000 |
| 25% | 0.070 | 1.000 |
| 28% | 0.010 | 0.915 |

Costs `[RAN q3 §E, §H]`: 32 B per vote if signers publish only a vector root (1.9% of a 1,660 B vote); each signer must receive J announcements per slot (15.9 kB at J = 10, 74.8 kB at J = 47) and the objections of every shard. A certificate for one tag is 245 kB at N = 171, and its 137 signatures serve all J tags; at N = 1,710 it is 2.2 MB, so a large fold needs the checkpoint proof of limits.md §10 for outsiders. Signer bandwidth, not security, limits J.

If hearing every shard's objections is too much for a signer, split the seats into J groups, have group j listen to shard j, and require for tag j both T of N and a quota of group j. The quota carries "no objection was seen by those who were listening"; the union carries uniqueness.

### 4.4 Two rules for one tag

The tempting extension is healing: if the slot's own body fell short, let the next slot's seats finish the job. By counting alone this is unsafe unless it is done in one particular way.

**Lemma** `[INFERRED; arithmetic in RAN q3 §I]`. Let rule a finalise a digest on T_a of the N_a seats. Let rule b finalise on T_b of a larger set N_b ⊇ N_a, with at least k of them from N_a. If a digest is a-final and a different one is b-final, at least T_a + k − N_a seats of N_a signed twice, and no more than that is implied. Without a quota, k is only what counting forces: for N_a = 1,710, T_a = 1,211, N_b = 3,420, T_b = 2,379, a conflict needs 170 double signers where each rule alone needs 711.

So a later, larger window may finish an earlier one only if it demands k ≥ N_a − T_a + m of the earlier seats. For the own assembly of 171 with a fast quorum q_A and a healing quota k_own, q_A + k_own = 274:

| q_A | k_own | fast–fast cut | P[fast final] a = 5% | 10% | 15% | P[own quota met] a = 15% | 20% | 25% | 30% |
|---|---|---|---|---|---|---|---|---|---|
| 137 | 137 | 103 | 1.000 | 1.000 | 0.967 | 0.967 | 0.530 | 0.070 | 0.002 |
| 146 | 128 | 121 | 1.000 | 0.979 | 0.497 | 1.000 | 0.959 | 0.558 | 0.095 |
| 154 | 120 | 137 | 0.998 | 0.554 | 0.035 | 1.000 | 0.999 | 0.937 | 0.518 |
| 162 | 112 | 153 | 0.648 | 0.020 | 0.000 | 1.000 | 1.000 | 0.998 | 0.913 |

The first row is D1: no healing is possible. Every other row buys later healing by making the in-slot quorum harder. This is C §2.5 ("a stall cannot be certified by the next body") in its general form, and it is the committee form of the fast-path results in limits.md §8. It is also why scheme F has one rule with one window: its gain comes from the union across shards in the same slot, and waiting adds little (29.2% at 1,710 seats, 30.4% at 3,420).

For a pool with one shard there is nothing to fold in the same slot. A fixed window of K slots counted flat gives, at K = 4, cut 318 and 26.8% tolerated, always K − 1 slots late; depth-4 by AND gives 2⁻¹⁶³ and cut 412 and still stalls per slot at 20% `[RAN q3 §F]`. C's finding stands: over time, AND is already lossless for safety, and the flat count buys liveness only.

### 4.5 Random seat counts

A private lottery in which each member wins independently gives an assembly whose size is random. Honest seats then count against safety as well: an equivocating batcher splits them, so two certificates need honest + 2·corrupt ≥ 2T. `[RAN q3 §G]`; the model reproduces Algorand's 2,000-seat figure to a bit (2⁻²⁸·⁷ against their 2⁻²⁷·⁶).

| Expected seats | T for 2⁻⁴⁰ | T/N | largest silent share with P[live] ≥ 0.99 | fixed-count figure (§4.3) |
|---|---|---|---|---|
| 171 | 186 | 1.09 | none | 0.801, 19.9% |
| 513 | 462 | 0.90 | none | 0.743, 25.7% |
| 855 | 723 | 0.846 | 7.9% | 0.725, 27.5% |
| 1,710 | 1,354 | 0.792 | 15.7% | 0.708, 29.2% |
| 8,037 | 5,812 | 0.723 | 25.4% | 0.685, 31.5% |

An expected 171 seats with quorum 137 is at lg −6.9. A single assembly needs about 1,493 expected seats at ratio 0.8, 818 at 0.85 or 518 at 0.9 to reach 2⁻⁴⁰. The fold reaches it with assemblies of the size C intended: 10 shards' seats in one count are the 1,710 row. Under a private lottery the fold is therefore not an optimisation; it or a constant-size lottery is needed.

### 4.6 Dangers

1. **Uniqueness is not validity.** A folded vote says "this is the one root I saw for that tag". Validity still rests on the shard's watchers and on signers who were listening for objections. A relying party that reads a fold as "checked by 1,710 seats" has been misled; the certificate format should say which seats were listening (the quota of §4.3).
2. **The adversary chooses what arrives.** A batcher that sends two roots, with control of delivery, splits honest views so that neither root reaches T. This wedges its own tag and nothing else, because certificates are per position. It can never produce two certificates without m double signers. Both roots carry the batcher's one-time signature, so the wedge is an equivocation, which is a presence: the arbiter voids the tag on evidence, with no timeout.
3. **Unbounded dependency.** If shard j's next batch builds on a root that is not yet certified, a stall leaves a chain of conditional batches (Lifefin's finding). Bound the pipeline to one or two slots and halt the shard beyond that.
4. **Coupling.** One signer body serves all shards, so its stall is everyone's stall. It stalls no more often than one assembly did, and at N = 1,710 much less.
5. **Value at risk.** With N = 171 shared, the 103 seats whose purchase forges one tag forge all J tags of that slot. Where bribery is the concern, N should grow with what a slot carries; the table's larger rows do that.
6. **Subscription leaks seats.** A signer must hear all J announcements just before it votes. C already lists this for D2.

---

## 5. For the sibling files

- **C §2.1, D1, D2: the 171-seat figure assumes exactly 171 seats.** If seats are assigned by private per-member tickets, the count per slot is binomial and lg P[conflict] at quorum 137 is −6.9 (§4.5). Options: public balanced sortition (the seating visible from the beacon); the two-stage constant-size lottery of eprint 2026/919 ("a pre-committee of expected size, say, 2n", then exactly n `[READ lines 125–136]`; the second stage is unread); a roster certified one step ahead (§2.5); or scheme F.
- **C D1: signers should be a pool-level body.** Per-shard signer assemblies buy nothing that a shared body with per-position certificates does not (§4.2), and cost J times as much.
- **C D3: replace the 800-at-363 holder body** with a dialled one and the §2 ladder (§1.3).
- **C §2.5 can be stated as the lemma of §4.4**, which also says when healing is possible (a quota of the earlier seats) and what it costs (a harder fast quorum).
- **C §2.3, §2.4 item 6:** the worst-case bound φ < τ₁·τ₂ is for disjoint seating. With k-fold seating it becomes about 4.2/k of committees at these parameters (§3.3).
- **PT §1.2, §4.8:** add the two readings of n-of-n (§1.2) and the conditioned fallback as the default template for "all of them".
- **limits.md §7, first row:** add "or a second body for liveness: all n, or t′ of them with a standing arbiter's stall key".
- **limits.md §11:** hash-only timed release now has a measured instance (leanSeal) and a statement of when forced opening is feasible (γ ≤ ratio of protocol times).

---

## 6. How each claim could be wrong, and a first test

| Claim | How it could be wrong | First test |
|---|---|---|
| The conditioned fallback keeps n-of-n secrecy against everyone but "t′ holders with R" | the wrapped second sharing leaks something about the first; R's stall decision can be induced by delaying S's releases, so a network adversary plus t′ holders plus R's ordinary behaviour suffices | write it as a policy in pqtr-sched with two sharings of one key and a `Resolver` lane for the stall; game: adversary delays, R honest. Control: with R's lane never admitting stall, 25 of 26 holders learn nothing |
| Timed pads cost γ·W core-seconds and hold for W | γ is an estimate; leanSeal assumes an attacker 3.7 times faster than the fastest published SHA-256 design, and "a published measurement of the sequential latency of iterated SHA-256 on latency-optimized hardware" is missing `[WEB Naraghi, lines 623–640]` | build the 2 s and 12 s pads cleanly (not from workshop code) and time generation and forced opening on three machines. Control: forced-open time over build time equals core count within 10% |
| Retry in place leaks nothing | an aborting hop in a shuffle learns something from the partial output; identification needs more than a timeout | NR §8.4's game, written out; read Kondi–shelat's body for the mixnet case |
| Gears settle at 58–136 seats | the silent share is not stationary; an adversary alternates silence to force restarts and load the arbiter | simulate against an adversary that times its silence; measure arbiter decisions per 1,000 slots |
| The sampler bound | it is a union bound for random seating and a greedy attacker; the truth lies between 0.14 and 0.30 at k = 16 in the small case | exhaustive or LP-relaxed attack on n = 60, c = 10; and the bound for a concrete hash-based seating |
| Scheme F is safe by counting | a seat that signs one vector with two different paths for one position (a malformed tree) is not caught by "one signature per leaf" | fix the vector encoding so position j has one canonical path; prove the per-position counting lemma in Lean beside C's COMMIT lemma |
| The lemma of §4.4 is tight | a cleverer healing rule uses evidence other than seat counts (for example the earlier seats' own signed views) | search small cases: all rule pairs over 7 + 7 seats, exact |
| Random seat counts break the 171 figure | C intends a seating that is exact and I misread it | ask; then run `tail.py`'s Poisson functions on C's own parameters |
| Signers can hear J objection feeds | objection floods; a watcher objecting to everything | D1's simulator with J = 10, a spamming watcher, and a per-identity objection limit |

---

## 7. What I read and what I did not

**Read in this lane** (lines of extracted text).
- Design files: `committees.md` 531 of 531; `participant-trust.md` 563 of 563; `limits.md` 243 of 243; the negatives-revisited report 406 of 406; L12 391 of 391; early-context 171 of 171; the pqois-vision note. `integration.md` appeared while I worked: headings only. `pqtr-tske.md`: lines 14–18, 50–75 of 250.
- Bounds and fairness: Katz 2006/455, lines 1–112 and the two theorem statements, of 1,100. Bhadauria et al. 2024/2059, lines 14–40, 60–182 of 1,636. Kondi–shelat 2022/257, abstract. Bentov–Kumaresan 2014/129, Kiayias–Zhou–Zikas 2015/574, Choudhuri et al. 2017/1091: abstracts. 2025/1557, 2026/381: abstracts, not used.
- Time: the leanSeal page, all 64 lines `[WEB]`. Naraghi, "Reveal Optionality in Encrypted Mempools" (October 2026, posted on ethresear.ch, single author, Lean-checked "finite-probability and arithmetic core"), lines 1–112, 300–345, 500–560, 600–700 of 1,227 `[WEB]`. Abstracts of 2025/047, 2024/540, 2023/932, 2026/2306. Timed secret sharing 2023/1024, lines 8–30, 150–166, 1140–1150 of 2,168. CRAFT 2020/784: half its abstract, not used.
- Liveness: GearBox 2021/211, lines 146–171, 222–232 of 2,408. Accountable Liveness 2025/693, lines 10–36 of 1,662 and grep hits. Reticulum arXiv 2310.11373 and Instachain 2022/413: abstracts. eprint 2026/919, lines 8–32, 98–110, 125–136, 158–166, 184–192, 200–212, 531–562 of 2,222. 2025/880, 2026/1352, 2025/279: abstracts. ELVES: the tranche paragraph (lines 249–277) only.
- Overlap: Malkhi–Reiter–Wool arXiv cs/9908011, about 110 of 1,094. Malkhi–Reiter–Wool–Wright 2001, lines 8–30, 168–198 of 1,424. King–Lonergan–Saia–Trehan, lines 8–40, 120–132, 244–264 of 704. SpiralShard, about 180 of 2,160.
- Folding: Mysticeti, about 85 of 1,505; the Hashgraph report, about 60 of 1,360; RLMD-GHOST 2023/279, about 70 of 1,501; Lifefin, abstract; Bullshark and HotStuff, grep hits only.

**Not read.** Cleve; Ishai et al. 2006 (through Katz); Mahmoody–Moran–Vadhan (through two abstracts and the leanSeal page); the leanSeal paper itself (the page only); arXiv 2609.38894 (in paperbin, unopened); TARDIS and CRAFT; Narwhal, Cordial Miners, Shoal++, Thunderella; Pyramid, CoChain, TRAIL; Vigil beyond a search excerpt (the extracted abstract was unreadable); any mixnet paper; boostFPP and the rest of the quorum-system constructions; King–Saia's adaptive paper (C read it); the second stage of 2026/919's lottery; proofs in every paper above.

**Not done.** No proof. No protocol specified to the level of messages. Every number is exact arithmetic on a binomial or Poisson model with independent seats, or a small simulation; the timed-escrow costs rest on two web pages' constants. The semantic-scholar connector failed to connect in this session; search was 22 Kagi queries, saved in scratch.

## Files

- This file: `~/dev/pqois/docs/design/thresholds-and-overlap.md`
- Scripts and outputs: `~/dev/pqois/docs/design/scripts/overlap/` (`tails.py`; `q1_secrecy_liveness.py` §A–J; `q2_overlap.py` §A–F; `q3_fold.py` §A–J; each with its `.out`)
- Scratch (clearable): `<scratch>` (`txt/` extractions, `dl/` downloads, `kagi/` search results)
- Added to `~/paperbin/`, each with a `.txt`: Naraghi 2026 (reveal optionality); Malkhi–Reiter–Wool 1999; Malkhi–Reiter–Wool–Wright 2001; King–Lonergan–Saia–Trehan 2011; Vigil 2609.18778; SpiralShard 2407.08651; Lifefin 2511.15936; and from the ePrint mirror 2006/455, 2024/2059, 2026/919, 2023/1024, 2025/693, 2022/257, 2026/2306.
- `WANTED.md`: nothing added; every ePrint paper I needed was in the mirror.
