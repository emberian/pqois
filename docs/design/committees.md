# pqois: layered, evolving committees

> **Retired as design (2026-12-21).** Sampled assemblies are out under the classical standard. What of this file is withdrawn and what is kept: `retired-sampling.md`. The working design is `architecture-v2.md`.

2026-12-21. Research lane. Nothing here is built or proved. Companion files: `limits.md`, `architectures.md`, `variables.md`, `questions.md` in this directory; `../landscape/01-sybil-membership.md` (LS-01) for Sybil bases. Scripts and their outputs are in `scripts/committees/` (run with `python3 -I`); a second copy is in the lane's scratch directory, listed at the end.

ember's question (2026-12-21):

> "regarding committees, if there is some kind of nonlinear scale benefit, is there a multilayer scheme that somehow combines the outcomes randomly distributed committees (that would evolve over time)? i'm especially interested in any ways that this could lead to gains towards 'permisionlessness'"

and the later steer: "I'm hoping our own construction is flexible enough that it can scale from webs of trust to these other things, up to the participant really ... i'm against totalizing architectures and towards flexibility, and i have in mind a mixed society of AIs and humans, with the legacy nations also still existing for a while at first."

**Tags.** `[RAN x §y]` is output of `scripts/committees/x`, section y. `[READ src, lines a–b of N]` means I read those lines of the extracted text in this lane. `[READ via X]` means a lane report I read says so and I did not open the source. `[SNIPPET]` is a search excerpt only. `[RECALLED]` is memory, unchecked. `[INFERRED]` is my reasoning, checked by nobody.

**Words.** A *pool* is a roster with a weight rule. A *seat* is one draw from a pool. An *assembly* is the set of seats drawn for one task. φ is the corrupt share of a pool's weight; *a* is the share that is silent for any reason. ρ is a quorum as a fraction of an assembly's seats. A *cut* is the smallest number of seats whose corruption breaks a structure.

---

## 0. Answers in brief

1. **The nonlinear benefit is real and it is one thing: an assembly's failure probability falls exponentially in its size, and the size needed does not depend on how many others exist.** Everything else follows from that. 171 seats at quorum 0.8 cannot be made to certify two conflicting things except with probability 2⁻⁴⁰ when a third of the pool is corrupt, whether the pool has 10³ or 10⁶ members `[RAN amplify.out §I]`.
2. **Stacking committees of committees does not amplify.** For a fixed number of seats, one assembly counted seat by seat is the best structure for safety and liveness together. A vote of m out of K sub-committees keeps roughly m/K of the exponent per layer (a half to two thirds for a majority), and a worst-case (assignment-aware) adversary needs only the product of the layers' thresholds: 1/3 × 1/2 = 1/6 of the seats for two layers `[RAN §B, §D, §I2]`. The starting point's "tower" does not exist. What random assignment avoids is the worst case; it does not turn layering into a gain.
3. **The lever that is worth more than layering is the quorum dial.** Under partial synchrony a body with quorum ρ is safe while fewer than 2ρ−1 of its seats are corrupt and live while at most 1−ρ are silent. Asking for safety against 1/3 and liveness against the 5–15% of faults actually present gives 56–171 seats where the symmetric 2/3 rule needs more than 9,600 for a pool 30% corrupt and cannot exist at one third `[RAN §A2, §I; READ GearBox 2021/211, lines 130–200 of 2,408]`.
4. **Layers do pay in six places**, each for a reason other than statistics (§2.4): when the work inside a committee is superlinear; across time (confirmation depth, and an epoch whose slot assemblies add up to the whole pool); for checkable claims (a small any-trust layer with escalation); for separating jobs that need different sample sizes; across pools with different Sybil bases; and against an adversary who sees the assignment, provided everyone is seated.
5. **Two things cannot be layered.** Secrecy cannot be appealed: what a small body saw, it saw. And "nothing was decided" is an absence, which a later body can establish only under synchrony or through one standing arbiter (§2.5). So every ladder has a top that is a single body, and every secret needs its full threshold in the first layer that holds it.
6. **Toward permissionlessness, the gains are four** (§6). (a) Joining touches nobody: a newcomer registers one hash root and affects only draws made after the next beacon. (b) The duty cycle falls as c/n, so the cost of being a member falls as the pool grows (4.95 MB a day at n = 10⁶ in design D1 against 4.95 GB at 10³) `[RAN costs.out D1]`. (c) Jobs where one honest participant suffices can be opened to anyone at once, because extra participants there can only help; a newcomer is useful on its first day without being trusted. (d) A seat quota for a probation stratum bounds what any flood of newcomers can do to a draw, at a stated price in committee size (§6.3). None of this removes the need for something scarce behind each pool. It makes the scarce thing a per-pool choice and lets a relying party combine pools.
7. **An assembly is one kind of authority, not the mechanism.** In L13's terms it is an atom (pool, beacon epoch, tag). A participant's policy is a monotone formula over atoms of any kind: a key they hold, notaries they chose, a group, an assembly nobody chose, a whole pool, a court (§1). The sampled assembly earns its place as the witness two strangers can share without having chosen each other.

**Best design, in five sentences.** Give every pool member one committed hash tree per epoch that carries its lottery tickets, one-time vote keys and release seeds, and draw one speak-once assembly of about 171 seats per slot at quorum 0.8, so that each slot's certificate is safe to 2⁻⁴⁰ against a pool one-third corrupt and the cost per decision is the same at 10³ and 10⁶ members. Arrange the lottery so that every member is seated once per epoch; then the epoch's slot votes, counted seat by seat, are a quorum of the whole pool, which gives a second, slower finality that an adversary cannot defeat by corrupting or bribing one assembly and that convicts whoever signs twice. Let anyone watch and object from the first day (one honest watcher among 26–40 is enough for anything checkable), admit newcomers to voting seats through a quota-limited probation stratum, and let weight vest through beacon-assigned, cross-checked service. Keep secrecy out of the small bodies: senders seal to 28 independently dealt keys whose shares are held at the largest threshold available, and the released keys are the beacon that draws the next assemblies. Treat each such pool as one authority among those a participant may name in a policy, next to chosen notaries, groups and legacy institutions (D2 with D1 and D3, §5).

---

## 1. Where an assembly sits: authorities on a continuum

### 1.1 What a relying party needs

breadstuffs' sovereign cell is the reference case: the holder keeps the cell's state and the federation stores "only a 32-byte state commitment. The agent must provide cell state in each turn" `[READ breadstuffs cell/src/cell.rs, lines 11–19 of 1,560]`. Two sovereign cells in one federation exchange with "0 (peer exchange)" messages and disclose "Commitment only" `[READ breadstuffs plans/privacy-governance-fluidity.md, lines 233–241 of 329]`. For a counterparty of such a cell `[INFERRED, using limits.md §2]`:

| Need | Who can supply it |
|---|---|
| The turn is valid | the turn's own proof; no committee |
| No other successor of (cell, sequence) exists | a witness the counterparty credits. This is uniqueness (consensus number 1), the one job where letting each party choose its witnesses adds real tolerance (limits.md §2, the 2026 asymmetric-trust result `[READ via limits.md]`) |
| This is the latest state, or a thing has not happened | a cut the counterparty accepts as current |
| The state survives its holder | the holder, plus any backup it arranges |

Only rows 2 and 3 need a witness. A witness is whatever the relying party credits, and that differs by who is relying.

### 1.2 Authority constructors

L13 defines an authority as "an independently keyed party (an operator, a guardian, an oracle) or a quorum holding a joint key", an atom as a pair (authority, tag), and a policy Γ as "a monotone access structure over atoms"; each authority "has an evidence procedure and releases τ only when it accepts τ" `[READ L13 report §1.1, lines 49–75 of 417]`. The same shape serves attestations (signatures on a tag) and releases (a key for a tag). The constructors below are all authorities in that sense `[INFERRED]`.

| Constructor | Who credits it | Cost to use | What breaks it | Evolves how |
|---|---|---|---|---|
| Self | the holder | none | the holder | — |
| Chosen(t; k₁…k_m): notaries or friends | those who chose them, and whoever accepts the chooser's judgment | m signatures or m encapsulations | t of the named parties | the chooser edits the list |
| Group(G, rule): a standing group with its own amendment rule | its members and those who joined it | one agreement of size g | the group's quorum | Constitutional Consensus amendment `[READ via prior-art report §5.6]` |
| Assembly(P, β, tag; c, ρ): seats drawn from pool P by beacon β | anyone who credits P | c votes, flat in the size of P | 2ρ−1 of c seats (two conflicting attestations), ρ of c (a held secret) | redrawn per tag |
| Quorum(P; ρ): the whole pool | anyone who credits P | one vote per member per epoch | the pool's threshold | membership ledger of P |
| Institution(key, procedure): a court, registrar or national identity service | those subject to it or who credit it | its own process | the institution | its own law |

Combinators: AND, OR, t-of-m (L13's linear sharing); **depth** (K consecutive assemblies, §2.4); **escalate** (an attestation stands unless objected to in a window, then goes to a larger body, §2.4); **quota** (an assembly whose seats are split in fixed shares among strata or pools, §6.3).

L13's nesting rule carries over: use the event-major form, where each event leaf is the threshold over that authority's members, because it "is the one that means 'a quorum attested the event'" `[READ L13 §1.3, lines 106–108]`.

### 1.3 The continuum, evaluated

One evaluator, exact for read-once formulas over independent leaves `[RAN policy.out]`. For named parties the probabilities are the chooser's own estimates; for assemblies they are binomial tails. "Broken" is secrecy (the colluding leaves satisfy Γ); "dead" is release failing (the leaves that answer do not satisfy Γ). Header is 1,136 B per key the sender encapsulates to (L13's figure for construction A).

| Policy | log₂ P[broken] | log₂ P[dead] | Header | Cut |
|---|---|---|---|---|
| one notary (1% collusion, 1% dead) | −6.6 | −5.6 | 1.1 kB | 1 |
| 3 of 5 friends (5%, 5% each) | −9.8 | −6.9 | 5.7 kB | 3 |
| 5 of 7 chosen notaries (2%, 2%) | −23.9 | −9.0 | 8.0 kB | 5 |
| group of 30 at 21 (10%, 5% each) | −47.3 | −6.7 | 34.1 kB | 21 |
| assembly 26, all 26, φ = 1/3; 5% silent | −41.2 | −0.4 | 29.5 kB | 26 |
| assembly 56 at 51, φ = 1/3; 3% silent | −61.8 | −7.3 | 63.6 kB | 51 |
| assembly 171 at 137, φ = 1/3; 5% silent | −117.5 | −39.7 | 194.3 kB | 137 |
| same, 15% silent | −117.5 | −4.9 | 194.3 kB | 137 |
| holders 800 at 363 with one dealt key, φ = 1/3 | −39.7 | below −1000 | 1.1 kB | 363 |
| friends(3/5) AND assembly(171 at 137) | −127.3 | −6.9 | 199.9 kB | 140 |
| assembly(pool X, φ = 1/3) AND assembly(pool Y, φ = 1/2), 56 at 51 each | −95.8 | −6.3 | 127.2 kB | 102 |
| 2 of 3 pools, assemblies 91 at 78, φ = 0.2, 1/3, 0.6 | −103.8 | −39.8 | 310.1 kB | 156 |
| friends(3/5) OR court (0.1% collusion, 20% dead) | −8.9 | −9.2 | 6.8 kB | 1 |
| [friends OR court] AND holders(800 at 363, dealt) | −48.6 | −9.2 | 8.0 kB | 364 |
| 26 of 28 dealer-sampled keys (NR §8.3), φ = 1/3 | −33.8 | by backup | 31.8 kB | 26 |

Readings `[INFERRED]`:
- Chosen parties give a few to a few dozen bits, and the number is the chooser's belief. Assemblies give 40–120 bits from a stated assumption about a pool. They are different kinds of statement and a policy can use both.
- **The further a fact must travel, the more widely credited its witness has to be**, because each later receiver applies its own Γ. Friends suffice for a secret shared with friends. A payment that will be passed on to strangers needs a witness the strangers credit. A sampled assembly is the one constructor whose composition nobody chose, so two parties who both credit the pool need no prior relationship, and its cost does not grow with the pool.
- An assembly keyed per seat is expensive for a sender (194 kB at 171 seats). Assemblies fit attestation, and release only through a dealt key (§5, D3).
- Chosen trust concentrates. In the 2019 measurement of Stellar, "all of the nodes in Stellar cannot run SCP if only two nodes fail. To make matters worse, these two nodes are run and controlled by a single organization" `[READ Kim–Kwon–Kim arXiv 1904.13302, lines 1–40 of 622, from the landscape lane's copy]`. LS-01 reports the same shape in 2026: a tier of 7 to 35 organisations forms `[READ LS-01 §0 item 2]`. So nothing here should need everyone's choices to overlap globally. For uniqueness only the payer's and payee's policies must overlap; for a decision among a group, the group needs one shared quorum system (limits.md §2).

### 1.4 Pools are plural

A pool is (roster commitment, weight rule, admission rule, beacon source). Anyone can found one: a guild of operators, a web-of-trust neighbourhood, a nation's registry of residents, one AI operator's fleet with the operator liable, the genesis operators of pqois. There is no global Sybil measure in this document. Each pool has its own (§6.2), and a relying party says which pools it credits and how they combine. A legacy institution appears either as an Institution atom in a policy (a court order as a release condition, as in L13 §2.1's event calendars) or as the admission rule of a pool (one seat per verified resident). `[INFERRED]`

For a mixed society of people and AIs this matters because one-person-one-seat does not extend to software: an operator can start any number of agents. A pool of agents needs a weight that splitting cannot raise (a liable principal's vouch with a budget, a service record, a bond in another asset), and human pools need not accept that rule for themselves. Policies that require assemblies from two differently based pools are the way to avoid trusting either base alone (§2.4 item 5).

---

## 2. The math of amplification

Model for this section: seats are independent draws from a pool with corrupt weight share φ (weighted sortition; sampling without replacement is slightly better). An assembly with tolerance τ is *bad* when at least τc of its c seats are corrupt. The adversary is static unless a paragraph says otherwise. The library reproduces Algorand's 5·10⁻⁹ at 2,000 seats, GearBox's 35 and (to 0.6%) 1,713, RapidChain's 250, Ethereum's 111, and the earlier lanes' 26, 69 and 845-class figures `[RAN check_lit.out; amplify.out §I2]`.

### 2.1 One assembly, by job

Any-trust (fails only if every seat is corrupt): c = λ / log₂(1/φ) `[RAN §A1]`.

| φ | 2⁻²⁰ | 2⁻⁴⁰ | 2⁻⁶⁰ |
|---|---|---|---|
| 0.25 | 10 | 20 | 30 |
| 1/3 | 13 | 26 | 38 |
| 0.5 | 20 | 40 | 60 |
| 2/3 | 35 | 69 | 103 |
| 0.9 | 132 | 264 | 395 |

Threshold (bad when corrupt ≥ τc), seats for 2⁻⁴⁰ `[RAN §A2]`:

| φ | τ = 1/3 | 0.40 | 0.45 | 1/2 | 0.60 | 0.80 |
|---|---|---|---|---|---|---|
| 0.10 | 127 | 81 | 63 | 51 | 34 | 18 |
| 0.20 | 514 | 241 | 156 | 113 | 66 | 31 |
| 0.25 | 1,438 | 461 | 265 | 175 | 91 | 38 |
| 0.30 | 9,601 | 1,106 | 503 | 289 | 131 | 47 |
| 1/3 | none | 2,566 | 854 | 427 | 171 | 56 |

The size is λ divided by the Chernoff exponent D(τ‖φ), which is quadratic in the gap τ−φ: 0.0037 bits per seat at φ = 0.30, τ = 1/3 against 0.77 bits at τ = 0.8 `[RAN §A3]`. All the cost of a committee is in how close its tolerance sits to the pool's corruption.

**The quorum dial.** With quorum ρ under partial synchrony, two conflicting certificates need 2ρ−1 of the seats corrupt, and progress needs at most 1−ρ silent. GearBox states this as 2L + S < 1 and reports for 10,000 parties, 30% corrupt, 60 bits: 5,886 seats for the symmetric one-third rule, 35 seats at S = 99%, L = 0 `[READ 2021/211, lines 14–35, 130–200]`. Seats for safety 2⁻⁴⁰ against a pool that is φ_s corrupt, and the probability that the assembly then reaches quorum when a fraction a of seats is actually silent `[RAN §I]`:

| φ_s | ρ | safe below | seats | P[live] a = 3% | 5% | 10% | 20% |
|---|---|---|---|---|---|---|---|
| 1/3 | 1.00 | all | 26 | 0.45 | 0.26 | 0.06 | 0.00 |
| 1/3 | 0.90 | 0.8 | 56 | 0.99 | 0.94 | 0.51 | 0.02 |
| 1/3 | 0.85 | 0.7 | 91 | 1.00 | 1.00 | 0.93 | 0.11 |
| 1/3 | 0.80 | 0.6 | 171 | 1.00 | 1.00 | 1.00 | 0.53 |
| 1/3 | 0.75 | 0.5 | 427 | 1.00 | 1.00 | 1.00 | 0.99 |
| 1/3 | 0.70 | 0.4 | 2,566 | 1.00 | 1.00 | 1.00 | 1.00 |
| 1/2 | 0.90 | 0.8 | 132 | 1.00 | 0.99 | 0.55 | 0.00 |
| 1/2 | 0.85 | 0.7 | 305 | 1.00 | 1.00 | 1.00 | 0.01 |
| 1/2 | 0.80 | 0.6 | 1,241 | 1.00 | 1.00 | 1.00 | 0.51 |

Safety against half the pool is available at 132–305 seats if one accepts that such a body stalls when more than 10–15% of it is silent. This is the single most useful number for a system with nothing to slash: safety can be designed for a large corrupt share and liveness for the small share actually present, and a stall is visible and recoverable where a safety failure is not `[INFERRED]`.

### 2.2 Combining K committees at equal seats

N = K·c seats in total, τ = 1/3 inside each committee. Each cell is log₂ P[unsafe] / log₂ P[stalled]; corrupt seats are silent `[RAN §B]`.

| φ | N | K × c | flat (or union count) | AND (all K sign) | 2/3 of K | majority of K |
|---|---|---|---|---|---|---|
| 0.20 | 1,200 | 4 × 300 | −88.7 / −88.7 | −97.9 / −22.5 | −71.4 / −46.4 | −71.4 / −46.4 |
| 0.20 | 1,200 | 12 × 100 | −88.7 / −88.7 | −124.9 / −6.8 | −74.3 / −42.4 | −63.2 / −52.6 |
| 0.20 | 1,200 | 24 × 50 | −88.7 / −88.7 | −146.7 / −1.8 | −78.5 / −35.0 | −58.4 / −52.2 |
| 0.25 | 1,200 | 12 × 100 | −33.9 / −33.9 | −62.2 / −1.8 | −32.6 / −16.5 | −26.8 / −21.4 |
| 0.25 | 2,400 | 12 × 200 | −64.4 / −64.4 | −94.1 / −4.3 | −53.8 / −29.6 | −45.3 / −37.2 |

- **Union count** (count every seat of the K committees against one threshold) is the flat committee. It is available whenever the committees' outputs are individual, attributable votes.
- **AND** is safer than flat and useless for liveness: one dead committee stalls. In the limit c = 1 it is the any-trust rule.
- **m-of-K over opaque outputs** (each committee speaks with one voice) is worse than flat on the weaker of its two sides in every row. The price of compressing a committee's votes into one bit is about a factor K/m in the exponent.

### 2.3 The cut, recursion, and the worst case

To first order, log(1/p) ≈ cut × D(τ‖φ)/τ, where the cut is the number of seats that must be corrupt. Layering never raises the cut per seat: the cut of m-of-K is m·τc of Kc seats, a fraction (m/K)·τ `[RAN §C; the measured bits per cut seat are 0.085–0.15 against a predicted 0.075 because small committees gain from rounding and prefactors]`.

Majority-of-k recursion over leaf committees, φ = 0.20 `[RAN §D]`:

| leaf c | k | depth | seats | fraction needed in the worst case | log₂ p, tree | log₂ p, flat, same seats |
|---|---|---|---|---|---|---|
| 100 | 3 | 1 | 300 | 0.222 | −19.2 | −24.5 |
| 100 | 3 | 2 | 900 | 0.148 | −36.9 | −67.4 |
| 100 | 3 | 3 | 2,700 | 0.099 | −72.2 | −194.8 |
| 100 | 5 | 2 | 2,500 | 0.120 | −80.4 | −181.3 |
| 100 | 5 | 3 | 12,500 | 0.072 | −237.8 | −885.1 |

Under random assignment the tree's failure probability still falls fast, but it keeps a shrinking share (0.79, 0.55, 0.37) of the exponent the same seats would give flat. Against an adversary who places corruptions after seeing the tree, the tolerated share multiplies down: with every party seated on d committees, at most φ/τ₁ of the committees can be bad by counting alone, so a top layer tolerating τ₂ holds iff φ < τ₁·τ₂: 0.111 for two one-third layers, 0.25 for two one-half layers, 0.40 for a 0.8 layer under a one-half layer `[RAN §I2; INFERRED]`. This is the n^0.63 phenomenon of recursive majority in the full-information coin-flipping literature `[RECALLED: Ben-Or–Linial]`.

King and Saia's protocol is the constructive version of the worst case, and its trick is worth keeping: "instead of electing processors, we elect arrays of random numbers ... the arrays are split among increasingly larger numbers of processors as the array is elected higher up", with shares of shares and erasure, so that "the more important the arrays, the more processors need to be taken over" `[READ arXiv 1002.4561, lines 137–148, 195–200 of 923]`. They elect secrets, not people. Their sharing is iterated (a share of a share), which again multiplies thresholds down; they note "any t ∈ [1/3, 2/3] would work" `[READ lines 229–232]`. The tree-of-committees protocol under the polylog results had an analysis gap for nineteen years `[READ via limits.md §1]`.

### 2.4 Where layers pay

1. **Superlinear work inside a committee.** If the inner protocol costs c² messages, K small committees cost K·c² against (Kc)² flat. At a fixed message budget a two-level majority beats flat: 10⁶ messages buy 2⁻⁷⁵ flat (1,000 seats) or 2⁻²⁸⁰ in 97 committees of 64 (6,208 seats), φ = 0.20 `[RAN §F]`. If the inner step is linear (seats send one vote to a collector), there is nothing to gain. This is the L14 finding from the other side: recursion pays only for interactive sub-protocols such as multiplication or dealing checks.
2. **Time.** One assembly per slot, drawn independently of the branch; a decision K slots deep is reversed only if K consecutive assemblies are bad: p^K. AND is lossless here and its liveness cost is only delay, because a dead slot is skipped. Each relying party picks its own K. At c = 100, quorum 0.8: 2⁻³¹ per slot at φ = 0.30, so 2⁻⁶² at depth 2; at τ = 1/3, c = 300, φ = 0.20: 2⁻²⁴·⁵ per slot, 2⁻⁹⁸ at depth 4 `[RAN §H]`. The sampling must not depend on the branch, or each fork gets its own assembly `[INFERRED]`.
3. **The epoch union.** If every pool member is seated once per epoch, the union of the slot assemblies' individual votes is a vote of the whole pool. Counting it seat by seat costs no new messages and gives the flat exponent of §2.2 over n seats. This is what Ethereum does with slot committees inside an epoch and a two-thirds count over all of them; its committee floor of 111–128 is the figure for an attacker with one third of validators taking two thirds of one committee `[SNIPPET eth2book.info, committees; reproduced at 2⁻⁴⁰·² in RAN §I2]`.
4. **Checkable claims.** When a wrong output can be shown wrong by a short proof (a state transition, a dealt key that does not regenerate, a double signature), one honest participant suffices to stop it. A first layer of 26–40 any-trust seats, an objection that escalates to a larger body, and a top body that judges: mean cost 29–44 seats when 1% of claims are challenged, with the false-claim probability φ^c of the first layer (2⁻⁴¹ at one third with 26 seats; 2⁻⁴⁰ at one half with 40) `[RAN §L]`. With attributable seats the detection probability is φ^(R·c) over R redundant assemblies; with opaque assembly outputs it is only P[all R are bad]: for three assemblies of 20 at φ = 1/3, 2⁻¹⁰ against 2⁻⁹⁵ `[RAN §K]`. Polkadot's ELVES is this ladder in production: a backer commits first, a VRF-drawn committee of tens audits, each no-show is replaced by a new tranche, and "if, however, any auditors claims the block is invalid then all auditors check"; at 2⁻⁶⁰ and one third corrupt its expected committee is at most 466 `[READ eprint 2024/961, lines 19–60, 100–131, 213–262 of 1,249, from the landscape lane's copy]`.
5. **Different pools.** A policy "assembly from pool X AND assembly from pool Y" is broken only if both pools' assumptions fail; "2 of 3 pools" tolerates one failed base either way (§1.3 rows 11–12). If a common weight unit exists, one assembly with a fixed quota of seats per pool is better than a vote among per-pool assemblies (it is the union count again); Minotaur proves the corresponding statement for work and stake, security "as long as the cumulative adversarial power across all resources is bounded" `[READ eprint 2022/104, abstract, lines 17–26 of 1,207]`. Voting among pools needs no exchange rate, which is why it suits pools that do not recognise each other's units.
6. **An adversary who sees the assignment, with everyone seated.** The counting bound of §2.3 needs no randomness at decision time and no secrecy of the assignment. It costs every party a seat in every decision (total work n·polylog, not c), and it is the regime of King–Saia and of Boyle–Cohen–Goel `[READ via limits.md §1]`.

Job separation (different sample sizes for making, holding, mixing and computing) is the negatives-revisited lane's point and is not repeated here `[READ NR §4]`.

### 2.5 What cannot be layered

**Secrecy cannot be escalated.** An appeal can undo an attestation; it cannot undo a disclosure. A secret is as safe as the first body that can open it. So the release side takes its full threshold up front, and the combiners that help are AND across independently held keys (the sender needs every committee to stay closed) with a separate, wide backup for liveness (NR §8.3's decoupling) `[INFERRED]`.

**A stall cannot be certified by the next body.** Suppose assembly 0 (c seats, quorum q, at most X corrupt) may have decided v and a later body wants to decide something else for the same slot. A decision by assembly 0 leaves at least q − X honest seats that know it. To be sure of hearing one of them the later body must hear from more than c − (q − X) seats of assembly 0, and when X is near its bound 2q − c that is q seats: exactly the number whose absence caused the stall `[INFERRED]`. This is limits.md §2's row "every decision about an absence needs consensus or a synchrony assumption" in committee form. GearBox meets it with a control chain "that is always live and safe", which "can 'take down' a deadlocked shard and spin up a new shard with a new random committee and a higher liveness threshold", and through which shard messages are finalized `[READ 2021/211, lines 146–171, 222–232]`. Consequence: a ladder of assemblies needs one standing arbiter of absences per scope. In `architectures.md` terms that is B's base or C's parent group. A sampled assembly attests presences.

### 2.6 Graceful degradation

log₂ P[broken] against the true corrupt share, for structures sized near 2⁻⁴⁰ at φ = 0.25 `[RAN §G]`:

| Structure | 0.10 | 0.20 | 0.25 | 0.30 | 0.35 | 0.40 | 0.50 | 0.67 |
|---|---|---|---|---|---|---|---|---|
| flat 1,440, τ = 1/3 | −423 | −106 | −40 | −8 | 0 | 0 | 0 | 0 |
| majority of 7 × 420 (2,940 seats) | −500 | −127 | −49 | −10 | 0 | 0 | 0 | 0 |
| flat 190, τ = 1/2 | −144 | −65 | −43 | −27 | −16 | −8 | −1 | 0 |
| flat 60, τ = 0.8 (quorum 0.9) | −121 | −75 | −61 | −49 | −40 | −32 | −19 | −6 |
| any-trust 26 | −86 | −60 | −52 | −45 | −39 | −34 | −26 | −15 |
| any-trust 69 | −229 | −160 | −138 | −120 | −105 | −91 | −69 | −40 |

Structures whose tolerance sits just above the design point fall off a cliff. High-quorum and any-trust structures bend. Layering by majority does not change the shape; it moves the cliff a little for twice the seats.

---

## 3. Adaptive adversaries

### 3.1 What the bounds allow

Any agreement costs Ω(f²) messages against an adversary that can corrupt a sender and remove its message after seeing it; every subquadratic protocol assumes that away `[READ via limits.md §1, Abraham et al. PODC 2019]`. Three weaker adversaries, and what survives each `[INFERRED from the sources named]`:

| Adversary | What survives | What it needs |
|---|---|---|
| Static, or slower than an assembly's term | any sampled assembly; standing sampled groups (OmniLedger: "mildly adaptive ... on the order of epochs"; RapidChain: "slowly-adaptive") `[READ 2017/406, lines 138–140 of 967; 2018/460, lines 134–135, 475–479 of 2,102]` | terms shorter than the corruption time |
| Adaptive, cannot retract sent messages, parties can erase | roles that **speak once**: selected privately, one message, key erased. Algorand: "users do not keep any private state except for their private keys, which allows Algorand to replace participants immediately after they send a message" `[READ 2017/454, lines 27–30 of 1,669]` | a private lottery; erasure, or bit-specific eligibility: "the committee eligible to vote for b in round r is chosen independently from the committee eligible to vote on 1−b" `[SNIPPET arXiv 1805.03391]` |
| Adaptive with a budget below the product of thresholds, sees the assignment | everyone-seated layered structures (§2.4 item 6); the whole-pool count of an epoch | everyone participates in every decision |
| Adaptive against a small visible body that keeps state | nothing below the cut | — |

So: **every layer that is small must be speak-once, and every layer that keeps state must be large.** In the designs of §5 the slot assemblies, watchers, makers and dealers speak once; the things that persist (the membership ledger, the arbiter of absences, the holders of long-dated shares) sit at pool scale or at the largest threshold available.

### 3.2 The private lottery, post-quantum

The lottery ticket that limits.md §11 and L13 §2.5 derive (a committed per-slot seed hashed with a later beacon; reveal the seed and its Merkle path) is published as the indexed VRF of Esgin et al. `[READ eprint 2022/993, lines 18–40, 226–262, 290–300 of 991]`:

| Scheme | Public key | Proof | Verify | Evaluations | Basis |
|---|---|---|---|---|---|
| iVRF | 32 B | 608 B at N = 2¹⁸ | 0.02 ms | N, fixed at key generation | hash |
| X-VRF | 64 B | 2,720 B | 0.90 ms | 2¹⁸ | hash |
| LB-VRF | 3,320 B | 4,940 B | 1.30 ms | 1 | lattice |
| LaV | 5,810 B | 10,270 B | — | unlimited | lattice |
| SL-VRF | 48 B | 40,000 B | 475 ms | unlimited | LowMC |
| ECVRF (not post-quantum) | 32 B | 80 B | 0.10 ms | unlimited | discrete log |

(Table 1 of that paper.) Its leaf also commits a one-time signing key per round ("x_{i,t} = H(x_{i,t−1}, pk_i)"), and the authenticated version costs about 2.1–2.2 kB per message. Key generation is linear in N: about ten hours on one core for 2²³ rounds. This is the same object as `architectures.md` §5 item 3, "one committed tree per operator per epoch carrying vote keys and release seeds". It should be cited as prior art, and it means the lottery is not an open design problem; the grinding analysis for our beacon is.

Properties that follow from the tree shape `[INFERRED]`:
- **Ordering.** The root must be registered before the beacon it will be hashed with exists, by more than the beacon's predictability window (§7).
- **Bit-specific eligibility without erasure** needs one seed per (slot, step, value). For yes/no votes (notarize or skip) that is two leaves, so the cost is a doubled tree, not a new primitive. For votes on arbitrary digests it does not work; vote on "the proposal of slot s" instead.
- **Retrospective audit.** If the tree is a seed tree, revealing one epoch's subtree root at the epoch's end makes every ticket of that epoch public. Then who was seated and stayed silent is a public fact, which is what a service record (§6) and a liveness margin (§6.4) need, and selective participation becomes visible. A member that fails to reveal is dropped.
- **Public sortition** (committee = a public function of β) needs no ticket at all and lets senders encrypt to seats, at the price of a committee visible from the moment β is known. With β released one slot ahead the exposure is seconds.

A lattice single-secret-leader election exists `[READ eprint 2023/1241, abstract]`; I did not read its sizes.

### 3.3 Hidden holders

A body that must *receive* secrets before it speaks cannot be selected by a ticket only it knows, unless senders can encrypt to an unknown winner. That is YOSO role assignment; its efficient forms are not post-quantum, the nominator form caps at 0.29 corrupt, and committees run to thousands `[READ via L14 §1.2]`. A post-quantum route in principle: seated holders post fresh ML-KEM keys through the anonymity layer (an any-trust shuffle, NR §8.4) with a hash-based proof that some registered ticket wins, about 29–38 kB per seat by L24's membership-proof figure `[INFERRED; the figure is READ via limits.md §6]`. At 800 seats that is 23–30 MB per assembly, affordable per epoch and not per slot. It hides holders from an adaptive corrupter. It does not hide them from themselves, so it does nothing against a member who sells (§3.4).

### 3.4 Bribery after selection

A seated member knows it is seated and can prove it. A contract that pays for a second signature or an early share finds exactly the right sellers, and can be automated with enclaves: a Dark DAO prototype exists whose "main mechanism ... is key encumbrance" `[SNIPPET arXiv 2311.03530]`. NR §7's bound stands: for ciphertexts made of encapsulations to independent keys the briber needs at most one key holder per 1.1 kB. Private selection and speak-once do not help, since the member cooperates. What does `[INFERRED]`:
- **Size of the cut**, which is why the quorum dial matters twice: 103 of 171 for a conflicting certificate, 137 of 171 for a secret keyed to the assembly.
- **Attribution.** A double vote under a one-time key is self-incriminating (limits.md §9), so a bought conflicting certificate convicts its 103 signers. An early share leaves no trace (L19, via limits.md §9); this asymmetry is another reason secrecy belongs at the widest threshold.
- **Something to lose that outlasts the bribe**: vested weight that took a long service record to earn and cannot be transferred (§6.2).
- **The epoch union** for anything that can wait: the briber must then buy a third of the pool.
- Kleros is the cautionary deployed case for small juries with appeal: its designers analysed "p+ε" bribes and ran test attacks on a pilot in 2018 `[SNIPPET cryptoeconomicsystems.pubpub.org]`.

---

## 4. What an assembly's output must be

| Property of the output | What it buys | Without it |
|---|---|---|
| **Individual and attributable** (each seat's own one-time signature, with its ticket) | union counts across assemblies and slots at no loss (§2.2); per-seat evidence; service records | assemblies combine only as opaque bits, at a factor K/m; nobody can be convicted (threshold signatures and MACs convict nobody, limits.md §9) |
| **Bound to one context** (pool, epoch, slot, step, value digest; one-time key per leaf) | a second signature in the same context is evidence by itself | cross-context replay; evidence needs a third object |
| **Self-checking where possible** (a released key that regenerates its public key; a state root with a proof; a dealt seed that regenerates the posted key) | no committee is needed to vouch for it; any single party can reject it; ladders work | the output needs a quorum's word |
| **Carrying its own predecessor** (the certificate or path it extends) | a seat with no state can check it; assemblies can be redrawn every slot | standing witnesses, and a hand-over per epoch (architectures.md §3.3) |

A released key is self-checking and opaque: it shows that the threshold was met, not by whom. Its shares should therefore be individually verifiable and signed, so that the same act is attributable at the share level (L12's fingerprints do this for correctness `[READ via NR §9]`).

**Accountability across layers** `[INFERRED]`:
- A seat answers for its own signature. Evidence is two signatures under one leaf, or a signature on a claim later shown false by a short proof.
- An assembly as such answers for nothing; only seats do. This is the reason to keep votes individual.
- The judge of an assembly is the layer above it in the same pool (the epoch union, or the arbiter), and the judge of a pool is whoever chose to credit it. There is no judge of everything.
- The penalty without stake is loss of vested weight in that pool, publication of the evidence to every pool that shares the identity, and whatever bond or contract the pool's admission rule required (LS-01 §0 item 9).
- No forensic theorem exists for Simplex-family or sampled protocols (limits.md §9). The statement to prove for an epoch union is Casper's, restated for one-time keys: two conflicting finalized checkpoints imply one third of the pool's weight double-signed.

---

## 5. Three designs

Shared base: each pool member registers, per epoch, the root of one hash tree whose leaves hold lottery tickets, one-time vote keys and release seeds. A vote is 1,660 B in the model (952 B one-time signature `[READ via limits.md §9]`, 608 B ticket, 100 B framing, the last a guess). Costs are model output `[RAN costs.out]`; no constant is measured.

For scale: one flat agreement among all n is 1.3·10⁷ messages at n = 10³ and 1.3·10¹³ at 10⁶, with a certificate of 635 kB and 635 MB.

### D1. Witness assembly with watchers (uniqueness and admit-once for strangers)

**What it is.** For each (shard of object ids, slot), a batcher posts a batch of items and the new root. About 40 watcher seats check every item against the previous root (each item carries its predecessor's path, so seats need no state). 171 signer seats sign the root once, speak-once, unless a watcher posts an objection, which is a short proof any signer can check. 137 signatures make the certificate. A stalled batch is an absence and goes to the scope's arbiter (§2.5).

| | value |
|---|---|
| Certificate | 227 kB per batch; per item 114 B of it plus a 352 B path |
| Watcher download | 1.42 MB per batch of 2,000 |
| Total per batch | 57.5 MB, 28.7 kB per item (replication 40) |
| Messages per batch | about 382, at any n |

| n | seats per party per day (one shard) | bytes per party per day | shards if each party sits 1 slot in 100 |
|---|---|---|---|
| 10³ | 18,230 | 4.95 GB | under one |
| 10⁴ | 1,823 | 495 MB | 0.5 |
| 10⁵ | 182 | 49.5 MB | 4.7 (9,500 items/s) |
| 10⁶ | 18 | 4.95 MB | 47 (95,000 items/s) |

**Survives.** A conflicting certificate needs 103 corrupt signer seats: 2⁻⁴⁰ against a pool one-third corrupt, static or erasure-adaptive with private tickets. A wrong root needs all 40 watchers corrupt (2⁻⁶³ at one third, 2⁻⁴⁰ at one half) and the objection to arrive in time (a synchrony window). Does not survive: an adversary that buys 103 identified seats within a slot; more than 20% silent seats (then it stalls, and is safe).

**Failure modes.** The watcher layer is the replication cost, and it is the any-trust layer: if objections can be suppressed for a window, safety falls to the signers' own checking, which they do not do. Stateless checking moves the witness cost to the submitter (640 B per item, a guess). The arbiter is a standing body.

**First test.** A simulator of signers, watchers and a delaying network that measures stall rate against silent share and objection latency against window length; and the counting lemma in Lean, as the per-committee COMMIT lemma of `architectures.md` §5 item 1 with ρ as a parameter. Control: the measured stall rates match `[RAN pool.out §5]` (0.9672 live at 15% silent for 171 at 0.8).

### D2. Strata: slot assemblies in time under an epoch union

**What it is.** One assembly per slot orders (or admits a cut). Two speak-once steps, vote then commit, each by a fresh draw of 171 seats at quorum 0.8, with yes and skip tickets drawn separately. A ticket per epoch assigns each member one step of one slot, so over an epoch every member is seated once (the table below counts n/c slots per epoch; with two steps per slot it is half that) and the epoch's commit votes, counted seat by seat, finalize the epoch's first block when two thirds of the pool's weight stands behind it. Relying parties choose: one slot, K slots, or the epoch.

| n | epoch | per party per day, flooding | per party per day, seated parties and relays only | messages per slot | checkpoint proof: all slot certificates / path in a fan-in-100 tree |
|---|---|---|---|---|---|
| 10³ | 6 s | 49.1 GB | 16.8 GB | 65,000 | 1.33 MB / 455 kB |
| 10⁴ | 58 s | 49.1 GB | 1.68 GB | 65,000 | 13.3 MB / 455 kB |
| 10⁵ | 9.7 min | 49.1 GB | 168 MB | 65,000 | 133 MB / 682 kB |
| 10⁶ | 97 min | 49.1 GB | 16.8 MB | 65,000 | 1.33 GB / 682 kB |

Total votes per slot are 568 kB and the slot certificate 227 kB at every n. With flooding the total is n × 568 kB per slot (568 GB at 10⁶); the per-party figure is flat but large, as in Algorand, where "all other users observe the protocol messages" `[READ 2017/454, lines 62–66]`. The subscribed mode assumes a seat learns its slot from its epoch ticket and listens only then; its topic subscription reveals it to its neighbours, which is an open point.

**Survives.** Per slot: 2⁻⁴⁰ at one third corrupt, erasure-adaptive given private tickets and one-time keys. Depth 2: 2⁻⁸⁰. Epoch: any adversary below one third of pool weight, adaptive with erasures, because nobody speaks twice in an epoch and there is no small body to target; a violation convicts a third of the pool. A bribed slot assembly yields a conflicting slot certificate that dies at the epoch count; the loss is what was accepted on one slot's word inside one epoch.

**Failure modes.**
- The in-slot protocol is not specified. With quorum 0.8 and speak-once steps, a slot where honest seats split between yes and skip reaches neither quorum; a recovery loop in Algorand's style with a coin from the beacon is needed, and its stall rate at 10–15% silent seats is unknown.
- The checkpoint proof for an outsider is the hard object: a list of n/c slot certificates, a path through a tree of attesting bodies (which reintroduces the opaque-combination loss of §2.2 at each level), or a hash-based aggregate of 185–230 KiB `[READ via limits.md §10]`.
- The epoch is n/c slots, 97 minutes at 10⁶ with one assembly per slot. J assemblies per slot (shards) divide it by J.
- Dynamic availability: a pool-wide two-thirds count stalls when a third of the registered weight has left without notice (limits.md §3). The ledger must drop silent members (§6.4).
- OmniLedger's caution applies to any per-epoch redraw of standing groups: Elastico's shards of about 100 at 25% corrupt had "failure probability ... 97% over only 6 epochs" for 16 shards `[READ 2017/406, line 138; my recomputation gives 0.93, RAN check_lit.out]`. Slot assemblies at quorum 0.8 are safe in that regime; they stall instead.

**First test.** (i) State and prove accountable safety of the epoch union for one-time keys. (ii) Simulate the two-step slot with separate yes and skip tickets under 5–20% silent seats and bounded delay to find the stuck-slot rate. Control for (ii): with no delay and no split, the stuck rate equals the binomial figure 1 − 0.9672 at 15%.

### D3. Release across layers: sampled makers, wide holders, sender-chosen policy

**What it is.** NR §8.3's dealer-sampled slot keys, with the holder layer chosen by scale. Per slot, 64 makers (speak-once, private tickets) each generate a stock ML-KEM key from a seed, share the seed to the holders, post the key and erase. A sender picks 28 usable keys and needs 26. At the slot's finality the holders release their shares; each rebuilt seed regenerates its key, so the release checks itself. The hash of the released seeds is the beacon for a later slot (§7). A sender who wants more wraps the result in a policy over other authorities (§1.3): AND a group, AND a second pool's keys, OR a recovery path.

| n | holders = whole pool at 2f+1: total per slot | per party per day | holders = epoch assembly of 800 at 363: total per slot | per party per day |
|---|---|---|---|---|
| 10³ | 12.8 MB | 1.11 GB | 10.2 MB | 885 MB |
| 10⁴ | 128 MB | 1.11 GB | 10.2 MB | 88.5 MB |
| 10⁵ | 1.28 GB | 1.11 GB | 10.2 MB | 8.85 MB |
| 10⁶ | 12.8 GB | 1.11 GB | 10.2 MB | 885 kB |

Ciphertext 30.6 kB at every n. Share size 100 B is a guess carried from NR.

**Survives.** Secrecy is broken by 26 corrupt makers among the sender's 28 (2⁻³⁴ at one third, 2⁻¹⁹ at one half), or by the holders' threshold: 2f+1 of the whole pool, or 363 of 800 seats (2⁻⁴⁰ at one third and only 2⁻¹⁰ at 0.4: this holder body sits on a cliff, §2.6). Makers are erasure-adaptive safe. A visible epoch holder assembly is safe only against an adversary slower than an epoch, and its bribery cut is 363 named seats.

**Failure modes.** Verifiable dealing is open (NR §8.3): a maker whose shared seed does not regenerate its key is caught only at release, and the ciphertexts that used it are lost. The whole-pool holder layer is linear in n per slot; the sampled one is the weakest body in this document. Long-dated secrets need the holders to change: resharing costs about a key generation per change (limits.md §3), and iterated sharing in King–Saia's manner multiplies thresholds down. For those, construction A's per-operator calendars in a sender-chosen policy avoid resharing altogether (`architectures.md` §3.4).

**First test.** Size the proof of correct key generation per maker, or measure the cut-and-choose loss under a third of makers cheating; and bench 64 × 800 share deliveries per second. Control: the ciphertext stays 30.6 kB and per-party bytes do not rise from n = 10⁴ to 10⁵ with sampled holders.

### How they fit

D1 is what a sovereign cell's counterparties use when they share a pool and nothing else. D2 is what a pool runs when its members want one order and a pool-wide finality. D3 is the release layer either can call. D1's arbiter and D2's epoch count are the same standing body seen from two sides. In `architectures.md` terms: D2 can be A's ordering at large n or B's base; D1 is C-mesh's witness sets with the hand-over problem removed by proof-carrying items; D3 is the "dealer-sampled slot keys" row of C's table.

---

## 6. Joining, leaving, and what makes a seat scarce

### 6.1 The rule

- **Join.** Post a registration: an identity key, the root of your first epoch tree, and whatever the pool's admission rule asks. It enters the pool's ledger at the next epoch boundary and is eligible for draws from the first beacon that did not exist when the root was posted. Nobody else does anything. A draw already made is unaffected.
- **Leave.** Stop. With the retrospective audit of §3.2, a member that was seated and silent for d duties, or that fails to open an epoch's tickets, is dropped from the next snapshot. A polite leaver posts a notice and is dropped at once.
- **Weight** is set by the pool's rule from the ledger alone.

Draws are from a snapshot taken before the beacon, so a newcomer cannot aim at a draw: it does not know which draw it will be in, and its presence shifts every assembly's composition by its share of the pool's weight and no more. What a newcomer, or a million of them, can do is raise φ. The whole question is therefore what bounds the share of weight an adversary can hold.

### 6.2 What can stand behind a pool's weight

LS-01 surveys the bases and their deployed record; its conclusion is: "Sortition, subsampling, trusted hardware and reputation are layers, not bases: each needs one of 1 to 7 underneath to supply a weight function" `[READ LS-01 §0 item 8, §8]`. Seen from the sampling side, each base is a different statement of "φ is below the design point", and each fails differently `[INFERRED, with LS-01 for the record of each]`:

| Base | The assumption sampling needs | How it fails | Newcomer's speed |
|---|---|---|---|
| Named list, amended by the incumbents | fewer than φ of the named are corrupt | capture of the list's editor | by decision |
| Chosen notaries, vouching | few attack edges; SybilLimit admits O(log n) Sybils per attack edge `[READ SybilLimit, the comparison table only, from the landscape lane's copy]` | vouch markets; concentration | as fast as it is vouched for, within the voucher's budget |
| One person, one seat | identities cannot be rented or made at scale | identity markets; LS-01 reports both deployed chains shrank to tens of validators | on verification |
| Work or storage | the adversary's share of the resource is below φ | needs a reward stream, historically a native coin (LS-01) | immediate |
| Bond in another asset | as stake; ember's legal question Q4.1 is open | — | immediate |
| **Service record** (below) | the adversary's share of *vested* weight is below φ | the long con; self-dealing if duties are not assigned at random | after T epochs of duties |

**A service record as weight.** No symmetric reputation function is Sybil-proof; flow-based ones anchored at a chosen node can be `[SNIPPET Cheng–Friedman 2005, abstract]`. That result matches ember's stance: reputation is trustworthy from a point of view, not globally. Within one pool, though, the committee machinery supplies something a generic reputation system lacks: duties that are **assigned by the beacon** (a member cannot choose its task or its checker), **attributable** (§4), and **cross-checked by other randomly drawn seats or self-checking**. A record of such duties cannot be manufactured by Sybils vouching for each other. It can be bought by doing the work `[INFERRED]`. Cost of holding a share x of vested weight when honest vested weight is H units, a unit costs o per epoch to run and takes T epochs to vest `[RAN pool.out §2]`:

| x | adversary units / H | sunk cost, T = 30 (units of H·o) | T = 180 | per epoch |
|---|---|---|---|---|
| 0.20 | 0.25 | 7.5 | 45 | 0.25 |
| 1/3 | 0.50 | 15 | 90 | 0.50 |
| 1/2 | 1.00 | 30 | 180 | 1.00 |

This is linear-cost Sybil resistance, like stake, with two differences: the cost is sunk and not withdrawable, and what a caught member loses is the record itself. It is exactly as strong as the honest members' running cost is large, so a pool whose duties are nearly free is nearly free to capture. ReCon is the closest published design (an external reputation ranking as input, committee selection by reputation, ranks updated from the outcomes of committee rounds) `[SNIPPET ReCon, ORBilu abstract]`; I did not read it.

A promotion cap buys time, not safety: if vested weight may grow by at most r per epoch and every promoted unit is the adversary's, reaching one third from zero takes 41 epochs at r = 1%, 81 at 0.5% `[RAN pool.out §1]`.

### 6.3 How fast a newcomer can contribute without being able to swamp a draw

Three strata, by what the job tolerates `[INFERRED; numbers RAN]`:

1. **Open, from the first epoch: jobs where one honest participant suffices.** Watching and objecting (D1), re-executing, sampling availability, relaying, holding extra copies, adding a hop to a mix chain. More participants can only help these, so they need no Sybil bound for safety, only a per-identity limit on objections so that a flood cannot spend the larger bodies' time, and veteran seats that are not diluted (draw the 26–40 from veterans and admit anyone else in addition). This is where the any-trust sizes of §2.1 turn into openness.
2. **Probation: a quota of voting seats.** Reserve a share w of each assembly's seats for the probation stratum and treat those seats as corrupt in the analysis. A flood then changes nothing about any draw:

| veterans' φ_v | rule | w = 0 | 0.02 | 0.05 | 0.10 | 0.15 |
|---|---|---|---|---|---|---|
| 0.20, τ = 1/2 | quota | 113 | 121 | 141 | 187 | 255 |
| 0.20, τ = 1/2 | one mixed pool with newcomer share w | 113 | 131 | 161 | 235 | 363 |
| 0.20, τ = 1/3 | quota | 514 | 646 | 968 | 2,692 | 38,761 |
| 0.10, τ = 1/3 | quota | 127 | 142 | 178 | 272 | 508 |

(Seats for 2⁻⁴⁰, `[RAN amplify.out §J]`.) At quorum 0.8 with veterans 20% corrupt, a 171-seat assembly with a 10% quota is bad with probability 2⁻⁷³ whatever the number of newcomers; in one mixed pool the same assembly is at 2⁻¹² when newcomers number half the veterans and 2⁻¹ when they equal them `[RAN pool.out §4]`. The quota is affordable only with a high quorum or a clean veteran stratum; at τ = 1/3 and φ_v = 0.20 it is not.
3. **Vested.** After S verified duties over at least T epochs a member's weight counts in the veteran stratum.

Speed for an honest newcomer: useful in stratum 1 at the next beacon; in stratum 2 it is seated at a rate w·c/N_new per slot, so 50 duties take 0.3 days when 10⁴ are in probation and 34 days when 10⁶ are (c = 171, w = 0.10, 1 s slots) `[RAN pool.out §3]`. A flood does slow honest newcomers. That is the residual attack, and a small registration cost or a vouch is the standard answer.

RapidChain handles the same problem for standing committees with a bounded cuckoo rule (a newcomer is placed in a random committee and "a constant number of members" are evicted to random others) and admits newcomers by a puzzle on the epoch randomness `[READ 2018/460, lines 1003–1008, 1046–1056]`. Per-slot redraws make the cuckoo rule unnecessary: every member is moved every slot.

### 6.4 Leaving

Silent leavers eat the liveness margin directly `[RAN pool.out §5]`: 171 seats at quorum 0.8 reach quorum with probability 1.00 at 10% silent, 0.97 at 15%, 0.53 at 20%; 56 at 0.9 with 0.94 at 5% and 0.51 at 10%. No layer can both tolerate silent leaving and produce evidence (limits.md §3). The division of labour that follows: slot assemblies stall safely and are redrawn; the ledger prunes on the audit; the epoch count is taken over members that opened their tickets in the last few epochs. A pool that loses a third of its counted weight inside one pruning period halts its epoch finality and keeps its slot finality.

### 6.5 What this buys toward permissionlessness, and what it does not

It buys: no gatekeeper for the open stratum; no reconfiguration on join; a cost of membership that falls with n; a bounded, stated effect of newcomers on every draw; several Sybil bases side by side, with relying parties choosing among them; a way for a pool that begins as a named list (LS-01's option 1) to open by adding strata without changing its protocol. It does not buy: Sybil resistance from nothing (Douceur stands, limits.md §3); protection for anyone who credits a pool whose base has failed; anything for secrecy beyond the cut.

---

## 7. Composition with the release primitives and the beacon

- **Shares on votes.** L19's five conditions (limits.md §8) are per committee: the share rides on a vote an honest validator sends for one binding only, and the release threshold equals the finalization quorum. For a slot assembly at quorum ρ this means a key held ρ-of-c by that assembly's seats, which have to exist as holders before the slot: the role-assignment problem of §3.3. So in D2 the slot assembly's votes carry **attestation only**, and release is D3's: holders release on seeing the slot certificate (release after local decision, L19's condition 5). The epoch union can carry shares in the original sense, since its "committee" is the pool. `[INFERRED]`
- **Dealer-sampled keys** are the release primitive that matches sampling: makers are any-trust and speak once, liveness is decoupled from them, ciphertext is flat in n (D3).
- **Construction A** composes with everything as the leaf of a policy, and is the only release primitive that survives rotation without resharing; per-seat keying of an assembly costs 1,136 B per seat (§1.3).
- **The beacon.** L13 §2.5: a released jointly held key is unique and unpredictable below threshold, and f+1 colluders "can predict it but not bias it" `[READ L13 §2.5, lines 281–310]`. In D3 the slot's beacon value is the hash of the seeds of all makers whose dealings were acknowledged by the cutoff. A maker decides whether to deal before any seed is visible, and a withheld share cannot change a seed that is already shared, so there is no last revealer; the proposer who fixes the cutoff can include or exclude its own makers' dealings, which does not help while one included honest maker's seed is hidden. This is the shape of the secret-sharing beacons (OmniLedger uses RandHound for exactly this purpose `[READ 2017/406, lines 47–50, 84–94]`), with reconstruction as the check. `[INFERRED; not written as a game]`
- **The loop and its exposure.** β_s draws the tickets of slot s+L. A holder body that reaches its threshold in corrupt seats can predict β early and therefore knows the assemblies of the next L slots early: private lottery degrades to public for that window, and nothing else breaks. Tree roots must be registered more than L slots before the beacons they meet. Sui's third halt in May 2026 was a key generation that disabled itself (limits.md §11): a slot with too few acknowledged dealings must fall back to the previous beacon hashed forward, never block.
- **Election of secrets.** King–Saia's principle fits D3 directly: no person is elected to make the beacon; 64 dealt seeds are, and each is held at the widest threshold available.

---

## 8. Literature, and what failed in practice

| System or paper | Committee idea | Size and model | What happened, or what to take |
|---|---|---|---|
| Algorand `[READ 2017/454, lines 20–75, 1255–1330 of 1,669]` | private VRF sortition per step; replace participants after one message | 2,000 seats per step at 80% honest, threshold 0.685, failure 5·10⁻⁹; 10,000 for the final step at 0.74 | the working example of speak-once. Stake-weighted; every user hears every vote |
| Elastico, via OmniLedger `[READ 2017/406, lines 138–140]` | proof-of-work identities into shards of about 100 | 25% corrupt | "97% over only 6 epochs"; shard selection "not strongly bias-resistant, as miners can selectively discard PoWs" |
| OmniLedger `[READ 2017/406, grep hits, about 70 of 967 lines]` | beacon-assigned shards, gradual swap | 600 per shard at 25% for 10⁻⁶; adversary adaptive only "on the order of epochs" | swap at most a third per epoch to keep shards live |
| RapidChain `[READ 2018/460, lines 556–625, 1000–1075 of 2,102]` | reference committee; one-half resilient shards with synchrony inside; bounded cuckoo rule | 250 per shard at n = 4,000, total one third, 6·10⁻⁷ per epoch | bootstraps its first committee by an election network of sampler graphs (group size 828 for 2⁻²⁶ at 4,000 nodes): the King–Saia tree, used once |
| GearBox `[READ 2021/211, lines 1–240, 1086–1135 of 2,408]` | safety-liveness dichotomy; gears; a control chain | 35 to 1,713 at 30% corrupt, 60 bits | the quorum dial; and that the ladder needs a body that is always live and safe |
| ELVES `[READ 2024/961, about 170 of 1,249 lines]` | backer, small audit committee, tranches on no-show, escalation to all | tens in expectation; at most 466 at 2⁻⁶⁰ | deployed on Polkadot and Kusama. Its small sizes rest on a rational adversary and "100% slashing"; without stake the first layer must be sized for 2⁻⁴⁰ by itself |
| Avalanche `[READ arXiv 1906.08936, lines 380–392 and parameter lines, of 1,391]` | each node polls k = 10–20 random peers repeatedly and decides after β consecutive agreeing polls | liveness in O(log n) rounds "if the adversary is at most O(√n)" | depth in time at every node. An analysis five years later found "a vulnerability that affects the liveness of the protocol" `[READ arXiv 2210.03423, lines 17–31 of 1,308]` |
| Stellar `[READ arXiv 1904.13302, lines 1–40 of 622]` | each node chooses its slices | — | two nodes of one organisation could halt everyone (2019) |
| Ethereum `[SNIPPET eth2book.info]` | slot committees inside an epoch; two-thirds count over the epoch | committee floor 111–128 | the epoch union, in production. Execution sharding by committees was not shipped `[RECALLED]` |
| King–Saia `[READ arXiv 1002.4561, lines 75–262 of 923]` | tree of committees electing secret-shared arrays | Õ(√n) bits per processor, adaptive, one third minus ε, synchronous | elect secrets; importance-proportional dispersion |
| Boyle–Cohen–Goel `[READ via limits.md §1]` | tree of polylog committees, succinct certificates | polylog per party, static | the root needs two thirds honest; the one-round boost needs a PKI |
| YOSO, role assignment `[READ via L14 §1.2]` | hidden speak-once roles that can receive | committees in the thousands; nominator form below 0.29 | no post-quantum efficient form |
| iVRF `[READ 2022/993, about 90 of 991 lines]` | hash-only indexed lottery with per-round keys | 608 B proof | our ticket, already published |
| Kleros `[SNIPPET]` | juries with appeal to larger juries | 3, 7, 15, … `[RECALLED]` | bribery analyses and test attacks on the pilot |
| Dark DAO `[SNIPPET arXiv 2311.03530]` | — | — | bribery of key holders can be automated with enclaves |
| Hierarchical and compartmented secret sharing `[RECALLED: Simmons, Brickell, Tassa]` | thresholds over groups of holders | — | the access structure for "t of each of K committees"; L13's linear sharing covers it. Not read |

Common threads in the failures `[INFERRED]`: committees sized for the symmetric one-third rule were either too small to be safe (Elastico) or too large to be cheap (thousands); biasable randomness; chosen trust that concentrated; small bodies whose security was really the collateral behind them; and analyses that lagged deployment by years.

---

## 9. The brain, taken seriously

`[INFERRED throughout; neuroscience from memory, used for shapes and not as evidence.]`

What carries over:
- **Reliable function from unreliable units by redundancy with random wiring.** Von Neumann's multiplexing restores a bundle of lines by majority organs fed through a random permutation, and the error falls exponentially in bundle size once the per-unit error is under a threshold `[RECALLED: von Neumann 1956]`. That is §2.1, and the random permutation is the beacon.
- **Populations vote; no assembly of assemblies is needed for accuracy.** A population code pools individual units. §2.2 says the same: count seats, not committees.
- **Layers exist for other reasons**: locality of wiring, different jobs at different sizes, time (evidence accumulates until a bound is reached, which is confirmation depth), and escalation (only what was not predicted is sent up, which is the ladder of §2.4).
- **Thresholds are asymmetric.** Acting wrongly and failing to act are priced differently and set by different circuits. The quorum dial is that asymmetry.
- **New units earn their place.** New neurons that are not recruited into activity do not persist `[RECALLED]`; weight that follows verified use is the service record.
- **Cost follows activity**, and the duty cycle falls with size.

Where it breaks:
- **Bribery after the fact.** A neuron cannot be paid to misfire once it knows it is in the assembly that matters. Every seat can. Selection that is private until the seat speaks answers corruption and does not answer a willing seller (§3.4).
- **Shared fate.** Neurons share one genome and one body. Staking tried to manufacture that with a token. Without it the common interest is each member's own record in each pool, which is weaker and local.
- **Faults are correlated and chosen.** Noise is independent; an adversary puts its corruptions where they count. Random assignment restores independence only against one who must commit first (§2.3).
- **No brain has to convince an outsider.** A brain acts on its own conclusion. A chain's product is a certificate someone else checks, and that is where the cost in this document sits: 227 kB per assembly.
- **The brain tolerates being occasionally wrong.** Its error rates are nowhere near 2⁻⁴⁰. A design that accepted 2⁻²⁰ per decision with accountability afterwards would be twice as small everywhere (§2.1); whether any function can accept that is ember's call (questions.md Q1).

---

## 10. Failure modes and first tests, in one place

| Claim in this file | How it could be wrong | First test |
|---|---|---|
| Union count is optimal; opaque combination loses K/m | my comparison holds safety and liveness to one threshold each; a cleverer combiner might use the dichotomy per layer | search small cases exhaustively: all monotone combiners over 3–5 committees of 7–15 seats, exact tails |
| Quorum 0.8 at 171 seats is the working point | the real silent share exceeds 15%; or the in-slot protocol cannot keep honest seats from splitting | D2's simulation; a measured silent-seat rate from any live network |
| A stall cannot be certified by a later body without synchrony | I argued one shape (hear from enough of the old seats); there may be another | write it as an impossibility for two bodies with thresholds (q₀, q₁) in the partially synchronous model, or find the protocol |
| The hash ticket is enough | grinding through registration timing; a beacon predictable for longer than L | a game for the ticket with our beacon; count the adversary's choices per registration |
| Bit-specific eligibility by two leaves replaces erasure | an adaptive corrupter learns the unused leaf | check against Abraham et al.'s proof, which I know only from a snippet |
| Beacon-assigned, cross-checked duties cannot be self-dealt | checkers drawn from a pool the adversary already holds a share of will pass its work with that probability | model a duty with R checkers and compute the record an adversary at share x accrues per epoch |
| The quota bounds newcomers' effect | probation members graduate; a patient adversary enters the veteran stratum at the promotion rate | pool.py extended to a full simulation with honest arrivals and an adversary that optimises its timing |
| D3's beacon has no last revealer | the proposer's choice of cutoff, combined with predicting β from a bad holder body | write the game |
| Costs | every constant in costs.py except the 952 B signature and the 608 B ticket is a guess | run D1's signing path on real hosts with stubbed one-time signatures |

---

## 11. For the sibling lanes

- **limits.md §11, last row, and architectures.md §3.8** call the lottery ticket unbuilt and open. It is published as iVRF (eprint 2022/993): 608 B proofs, hash-only, with per-round signing keys in the same tree. The open part is the grinding analysis against our beacon.
- **limits.md §4 and architectures.md §3.3** size assemblies by the symmetric one-third rule (120 at 10%, 504 at 20%). With the quorum dial the uniqueness job needs 56–171 seats against a pool one-third corrupt, and stalls, not forks, when more than 10–20% are silent. C-mesh's statement that it "needs ... a small corruption fraction" should become "needs a small *silent* fraction".
- **architectures.md §3.5**, "recursion does not rescue a population that is a quarter corrupt": agreed and sharpened in §2.2–2.3 here. Counting seats rescues it; recursion over opaque outputs makes it worse.
- **architectures.md §3.3**, epoch hand-over of witness sets: unnecessary if items carry their predecessor's path and assemblies are redrawn per slot against a shard root (D1). The cost moves to the submitter and to 40 watchers.
- **variables.md K1 / R4**: "pool" should be a first-class, plural object with its own weight rule, and a relying party's policy should name pools. That removes the need to choose one Sybil base for pqois.
- **LS-01 §8**: add iVRF to the post-quantum cost list; add the quota rule as the way a named set can open without changing protocol.
- **A new absence row for limits.md §2**: a later sampled body cannot certify that an earlier one decided nothing (§2.5 here).

---

## 12. What I read and what I did not

**Read in this lane** (lines of extracted text).
- This project: negatives-revisited report, 406 of 406; L14 report, lines 1–200 of 469; L13 report §1 and §2.5, about 95 of 417; `limits.md`, 237 of 243 (the version current when I started, plus the changed rows); `architectures.md`, lines 1–18, 88–106, 176–329 of 329; `questions.md`, lines 1–82, 175–188 of 188; LS-01, lines 1–60 and §8 of 921; prior-art `report.md`, headings and grep hits only.
- breadstuffs: `cell/src/cell.rs` lines 8–30, 360–380 of 1,560; `plans/privacy-governance-fluidity.md` lines 120–166, 212–252 of 329; `plans/honey-i-need-to-shrink-the-kids.md` 162 of 162.
- Papers: Algorand 2017/454, about 140 of 1,669; OmniLedger 2017/406, about 70 of 967 (grep hits); RapidChain 2018/460, about 150 of 2,102; GearBox 2021/211, about 310 of 2,408; ELVES 2024/961, about 170 of 1,249; iVRF 2022/993, about 90 of 991; King–Saia arXiv 1002.4561, lines 75–262 of 923; Avalanche arXiv 1906.08936, about 35 of 1,391; Amores-Sesar–Cachin–Tedeschi arXiv 2210.03423, 45 of 1,308; Kim–Kwon–Kim arXiv 1904.13302, 40 of 622; abstracts of 2023/1241 and 2022/104; one table row of SybilLimit.

**Not read.** YOSO and Benhamouda et al. (through L14); Boyle–Cohen–Goel, Abraham et al., Avarikioti et al. and the 2025 repair of the committee tree (through limits.md); Elastico itself; Dfinity; Free2Shard; compact certificates (2020/1568, extracted, unread); LB-VRF, LaV and X-VRF (sizes from iVRF's table); the 2026 hash VRF LS-01 cites (2026/052); ReCon, RepuCoin; Cheng–Friedman beyond its abstract; SybilGuard, SybilLimit and Awerbuch–Scheideler beyond what RapidChain says of the cuckoo rule; Ford and the proof-of-personhood surveys (LS-01 covers them); Kleros's and Dark DAO's papers; von Neumann, Ben-Or–Linial, Simmons, Brickell, Tassa (memory only); NEAR's stateless validation (the deployed relative of D1's proof-carrying items, known to me from memory only); `../landscape/10-scale-free.md` (1,075 lines, appeared while I was writing; not opened).

**Not done.** No proof. No protocol specified to the level of messages; D2's in-slot protocol in particular is a shape. No simulation with a network. Tails are exact for the binomial model and say nothing about a model in which seats are correlated. The semantic-scholar connector failed to connect in this session; searches went through Kagi (six queries).

## Files

- This file: `~/dev/pqois/docs/design/committees.md`
- Scripts and outputs, durable copy: `~/dev/pqois/docs/design/scripts/committees/` (`tail.py` library; `check_lit.py` reproduces published sizes; `amplify.py` §A–L; `policy.py`; `pool.py`; `costs.py`; each with its `.out`)
- Scratch: `<scratch>` (`scripts/`, `txt/` extracted papers, `search/` Kagi results)
- Added to `~/paperbin/`, each with a `pdftotext -layout` `.txt`, copied from the ePrint mirror: 2022/993 (iVRF), 2021/211 (GearBox), 2024/961 (ELVES), 2017/454 (Algorand), 2017/406 (OmniLedger), 2018/460 (RapidChain). File names begin with the year and first authors and end with the ePrint number. `WANTED.md`: nothing added; every ePrint paper I needed was in the mirror.
- Sibling downloads I read from, unchanged: `<scratch>` and `<scratch>`
