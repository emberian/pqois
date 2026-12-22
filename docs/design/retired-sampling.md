# Retiring the sampled-committee material

2026-12-21. ember's standard is classical: each agreeing set tolerates f < n/3 Byzantine members with crash faults on top, every member counted, nothing sampled. `committees.md`, parts of `thresholds-and-overlap.md`, and architecture C-mesh in `architectures.md` were built on assemblies drawn by lot from a pool. This note says what of that is withdrawn as design, what is kept, and where the kept parts now live. The files themselves are left as written, with a pointer to this note at the top, so the reasoning stays readable.

The replacement is `architecture-v2.md`: scale by composing many classical instances with signer-naming certificates, not by sampling.

## Withdrawn

These are no longer proposals for pqois. They stay in the files as a record of what was explored.

| Material | Where | Why it goes |
|---|---|---|
| Speak-once assemblies of about 171 seats per slot at quorum 0.8, safe to 2⁻⁴⁰ against a pool one-third corrupt; the "best design in five sentences" | `committees.md` §0, §2.1–2.2, §5 D1 | a probabilistic authority; the guarantee is a binomial tail, not f < n/3 of a set |
| Slot assemblies whose epoch union counts as a vote of the whole pool | `committees.md` §2.4 item 3, §5 D2 | rests on the sampled slot assemblies above |
| Sampled makers with wide holders for release (dealer-sampled slot keys, 26 of 28 keys) | `committees.md` §5 D3; `thresholds-and-overlap.md` §1.4 row "dealer-sampled slot keys" | a sampled any-trust secret; the pqtr prototype (`research/sampled-dealing`) is no longer a pqois option |
| The post-quantum private lottery and hidden holders | `committees.md` §3.2–3.3 | only needed to protect sampled seats from an adaptive adversary |
| Probation strata with seat quotas in a draw | `committees.md` §6.3 | a property of draws; the membership question moves to `open-problems.md` §B |
| The "Assembly" constructor among authorities | `committees.md` §1.2–1.3; `participant-trust.md` §1.2 row "sampled assembly" | sampled; an authority in v2 is an individual, a chosen set, a classical instance or an institution |
| Sampled holder bodies at a dialled threshold | `thresholds-and-overlap.md` §1.3 | sampled |
| Gears under a standing arbiter (seats per slot that grow on a stall) | `thresholds-and-overlap.md` §2.5 | sampled seats |
| Several seats per member as a sampler against a seating-aware adversary | `thresholds-and-overlap.md` §3.3, §3.5–3.6 | a property of random seating |
| Folding shard digests into the votes of sampled signers; random seat counts | `thresholds-and-overlap.md` §4.1–4.3, §4.5, §5 | designed for D1's sampled signers |
| C-mesh: witnesses drawn from the population by a beacon | `architectures.md` §3.3; spine item 5 of §3.1 | sampled witnesses |
| Any-trust chains of 26–69 sampled hops for anonymity | `architectures.md` §3.4; `variables.md` H9 | the hop set is sampled; `open-problems.md` §C.4 item 2 keeps the shape with hops that are classical instances chosen by the sender |
| Sampled custodians and watchers (26 for one honest at one third corrupt) | `participant-trust.md` §4.4 V3, §4.8; `limits.md` §4–5 rows quoting 26 | the count is a sampling tail; custodians and watchers are chosen by the holder |
| Option (i) of Q1 ("an assembly of 100 drawn by lot") as a candidate | `questions.md` Q1 | answered: refused |

## Kept

These results do not depend on sampling and are used by v2 or by the open problems.

| Result | Where | Where it is used now |
|---|---|---|
| Stacking committees of committees does not amplify; a worst-case adversary needs only the product of the layers' thresholds | `committees.md` §0 item 2, §2.2–2.3 | a negative worth keeping: composition in v2 is by certificates over full quorums, not by voting among sub-committees |
| Secrecy cannot be escalated: a secret is as safe as the first body that can open it | `committees.md` §2.5 | the sender's sealing policy (v2 §2.5) |
| A later body cannot certify an earlier one's stall; every scope needs one standing arbiter of absences | `committees.md` §2.5 | the arbiter lane (v2 §2.4); `open-problems.md` §A.2 |
| What an authority's output must be: individual, attributable, bound to one context, self-checking where possible, carrying its predecessor | `committees.md` §4 | instance certificates and the ratify step (v2 §2.1) |
| Layers pay for superlinear inner work, for checkable claims (one honest checker suffices), and for AND across differently based pools | `committees.md` §2.4 items 1, 4, 5 | item 4 with chosen checkers; item 5 as `open-problems.md` §B.4 "AND over different bases" |
| What can stand behind a pool's weight | `committees.md` §6.2 | `open-problems.md` §B.4–B.5 |
| p + s = n − 1 for one body; principals versus custodians; the conditioned fallback | `thresholds-and-overlap.md` §0 items 1, 2, 4; §1.1–1.2; §2.2 | sealing policies with a clock or stall atom (v2 §2.5, `timed-release.md`) |
| The liveness ledger, rows that are not sampled (dial, conditioned fallback, sender-named fallback, holder-chosen backup, timed escrow and pads, retry in place without private inputs, refresh, deposits in another asset, sender opens) | `thresholds-and-overlap.md` §2.1, §2.3–2.4, §2.6–2.7 | unchanged |
| Intersection is the wrong tool at scale (Malkhi–Reiter–Wool); overlap multiplies a corrupt member's reach | `thresholds-and-overlap.md` §3.2, §3.4 | negatives kept |
| Attesting that a digest is the unique one for its tag costs 32 bytes per tag in a vote, so one vote can attest many lanes | `thresholds-and-overlap.md` §4.2 | an arbiter instance serving many lanes per block (v2 §2.3) |
| Two rules for one tag are mutually safe only if the later one requires a quota of the earlier one's signers | `thresholds-and-overlap.md` §4.4 | dispute paths and endorsement chains (`open-problems.md` §A.4 item 2) |
| The quorum dial (safe below 2ρ − 1 corrupt, live with at most 1 − ρ silent) | `committees.md` §0 item 3 | in classical form: n ≥ 3f + 2c + 1, q = n − f − c (v2 §2.1) |

The scripts under `scripts/committees/` and `scripts/overlap/` stay in the repository as the record of these computations.

## What this changes elsewhere

- `questions.md`: an update section is appended (Q1, Q3, Q4, Q9, Q10, Q14 and new questions Q24–Q28).
- `variables.md`: not edited. Read its sampling options as withdrawn per the table above: K1 (d) and (e), H2 "dealer-sampled slot keys", H3's "any-trust over a sample", H9's "any-trust chain of 26–69 hops", X4 (b), X5 (c) where it means sampled holders, K10 (b) and O5 (c) only where the soft state would feed a decision. R1's note that (a)–(d) "admit sampling" no longer opens anything.
- `participant-trust.md`: not edited. Its continuum loses the sampled-assembly row; its "26 sampled" custodians become chosen custodians.
