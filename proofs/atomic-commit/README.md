# Atomic commit across instances: roster changes, evidence and agreement in Isabelle/HOL

The part of *Atomic commit across BFT instances* that follows an instance across changes of its roster, with the evidence and
agreement results that rest on it. Isabelle2026, plain HOL with `HOL-Library.Sublist`. `papers/atomic-commit/MECHANIZED.md`
has the table that matches the statements of the paper with the theorems here.

Build:

    isabelle build -d . Atomic_Commit_Rosters Atomic_Commit_Confirmed Atomic_Commit_Erased

| Theory | Content |
|---|---|
| `Outcomes`, `Tradeoff` | instances as deterministic machines, executions, the properties NT, V, AG, IT; Theorem 11 |
| `View_Protocol`, `View_Termination` | the protocol with views; Theorem 12: agreement, validity, non-triviality, termination, every point attained |
| `Instances` | rosters with their numbers, entries, certificates, digests, (F1) to (F4), (V1); executions in which the corrupt set of each epoch grows; Lemmas 1, 2, 20 |
| `Fence` | true entries, timely certificates, steady instances; the walk and (V2); Proposition 22, its weakest form and the sufficient condition after it |
| `Evidence` | two walks from one anchor; the judge; evidence across rosters for any pair of statements that leave records or are separated by a height |
| `Lane_Machine` | the state machine of Table 1 with the exit, the dictionaries and the dropping of refusals; every contradictory pair, from every inherited state |
| `Agreement` | many instances; (S1), (S2); Theorem 3, Corollary 4, Theorem 6, Lemma 24, Theorem 10(iii), and Lemma 24 for the pairs of a participant |
| `Exit` | Theorem 25(a) and (b) |
| `Rules` | Theorem 10(ii), the fail on a free object, stale records, refusals |
| `Leave` | Theorem 10(i); what one participant accepted can be shown to another; Theorem 25(d) for arbiters that are followed safely |
| `Exit_Blocked` | the run in which Theorem 25(d) fails for an arbiter that forks at its hand-off |
| `Commit_Blocked` | the run in which Theorem 7 fails for a participant that forks at its hand-off |
| `Dictionaries` | the dictionary placed by its keys and the tree of blocks, under inherited roots |
| `Thresholds` | the two conditions on a threshold, each necessary and sufficient; the count of Theorem 13(b) |
| `Countermodels` | runs in which one repaired rule is missing and the conclusion fails; Proposition 22's hypotheses met across a hand-off |
| `Sales` | Theorem 13(b) for lanes |
| `Witness`, `Handoff_Witness` | a lane that commits, without and with hand-offs: every assumption of the locale `lanes` and of the lane theorems holds |

The session `Atomic_Commit_Confirmed` (directory `confirmed`) has the same protocol with one more step: a participant certifies that it has verified all lock receipts, and the first
arbiter commits on these confirmations. It builds on `Instances`, `Fence`, `Evidence` and `Thresholds` of the first session.

| Theory | Content |
|---|---|
| `Confirm_Machine`, `Confirm_Rules` | the state machine with `Confirm`; contradictory pairs; the life of a confirmation; one object, stale records, refusals |
| `Confirm_Agreement`, `Confirm_Sales` | Theorem 3, Corollary 4, Theorem 6, Lemma 24, Theorem 10(iii), Theorem 13(b) |
| `Confirm_Exit`, `Confirm_Leave` | Theorem 25; Theorem 10(i); what one participant accepted can be shown to another |
| `Confirm_Termination` | live instances; termination of a safe participant whatever the other participants do; joint custody; arbiters that answer without being safe; non-triviality |
| `Confirm_Needed` | the model of `Tradeoff` with handovers: every protocol with these properties needs such a step |
| `Fork_Blocks` | the same model: if one safe arbiter suffices for agreement, an arbiter with two branches after a handover can block, whatever the protocol |
| `Fork_Before_Confirm`, `Fork_After_Confirm`, `Fork_At_Arbiter` | the runs of `Commit_Blocked` and `Exit_Blocked` under these rules |
| `All_Safe_Commit` | a run in which everybody is safe and both participants commit |

The session `Atomic_Commit_Erased` (directory `erased`) is about instances whose validators erase the keys of an epoch before they sign its handover. `papers/atomic-commit/ERASURE.md` explains it.

| Theory | Content |
|---|---|
| `Closed_Epochs` (in `confirmed`) | the erasure hypothesis; the count for which an epoch is closed; covered certificates; convictions |
| `Sealed` | (S1) and erasure in place of (S2); one face, or a conviction |
| `Convictions` | unsigned receipts of convicted arbiters: agreement, validity, termination |
| `Unsafe_First_Arbiter` | a run with a handover, late corruption and a convicted arbiter; the instance of the locales |
| `Blocked_And_Erasing` | the runs of `Commit_Blocked` and `Exit_Blocked` satisfy the erasure hypothesis |

## What is modelled

- A digest fixes a chain of blocks and a state (locale `machine`, assumption `collision_free`). An unsafe roster may sign any digest,
  with any blocks and any claimed state. A height is a position in the chain.
- Signatures: `sent X t e m` is what member `m` has signed for epoch `e` of instance `X` by time `t`. A certificate exists at time `t` when its
  named signers have signed. Nobody else can make it.
- Honest: for a member outside `corrupt X t e` everything it signed in the epoch obeys (F1) to (F4). A member that loses its record is not honest here.
- The corrupt set is per instance, epoch and time, and only grows. Keys of a retired roster can be corrupted later.
- A request carries certificates or paths as data. The state machine checks everything about them but the signatures. That the signatures
  exist is what an honest member checks before it signs (`honest_checks`).
- A verifier is an instance: its dictionary of successors is part of its state, and it records and accepts by executing requests.

## What is not modelled

Relays and time bounds of the chain protocol (`Confirm_Termination` has liveness without a clock); the encoding inside the lane's machine (records are functions of the key, and a path is the fact it proves;
`Dictionaries` proves this of the encoding, and no theorem joins the two); owners' requests as such; sealed payloads; joint holding.
