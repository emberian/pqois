# Deposit description

**Title.** Who Must Be Safe for an Atomic Step?
**Subtitle.** Positives and negatives under proof-checked ledgers, closed-epoch handovers, and cross-authority atomic commit
**Author.** Ember Arlynx
**Series and version.** Draft: Release 1 (v0.1.0), 23 December 2026
**Type.** Preprint, with a companion archive

## Abstract

When state transitions, user signatures, conservation laws, circuit upgrades, and foreign-chain finality receipts are checked by recursive zero-knowledge proofs, a ledger ceases to require validators for execution validity. What no mathematical proof over a local witness can establish is a negative about the world---that no conflicting history was certified elsewhere, that nothing arrived before a deadline, or that a retired roster signed nothing after handing over---or a promise to hold data or release threshold keys. Subtracting existential proofs leaves a four-operation witness authority (seal, cut and custody, lane, release) whose common hot path is single-writer consistent broadcast. We implement its signing layer with position-bound one-time hash votes in a puncturable tree written to durable storage before transmission (Rule P), converting lost vote records from Byzantine equivocation into crash faults (n >= 3f + 2c + 1), cutting steady-state inbound slot traffic to 44.4 kB at n = 31 (42% of MAC-core + ML-DSA), and pairing with sparse per-epoch ML-DSA-65 cut keys aggregated across 100 instances into one 111.6 kB transparent lattice proof. Across independent authorities whose validator sets change, we present an arbiter-chain atomic commit protocol with 1-safe-arbiter agreement, a 9-case non-re-executing cross-epoch auditor, and tight (m, l, s) safety-liveness bounds (l > m/2, s >= 2(m-l)+1). Finally, we prove that erasing epoch keys before signing a handover closes the epoch whenever b <= kappa + q - n - 1, discharging retired-set safety assumptions and allowing self-convicted arbiters to count for both outcomes (Rule W) so handover forks never block termination. Single- and multi-epoch accountability, closed epochs, arbiter-chain atomic commit, confirmation necessity, handover-fork blocking without erasure, convicted-arbiter termination, key-addressed dictionaries, and the (m, l, s) trade-off are machine-checked in Isabelle/HOL across three sessions (Atomic_Commit_Rosters, Atomic_Commit_Confirmed, Atomic_Commit_Erased); real-time latency formulas and cryptographic hash/lattice reductions are unmechanized arguments. A Rust implementation of the witness authority, the handover verifier, the commit protocol and the auditor accompanies the proofs; it is tested against the rules and is not verified against the Isabelle model.

## Keywords

atomic commit; Byzantine fault tolerance; proof-checked ledgers; accountability; validator-set changes; closed epochs; one-time signatures; puncturable trees; light clients; safety and liveness lower bounds; Isabelle/HOL; model checking

## Companion papers cited

- When May a Validator Release Its Share? Threshold key release on the outcome of BFT consensus (doi:10.5281/zenodo.25568603)
- Threshold Release Without a Ceremony: Committed ML-KEM key schedules, and their secrecy when corruption follows the ciphertext (doi:10.5281/zenodo.25568605)
- Shuffling Shamir Shares with Public Matchings: A switching network with a proved mixing bound and optimistic reconstruction (doi:10.5281/zenodo.25568669)

## Licence

Text: Creative Commons Attribution 4.0, as in the record of the earlier preprint (doi:10.5281/zenodo.25318967). The PDF prints no licence line. Software in the archive: GNU General Public License, version 3 (`pqois/LICENSE`).

## Contents of the archive

- `paper/`: the LaTeX source, TikZ figures, bibliography, and compiled `main.pdf`
- `isabelle/`: the Isabelle2026 theories of `Atomic_Commit_Rosters`, `Atomic_Commit_Confirmed`, and `Atomic_Commit_Erased` (`Sealed.thy`, `Convictions.thy`, `Unsafe_First_Arbiter.thy`, `Blocked_And_Erasing.thy`), the session `ROOT` file, and build records
- `pqois/`: the explicit-state Python transition-system checker, handover-erasure and `Rule W` convicted-arbiter scripts (`erasure.py`, `03-layer-budget.py`, `03-layer-rulew.py`), saved outputs, and table/figure generators
- `pqtr-sched/`: the GGM puncturable vote tree, WOTS+C position-bound one-time voter, epoch erasure, and durable crash-point test suite (`tests/votes.rs`, `tests/erasure.rs`)
- `pqois/crates/pqois-witness/`: a Rust implementation of the four-operation witness authority (seal, cut and custody, lane, release) with the workspace `Cargo.toml` and `Cargo.lock`: the Rule P voter over a puncturable GGM tree with fixed-sum WOTS+C votes and a POSIX file store whose six-step record replacement is tested with a stop after every step (`puncture.rs`); counted rosters, finality certificates and the four operations (`authority.rs`); the key-addressed dictionary and block-length tree, the sequential handover verifier for (V1)-(V2), and the arbiter-chain and (m, l, s) panel commit rules with Rule W (`commit.rs`); and the nine-case cross-epoch auditor, which reads certificates, Merkle paths and dictionary openings and executes no block (`audit.rs`)
- `reports/`: mechanized theorem concordance and internal review reports
- `reproduce.sh`: every rerun by name; `SHA256SUMS`

## Known limitations of this draft

- Real-time latency formulas, Rule W agreement at interior (m, l, s) PBFT-view points, optional confirmation-step removal under closed epochs, convictions from unverified signatures inside syntactically well-formed blocks, and cryptographic reductions for GGM puncturing, WOTS+C, and Dovetail Module-SIS/LWE aggregation are unmechanized arguments (symbolic signatures and hashes are used in Isabelle).
- By the (m, l, s) lower bound at s = 1 (l = m), a completely silent crashed arbiter blocks unilateral termination unless cooperative termination is enabled. An unsafe validator set that withholds the blocks or state dictionary under a recorded boundary digest prevents cross-epoch fault attribution and counts as silent for Rule W catch-up. Any participant can cause fail before confirming without attribution.
- The mechanized Rule W simulation assumes `sound_excuses` (satisfied whenever descriptors agree on canonical checkpoints) and does not join the abstract handover lower-bound model (`Confirm_Needed`, `Fork_Blocks`) to the validator-set protocol model by a formal bridge theorem.
- Joint custody of an object cannot be combined with cooperative termination even when every instance is safe and live. Single-version double-spending bounds apply within one validator set and one object version.
- Closed epochs rest on honest validators physically erasing punctured keys before releasing handover signatures, with zero pre-puncture disk snapshots or key rollbacks.
- `pqois-witness` is tested against the rules of the paper and is not verified against the Isabelle model. It has no network layer, no multi-round consensus for the exception paths, and no proof verifier; its release operation implements the ratification gate and not a threshold cryptosystem; at interior (m, l, s) points it verifies a panel decision certificate and does not run the view protocol.
- No external peer review or production security audit has taken place.
