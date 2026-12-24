# pqois

A post-quantum base layer for ledgers that prove their own steps.

A proof can show that a step is valid. It cannot show that no other step was shown to somebody else, keep a
promise, or hold a secret from its own prover. pqois is what is left for a base layer to do, and the rule by
which cells that share nothing else can still trade. [`docs/design/ideal-l1.md`](docs/design/ideal-l1.md)
derives the design. Section 9 describes the part that is built.

## What is here

| Crate | What it does |
|---|---|
| [`pqois-witness`](crates/pqois-witness) | A witness authority with four operations: **seal** one digest for each (cell, sequence), sign a **cut** of requests a cell must consume, close a **lane** after a deadline, and **release** a key share on its own ratification. Votes are one-time hash signatures from a puncturable tree, erased durably before they are sent. Rosters hand over with closed epochs. Authorities that share no parent commit atomically through a chain of arbiters, and disagreement convicts whoever caused it. |
| [`pqois-clearing`](crates/pqois-clearing) | Batch auctions over several goods with single, interval and complete-set baskets. An exact integer solver finds the least equilibrium prices, and a linear-time certificate checks them without trusting the solver. A shielded settlement ledger pays out or refunds every deposit. |
| [`pqois-kernel`](crates/pqois-kernel) | Cells whose identity is a statement: what their ports conserve, who signs for their actions, how their holder leaves. Whatever runs a cell (a verifier, its key, a way to keep its state in the open or under a commitment) is admitted on a Lean proof about that very program, which a Lean kernel checks, and is replaced on another. A committed state changes its layout without being opened on the chain: its owner proves the change (`MigratesBy`), and a cheaper verifier that a stranger offers waits beside the state until a step of the cell crosses to it. Steps of cells with different verifiers, formats and authorities are stitched into one (`Ledger::stitch_and_transport`), by a theorem about their floors. |

The kernel is [`con-ron-core`](https://github.com/leanprover/con-ron), pinned by commit and patched to count its
steps ([`vendor`](vendor)). The tests compare it with the published one and with
[`nanoda_lib`](https://github.com/ammkrn/nanoda_lib). The theory and the certificates that
ship with the crate are in [`crates/pqois-kernel/lean`](crates/pqois-kernel/lean). `lean/export.sh` checks
them with Lean 4.37.1 and rewrites `artifacts/` with its `leanexport`. The crate builds and runs without Lean.

[`papers/atomic-commit`](papers/atomic-commit) is the paper on atomic commit between authorities, and
[`proofs/atomic-commit`](proofs/atomic-commit) its Isabelle development.

This is research code. It has no network, no node and no consensus among the members of an authority. It has
not been audited. No proof system is connected yet, so a private change of layout has a place and not yet a
prover. Sections 9.7b and 9.10 of the design note say what is not established.

## Running the tests

```sh
RUSTFLAGS="-D warnings" cargo test --workspace --all-targets
cargo clippy --workspace --all-targets -- -D warnings
```

One crate, or one file of its tests:

```sh
cargo test -p pqois-kernel --test transport
```

## License

GNU General Public License, version 3 or later.
