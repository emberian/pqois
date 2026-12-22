# Deposit description

**Title.** Who Must Be Safe for an Atomic Step?
**Subtitle.** Atomic commit across independent Byzantine fault-tolerant instances
**Author.** Ember Arlynx
**Series and version.** Dregg Winter Workshop, Preprint v0.1.0, December 2026
**Type.** Preprint, with a companion archive

## Abstract

Atomic commit across independent Byzantine fault-tolerant (BFT) state machines, as in a cross-chain exchange, must tolerate the failure of a whole instance: an instance in which more than a third of the validators are corrupt can certify conflicting outcomes. We present an atomic commit protocol in which the participants designate a chain of m arbiter instances and verify every finality certificate themselves, also across validator-set changes. We establish three properties. Safety: correct participants never apply different outcomes if at least one arbiter is safe, with no assumption on the others. Accountability: any disagreement yields transferable evidence that identifies, at every arbiter, more than f misbehaving members of one validator set, without re-executing any ledger. Liveness: termination requires all m arbiters to be live and, for a commit, that no participant certifies conflicting chains at a validator-set change. We prove that the first requirement is inherent: in any protocol whose agreement requires s safe arbiters and whose termination requires l live ones, l > m/2 and s >= 2(m-l)+1. We show that every such pair (s, l) is achievable. Safety, validity, accountability, the lower bound and its tightness are machine-checked in Isabelle/HOL; termination of the protocol is proved on paper.

## Keywords

atomic commit; Byzantine fault tolerance; cross-chain transactions; accountability; validator-set changes; light clients; lower bound; safety and liveness; Isabelle/HOL; machine-checked proof; model checking

## Companion papers cited

- When May a Validator Release Its Share? (the release rule used for payloads encrypted to an outcome)

## Licence

Text: Creative Commons Attribution 4.0, as in the record of the earlier preprint (doi:10.5281/zenodo.25318967). The PDF prints no licence line. Software in the archive: GNU General Public License, version 3 (`LICENSE`).

## Contents of the archive

- `paper/`: the source and the PDF
- `isabelle/`: the theories of the session `Atomic_Commit_Rosters`, the session file and the build record
- `pqois/`: the explicit-state model with its saved output, the script that fills the tables of runs from it, and the script for the figures in the text
- `reports/`: what is machine-checked and what the proofs found, and the internal review reports
- `reproduce.sh`: every rerun by name; `SHA256SUMS`

## Known limitations of this draft

- Termination needs every arbiter to be live. A commit also needs that no other participant certifies conflicting chains at a change of its validator set; otherwise the objects of the others can stay locked forever.
- Termination and non-triviality of the protocol are proved on paper; only the last step is machine-checked. The model has no clock.
- Omission leaves no evidence, and a validator set that withholds a boundary state prevents the attribution of a fault.
- An unsafe participant can use one object in several transactions. The bound on their number is for one validator set and one version.
- The safety of a retired validator set for as long as it may be accepted is an assumption that the instances have to ensure.
- In the Isabelle development signatures and hashes are perfect, and the dictionaries of an instance are functions of the key.
- There is no implementation.
- The novelty statements rest on a literature search with the gaps listed in the paper's notes.
- No external review has taken place.
