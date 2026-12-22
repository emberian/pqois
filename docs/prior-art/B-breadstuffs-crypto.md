# L23 sub-lane B — the cryptography in breadstuffs ("dregg"), read for pqois

Repository: `~/dev/breadstuffs`, HEAD `93f2893d8`, 10,605 commits. Read-only survey, no builds,
no tests run. All paths below are relative to that repository unless absolute.

Tags: `[READ path:line]` = I read the code or doc at that place. `[READ, doc claim]` = a document says so and
I did not check it against code. `[RAN cmd]` = a command and its result. `[INFERRED]` = my conclusion from
tagged facts. Paper citations give the ePrint number and the section or theorem I read in the mirror copy.

Who wrote what: almost every document, module header and commit body quoted here is agent-written
(long, capitalised, "⚑", "HONEST BOUNDARY"). I found ember's own voice only in commit subjects such as
"sweepup missed files" and "ember apologizes: sweep-up commits", and in the quoted phrase "Naming IS faking"
(`HORIZONLOG.md:17446`, attributed there to ember). I say so where a claim rests on prose alone.

---

## 0. Cold-question answer (short form; details in the sections)

| Area | Real (implemented, tested, on a live path) | Toy, orphan or staged | Can it carry pqois? |
|---|---|---|---|
| PQ signatures | Hybrid ed25519 ∧ ML-DSA-65 on blocks, finalization votes, turns, credentials, handoffs. ML-DSA-65 keygen, sign (deterministic variant) and verify are executable Lean, compiled by leanc and installed in the node, checked against NIST ACVP vectors. | The Lean security theorems for it are conditioned on floors the tree itself records as false or trivially true at deployed parameters. | Works as a vote signature, but 3,309 B per vote and 376–1880 ms per verify through the Lean core. Not hash-based. |
| Hash-based signatures | None on any path. | `circuit/src/xmss.rs` + `native_signature.rs` (Poseidon2-WOTS over one 31-bit BabyBear element per chain value and per Merkle node; one comment-only caller); `Dregg2/Crypto/HashSig.lean` (abstract Lamport, 86 lines); the "per-epoch XMSS key root" in `federation/src/epoch.rs` was a name over an opaque hash. | No. Nothing to reuse except the three recorded reasons it was never real (no verifier, no leaf state, no AIR). |
| Certificates of 2f+1 | A list of full hybrid signatures, one per signer, each stored with a redundant 1,952 B public key (5,357 B per signer). No aggregation. | hinTS BLS aggregate (classical, pairing + KZG setup); FROST verify (classical); `HermineHybrid` (staged, default off). | No compact PQ certificate exists. |
| Threshold signatures | None live. The deployed quorum is a multisig count. | FROST sign = trusted dealer, single nonce, no binding factors. `crypto-hermine` = the construction the Hermine paper calls insecure, with a verifier that checks no norm and an FNV-1a challenge. `crypto-tanuki`, `crypto-traccoon` = written from conference slides, zero dependents. None ran in more than one process. | No. |
| DKG | Joint-Feldman over BLS12-381 with complaints, QUAL, resharing, an on-chain ceremony cell and slashable evidence; node HTTP service with in-module tests. fhegg bivariate-VSS DKG for BFV, run as separate OS processes over TCP in tests. | Hermine lattice "joint-Feldman" (in-memory only). | The ceremony design (round roots pinned by turns, deadlines, attributable complaints) is reusable. The BLS crypto is not PQ. The fhegg DKG needs all dealers online and has no shortness proof. |
| VRF / beacon | Consensus uses none: leaders are round-robin. Games use drand (classical BLS) mixed with a one-time lattice VRF key chain (`dice`, `pqvrf`). SDK cells use a dealt or DKG'd BLS threshold beacon. | `crypto-xmvrf` (hash-based, Merkle-committed per-epoch outputs; zero dependents); `crypto-hashrand` (plain commit-reveal, not HashRand; zero dependents); ECVRF sortition (classical, one SDK caller). | `crypto-xmvrf` is the only hash-based randomness primitive and is small enough to rewrite; its outputs are fixed at keygen, so it cannot be a beacon by itself. |
| Threshold decryption | fhegg threshold BFV: real lattice partial decryption with 80-bit smudging, t-of-n custody, a decrypt-share certificate, multi-process tests. | `federation/src/threshold_decrypt.rs`: dealer-split symmetric key whose "public key" is the key itself. `sdk/src/council_seal.rs`: threshold hashed-ElGamal over the BLS pairing, in-process. | "Decrypt after finality" was never wired: the node never calls `close_batch`. The fhegg share certificate is built on Ristretto Pedersen + Bulletproofs (classical). `council_seal` is the conceptual ancestor of a label-bound release but is pairing-based. |

---

## 1. Post-quantum signatures: hybrid ed25519 ∧ ML-DSA-65

### 1.1 What exists

- One leaf crate, `dregg-pq/` (`src/mldsa.rs` 1,505 lines, `src/hybrid_kem.rs` 1,284, `src/audit.rs` 659)
  `[RAN wc -l]`. It wraps `fips204 = "0.4"` and `ml-kem = "0.2.3"` (RustCrypto, pure Rust)
  `[READ dregg-pq/Cargo.toml:17-21]`. It "consolidates the ML-DSA-65 from-seed derivation + sign/verify that
  had been copy-pasted into 9 crates" `[READ dregg-pq/Cargo.toml:6-8]`. 16 crates depend on it
  `[RAN rg over Cargo.toml files]`.
- The ML-DSA key is derived from the same 32-byte seed as the ed25519 key
  (`MlDsaKey::from_ed25519_seed`, FIPS 204 `KeyGen(ξ = seed)`) `[READ blocklace/src/pq.rs:99-118]`.
- Domain separation is the FIPS 204 `ctx` string, one per surface: `dregg-blocklace-block-pq-v1` for
  blocks `[READ blocklace/src/pq.rs:31]`, `dregg-hybrid-qc-v1` for quorum votes
  `[READ federation/src/frost.rs:445]`, `dregg-hybrid-turn-v1` for turns `[READ, doc claim docs/PQ-CRYPTO.md:207]`.
- Sizes: public key 1,952 B, signature 3,309 B, secret key 4,032 B
  `[READ blocklace/src/pq.rs:35-38; blocklace/src/signer.rs:44]`.

### 1.2 What "Lean-verified core" means here

- `dregg-pq` takes function pointers. A host that links the Lean archive installs six cores (ML-DSA keygen,
  sign, verify; ML-KEM keygen, encaps, decaps) `[READ dregg-pq/src/lib.rs:39-62; node/src/lib.rs:1944-2045]`.
- The verify core is `MlDsaVerifyReal.verifyCore`: FIPS 204 Algorithm 8 written as executable Lean over the
  real 1,952/3,309-byte encodings, compiled by leanc. Evidence of correctness: (a) it accepts one genuine
  `fips204` v0.4.6 crate signature and rejects a one-byte tamper and a wrong message; (b)
  `verifyCore_matches_acvp_sigVer` reproduces NIST's verdict on the 15 ML-DSA-65 external/pure ACVP sigVer
  cases; (c) a partial for-all refinement: the NTT multiply equals the ring product in
  `ℤ_q[X]/(X²⁵⁶+1)` `[READ metatheory/Dregg2/Crypto/MlDsaVerifyReal.lean:1-70; VerifyCoreEqSpec.lean:1-25]`.
  The acceptance theorem uses `native_decide`, so it trusts the Lean compiler
  `[READ MlDsaVerifyReal.lean:62-68, 231-232]`. Codec bit-packing and the hash/challenge instantiation remain
  named residuals `[READ VerifyCoreEqSpec.lean:22-24]`.
- The sign core is `MlDsaSignReal.signCore`, the deterministic variant (`rnd = 0`), anchored to NIST ACVP
  sigGen group `tgId = 3`, case 36 `[READ metatheory/Dregg2/Crypto/MlDsaSignReal.lean:1-50]`. With it installed
  "the deployed signer is DETERMINISTIC" `[READ node/src/lib.rs:4296-4297]`. The crate fallback is hedged.
- So "Lean-verified" covers functional agreement with the standard on test vectors plus part of the algebra.
  It does not cover a security proof at deployed parameters (section 7.2), constant time, or side channels
  `[INFERRED from the above and docs/PQ-CRYPTO.md:217-221]`.
- Earlier overclaims the tree later corrected: the first "verified verify core" was a scalar model
  (`n = 1`, `A = id`, constant challenge, linear "hash"), and its headline lemma `verifyCore_unfolds_to_def`
  is `rfl` on its own definition, "P = P" `[READ dregg-pq/src/mldsa.rs:13-25]`. `GOAL-PQ-FRONTIERS.md:41-42`
  still records that stage as "VERIFY extracted to leanc-native, Fips204Correct discharged".
- The fallback used to be silent. `dregg-pq/src/audit.rs:1-25` records three ordinary ways a process ended up
  on the unaudited crates with a green build (stale archive, build script degrading with a hidden warning, a
  host that never installs). The repair is `process::abort()` unless `DREGG_ALLOW_UNAUDITED_PQ=1`
  `[READ dregg-pq/src/audit.rs:27-60]`. `dregg-node genesis` then died with `Abort trap: 6` because that entry
  point never installed the cores `[READ node/src/lib.rs:1930-1937]`.

### 1.3 Cost in bytes (what L23 asked for, item 1)

- Block: `creator` 32 (the hybrid id), `ed25519` 32, `seq`, payload, 32 per predecessor, ed25519 signature 64,
  `pq_signature` 3,309 `[READ blocklace/src/finality.rs:293-338]`. Fixed overhead is about 3.44 KB before
  payload and predecessors `[INFERRED]`. The ed25519 half signs the content; the ML-DSA half signs `id()`, the
  BLAKE3 hash of content ‖ ed25519 signature, so the PQ signature is not part of the block id
  `[READ blocklace/src/finality.rs:657-662, 714-738]`.
- Finalization vote (`node/src/finalization_votes.rs:51-134`): block id 32, level, state root 32, optional
  receipt-stream root, voter 32, ed25519 signature 64, ML-DSA signature "~3.3 KB", a re-emission nonce. About
  3.5 KB per vote `[READ; total INFERRED]`.
- Certificate of 2f+1 votes: `AttestedRoot.hybrid_quorum : Vec<HybridQuorumSig>`, where each entry is
  `{pubkey 32, signature 64, ml_dsa_pubkey 1952 (a "REDUNDANT copy"), pq_signature 3309}`
  `[READ types/src/lib.rs:394-428, 590-610]`. That is 5,357 B per signer `[INFERRED]`: 16 KB at n = 4,
  about 359 KB at n = 100 (67 signers), about 3.6 MB at n = 1,000. The consensus-message twin
  `HybridQuorumCertificate` carries `(voter, 64 B)` and `(voter, 3309 B)` lists without the keys
  `[READ federation/src/types.rs:355-362]`.
- There is no aggregation anywhere on the PQ side. `QuorumScheme::Hybrid` says "ML-DSA has no threshold
  aggregation" `[READ federation/src/frost.rs:157-160]`. An agent-written scope document says the same in one
  line: "the DEPLOYED quorum (HybridVotes) is a MULTISIG ... NOT a t-of-n threshold sig"
  `[READ docs/MPC-STACK-SCOPE-2026-07-25.md:10-11]`.

### 1.4 Cost in time (measured numbers the tree records)

All of these are with the Lean-extracted cores installed, which is what the node runs.

| Measurement | Value | Setup | Source |
|---|---|---|---|
| One hybrid finalization-vote verify | 376–1880 ms | the build host, n = 4, 2026-07-30 | `[READ node/src/finalization_votes.rs:884-887]` |
| `Frontier` message handling (8–19 piggybacked votes verified serially) | mean 2,889 ms, max 7,264 ms; 69 s of a 150 s run | same run | `[READ node/src/finalization_votes.rs:889-899]` |
| Resulting inter-round latency | 13 s → 20 s → 33 s → 60 s | same run | same |
| ML-DSA keygen | 381.8 ms | a build host, idle | `[READ commit 58bb885a0 body]` |
| ML-DSA keygen, C driver against the archive | 174–227 ms, "~24% of per-turn PQ cost" | not stated | `[READ commit 7a1d910a6 body]` |
| One "world turn", hybrid vs classical | 820.3 ms vs 2.5 ms | a build host | `[READ commit 58bb885a0 body]` |
| Lean runtime init, all modules | 146 s; node boot to healthy 155–159 s | snoopy, release | `[READ commit 814686f17 body]` |
| Lean init, crypto modules only | 0.16–0.27 s | same | same |
| `fips204` crate keygen | "~1000× cheaper" than the Lean core | none given | `[READ, comment claim blocklace/tests/mldsa_memo_cost_probe.rs:22-26]` |

Two structural bugs found by measuring: every authored block ran two ML-DSA keygens for one fixed identity
`[READ blocklace/src/signer.rs:15-22]`, and seven other sites re-derived a key per operation
`[READ commit 7a1d910a6 body]`. The fix keeps the derived key inside the object that owns the seed, not in a
process-global map `[READ blocklace/src/signer.rs:24-35]`.

The vote collector's response to the verify cost is itself a design record: skip verification for a
(block, voter) pair already counted, and never store or name a member on unverified bytes, citing "BFT
Protocol Forensics App. D.1 ... unverified transcripts are not evidence"
`[READ node/src/finalization_votes.rs:879-922]`.

### 1.5 Enrollment and pinning

- Identity is `H(ed25519_pk ‖ ml_dsa_pk)` (`dregg_types::hybrid_id_commitment`). A block carries the ed25519
  key; the verifier supplies the enrolled ML-DSA key; `verify_hybrid` first checks that both hash to
  `creator`, then the ed25519 half, then that the PQ half is present, then the PQ half under the enrolled key
  `[READ blocklace/src/finality.rs:822-853]`. An unenrolled creator is refused on the live ingest
  (`receive_block_pinned`, called from `node/src/catchup.rs:794`) `[READ blocklace/src/finality.rs:1590-1612;
  RAN rg receive_block_pinned]`.
- Genesis emits `ml_dsa_public_key` and `hybrid_id` per validator and the federation id commits to the hybrid
  roster `[READ node/src/genesis.rs:42-53, 499-511, 554]`.
- A membership `Join` must carry the candidate's ML-DSA key in the ratified payload, because "no peer can
  DERIVE the candidate's PQ key, and nothing else on the wire carries it"; a member without a committed PQ key
  halts finality fail-closed `[READ blocklace/src/finality.rs:260-281]`.
- The first version got this wrong. Commit `8ad78e9df` (2026-07-08): the finality re-verifiers "trusted a
  SELF-CARRIED ml_dsa_pubkey instead of the genesis-ENROLLED per-member key — so the ML-DSA half added ZERO
  quantum security ... The self-contained (option-a) design I shipped in Stage-2 WAS the hole, and the docs
  claimed the opposite." `[READ commit body]`
- Widening a wire struct for the PQ half was a "postcard flag-day (state wipe)"
  `[READ types/src/lib.rs:421-426, 584-588]`.

### 1.6 Fit for pqois

Usable as a fallback vote signature and as a transport identity. The id-commits-to-both-keys rule, the
per-surface `ctx`, the roster pin and the Join-carries-the-key rule transfer directly to any scheme
`[INFERRED]`. The byte and time costs above are the argument for pqois wanting something else for votes.
One caveat for a PQ-only chain: the tree's ML-DSA unforgeability argument is a classical forking (rewinding)
reduction, "not quantum-internal proofs" `[READ docs/QUANTUM-AWARE-FINALITY.md:268-271]`.

---

## 2. Hash-based signatures and hash-based VRF (item 2)

### 2.1 Signatures: nothing real

- `circuit/src/native_signature.rs` (543 lines): "Poseidon2-WOTS+", w = 16, 67 chains. Each chain value is a
  single `BabyBear` field element and the compressed public key `pk_hash` is one `BabyBear`
  `[READ circuit/src/native_signature.rs:9-16, 47-66]`. BabyBear is a 31-bit field, so one-wayness of a chain
  step is at most about 31 bits `[INFERRED]`.
- `circuit/src/xmss.rs` (525 lines): a binary Merkle tree of those keys whose nodes and root are also single
  `BabyBear` elements (`root: BabyBear`, `compute_node(left, right) -> BabyBear`)
  `[READ circuit/src/xmss.rs:55-66, 119-123]`. A 31-bit Merkle root gives no binding `[INFERRED]`.
- Callers: none outside the two files; the only other mention is a comment `[RAN rg "xmss::|XmssTree|wots_sign|wots_verify"]`.
- That comment is the most useful thing in this area. `federation/src/epoch.rs:425-455`: the validator
  per-epoch "XMSS tree" was "documented as 'in production, this would generate a full XMSS tree' until
  2026-07-25. That framing was wrong in the direction that flatters." Three stated reasons: "Nothing verifies
  against `signing_key_root`"; "No leaf state is kept. XMSS security is one-use-per-leaf; that needs a
  persisted consumption index ... a real tree wired in here would reuse leaves — XMSS's catastrophic failure";
  "There is no verifier to wire to" (no in-circuit AIR, and `dregg-federation` does not depend on
  `dregg-circuit`) `[READ]`.
- Lean: `Dregg2/Crypto/HashSig.lean` (86 lines) proves correctness and a forgery-implies-preimage-or-collision
  lemma for an abstract Lamport scheme `[READ whole file]`. `HashSigMerkleRegrounded.lean` (592 lines) not read.

### 2.2 `crypto-xmvrf`: small, coherent, orphaned

- 642 lines of source, four test files, one dependency (blake3), written in one commit on 2026-07-09
  (`04981a1e2`) `[RAN wc -l; git log]`. Zero dependents `[RAN rg over Cargo.toml]`.
- Construction: forward-secure PRG chain `st_{t+1} = PRG(st_t)`; per-epoch output `y_t` and opening `r_t`;
  leaf `H(t ‖ y_t ‖ r_t)`; public key = Merkle root over `2^height` leaves; proof = `(r_t, auth path)`;
  `update` drops the old state `[READ crypto-xmvrf/src/vrf.rs:16-33]`.
- It is "NOT a byte-faithful port of the ePrint 2026/052 construction"; the XMSS internal tree, L-tree and
  WOTS+ leaf compression are abstracted away `[READ crypto-xmvrf/src/vrf.rs:66-73]`. The paper (Ghosh, Dutta,
  Mukhopadhyay, "Key Updatable Hash Based VRF", ePrint 2026/052) I read only to its abstract and
  introduction, which confirm an XMSS-based multi-layer design.
- Uniqueness holds for any root, by collision resistance of the Merkle hash
  `[READ crypto-xmvrf/src/vrf.rs:35-45]`. The VRF "input" is only the epoch number, so every output is fixed
  at key generation `[READ crypto-xmvrf/src/vrf.rs:11-14]`. Consequence for sortition or a beacon: a
  validator knows all its future outputs and can grind its seed before registering; unpredictability to
  others has to come from mixing with something fixed after registration `[INFERRED]`.
- Lean: `XmVrfRefinement.lean` calls the crate "the DEPLOYED XM-VRF" and proves Merkle leaf binding by
  induction from injectivity of the node hash `[READ metatheory/Dregg2/Crypto/XmVrfRefinement.lean:1-50, 137-190]`.
  The crate is not deployed (zero dependents), and the injectivity floor `HashCR` was later recorded as
  "refuted at every compressing combine" `[READ metatheory/Dregg2/Crypto/RandomnessBeacon.lean:25-28]`.
- Verdict: more than a toy as code (it does what it says and is tested), but never integrated, not the paper's
  scheme, and its formal backing is conditioned on a false predicate `[INFERRED]`.

### 2.3 Fit for pqois

pqois wants hash-based votes. breadstuffs offers no implementation to take. It offers a checklist of what was
missing each time someone named one: a persisted per-leaf consumption index with rollback protection, a
verifier that the consensus crate can link, a digest wide enough to bind, and a key-registration step that
fixes the root before any input the outputs are mixed with.

---

## 3. Threshold signatures (item 3)

### 3.1 FROST "with a PQ half" (`federation/src/frost.rs`, 1,657 lines)

- The certificate verifier is real and final: `verify_frost_quorum` is RFC 8032 `verify_strict` under a group
  key `[READ federation/src/frost.rs:127-133]`.
- Signing is a test helper: `FrostTestDealer` is a trusted dealer, and `frost_sign` "omits RFC 9591's
  per-signer binding factors ... NOT for live concurrent signing" `[READ federation/src/frost.rs:45-56, 286-300]`.
  (`crypto-hermine` briefly had per-signer binding factors too, commit `10d62fd80`, removed the same day in
  `377ec5b76` "crypto-hermine network ceremony + DELETE the FROST binding factors" `[RAN git log -- crypto-hermine]`.)
- The "PQ half" is not a threshold scheme. `HybridQC` = the FROST aggregate plus one ML-DSA-65 signature per
  signer, with the threshold re-imposed by counting `[READ federation/src/frost.rs:155-168, 520-527]`.
- All of it is "Staged behind the `QuorumScheme` selector, not yet wired into live consensus"
  `[READ federation/Cargo.toml:26-30]`. The live path is `HybridVotes` (section 1.3).
- Lean: `Frost.lean`, `ShamirPrivacy.lean`, `ThresholdReduction.lean`, `ThresholdForking.lean` are cited by
  `docs/FROST-MIGRATION.md:6-11` `[READ, doc claim; Lean files not read]`.
- The incumbent classical QC is hinTS (weighted threshold BLS on BLS12-381 with a KZG setup), described as
  having "toxic-waste risk and a 63-member ceiling" `[READ docs/FROST-MIGRATION.md:12-14, doc claim]`. Its
  aggregate depends on which subset signed `[READ federation/src/beacon.rs:14-25]`.

### 3.2 `crypto-hermine` (3,876 lines, 2026-07-07/08)

What the paper is. Borin, Celi, del Pino, Espitau, Katsumata, Niot, Prest, Takemure, "Hermine: An Efficient
Lattice-based FROST-like Threshold Signature", ePrint 2026/419. Abstract and §1: two rounds (1 offline +
1 online), non-interactive identifiable abort, proactive security, N ≤ 64, an 11.3 KB Raccoon signature,
73.2 KB communication (Table 1). The main contribution is an "everywhere-short secret sharing scheme"
(Vandermonde sharing, §4). Theorem 6.4: "Hermine is ts-suf-2 under MSIS and AOM-MISIS", with a bound
containing an `N · sqrt(Q_h · (Adv^AOM-MISIS + …))` term. §1.4 describes the naive design first, under the
heading "Insecure two-round threshold Raccoon": Shamir sharing with partial signature
`z_i = c · L_{act,i} · [s]_i + Σ β_b r_{i,b}`, and says "the partial signature z_i leaks too much information
about [s]_i, since the Lagrange coefficient L_{act,i} is highly structured and can be arbitrarily large over
mod q." `[READ mirror 2026/419, abstract, Table 1, §1.4, Thm 6.4]`

What the crate is.
- Shamir sharing over `R_q` with Lagrange coefficients, partial response `z_i = y_i + c·(λ_i·s_i)`
  `[READ crypto-hermine/src/threshold.rs:352-376, 647, 677-679]`. Its own header: "per-signer partials ride
  Lagrange coefficients that are full-range in ℤ_q (the real threshold scheme's per-party masking story is
  out of scope)" `[READ crypto-hermine/src/threshold.rs:49-51]`. No zero-share masks and no short sharing
  `[RAN rg "zero-sum|pairwise|vandermonde"]`. This is the construction the paper labels insecure `[INFERRED]`.
- `verify_hermine` recomputes the challenge and checks `A·z = w + c·t`. It does not check that `z` is short
  `[READ crypto-hermine/src/threshold.rs:684-691; crypto-hermine/src/lib.rs:151-153]`. `acceptance_bound`
  is defined in `threshold.rs` and called only from test modules, never from `verify_hermine` or
  `federation/src/frost.rs` `[RAN rg acceptance_bound]`. Without a norm check the relation is a linear system
  anyone can solve `[INFERRED]`.
- The challenge hash is FNV-1a absorb with a splitmix64 squeeze, "NON-cryptographic"
  `[READ crypto-hermine/src/threshold.rs:315-350]`.
- Parameters: n = 256, q = 8380417; the federation test uses a 2×3 module `[READ federation/src/frost.rs:1378-1379]`.
  The "~3 KB quorum certificate" in `docs/PQ-CRYPTO.md:291` is the size at that rank, not the paper's 11.3 KB
  `[INFERRED]`.
- DKG and signing ceremonies run over `LocalNetwork`, "in-memory and synchronous"
  `[READ crypto-hermine/src/lib.rs:44-50, 83-89]`. Never more than one process `[INFERRED]`.
- One consumer: `federation/src/frost.rs` `HermineHybridQC`, "default-off, reference-only"
  `[READ federation/Cargo.toml:32-38]`. Its verifier comment says the Hermine half's threshold "is enforced
  cryptographically inside `verify_hermine`" `[READ federation/src/frost.rs:919-922]`, which the missing norm
  check contradicts `[INFERRED]`.
- Security claim the tree makes: "Verified to its irreducible line" (`docs/PQ-CRYPTO.md:16-18`), and
  `ThresholdSignerRefinement.lean` calls it "the DEPLOYED Hermine threshold signer" whose reference challenge
  hash "is the SAME trusted-RO/HashCR floor" `[READ metatheory/Dregg2/Crypto/ThresholdSignerRefinement.lean:1-45]`.
  The crate's own header says "must never be wired into live signing"
  `[READ crypto-hermine/src/lib.rs:57-60]`.

### 3.3 `crypto-tanuki` and `crypto-traccoon` (1,681 and 1,597 lines, 2026-07-09)

- TRaccoon paper: del Pino, Katsumata, Maller, Mouhartem, Prest, Saarinen, ePrint 2024/184. Three rounds,
  13 KiB signature, 40 KiB per user, T up to 1024, trusted key generation (§6: "the design of a suitable DKG
  is outside of the scope of this work"). Theorem 7.2: unforgeable under unforgeability of the base scheme,
  PRF pseudorandomness, Hint-MLWE and SelfTargetMSIS, with an `N · Adv^{sig-uf}` loss
  `[READ mirror 2024/184, abstract, §6, Thm 7.2]`.
- The crate "implements the protocol as presented in the authors' NIST Fifth PQC Standardization Conference
  talk (the 'Second attempt / Threshold Raccoon' slide)" `[READ crypto-traccoon/src/lib.rs:16-18]`. Masks are
  uniform over `R_q`, not the Gaussian the Hint-MLWE reduction needs; trusted dealer; all signers share one
  `mask_master` seed; the acceptance bound "is NOT the security-derived B"
  `[READ crypto-traccoon/src/lib.rs:84-103]`. It lists eight authors where the ePrint front page lists six
  `[READ crypto-traccoon/src/lib.rs:4-7 vs mirror 2024/184 p.1]`.
- Tanuki: implemented from "Fig.1 ('Tanuki Signing (Draft)', slide 10 of the MPTS-2026 talk)"
  `[READ crypto-tanuki/src/lib.rs:17-20]`. Same boundary notes (uniform masks, trusted dealer, calibrated
  bounds) `[READ crypto-tanuki/src/lib.rs:37-66]`. I did not find a Tanuki paper locally and did not look
  for one on the web.
- Both have zero dependents `[RAN rg over Cargo.toml]`. Commit `67395c5fb` (2026-07-16): "fold 4 orphaned
  crypto crates into the workspace — 55 passing tests CI has NEVER run" `[RAN git log]`. Single process only.
- Their stated claim is modest: "The TS-UF proof is CITED, not re-proven".

### 3.4 Did the "pq-frontiers" goal formalize anything? (`GOAL-PQ-FRONTIERS.md`)

The goal file ends "ALL FOUR CLOSED ... Trusted base = lattice/DL/hash FLOOR + leanc/FFI toolchain ONLY.
DONE." `[READ GOAL-PQ-FRONTIERS.md:38-42]`, dated the same day (2026-07-09) as the retraction in section 7.1.

1. Adaptive threshold security, `Dregg2/Crypto/AdaptiveTSUF.lean` (609 lines).
   - Attribution is wrong. The goal says "FORMALIZE the Unmasking-TRaccoon (2025) adaptive-security proof".
     ePrint 2025/849 is "Unmasking TRaccoon: A Lattice-Based Threshold Signature with An Efficient
     Identifiable Abort Protocol"; its abstract is about identifiable abort `[READ mirror 2025/849 p.1]`.
     The TRaccoon crate author noticed: "FLAG: the task brief attributes the adaptive closure to 'Unmasking
     TRaccoon (2025)'; the paper we could verify (2025/849) is specifically about identifiable abort"
     `[READ crypto-traccoon/src/lib.rs:61-68]`. The Lean file kept the attribution.
   - The headline `adaptive_ts_uf_reduces_lossfree` has as hypothesis a three-way disjunction `outcome`
     (commitment equivocation, or `HintRecoverable`, or two accepting forked transcripts) and concludes a
     conjunction of `AdaptiveErasure …` and the static theorem's conclusion. Its proof term is
     `⟨adaptive_erasure_from_simulation …, concurrent_ts_uf_0_reduces kg β cr Fg outcome⟩`
     `[READ AdaptiveTSUF.lean:405-420]`. `adaptive_erasure_from_simulation` is
     `fun i _ => simulate_consistent …`, the identity `A·z = (A·z − c·t) + c·t`
     `[READ AdaptiveTSUF.lean:348-352]`. The `trace` argument is not used by the second conjunct. There is no
     adversary, oracle or probability in the statement `[INFERRED from reading the statements]`.
   - It is stated over an abstract linear map and the Shamir-with-Lagrange scheme of section 3.2, not over
     TRaccoon or the Hermine paper's scheme `[INFERRED]`.
2. "FULL UC", `UcSignature.lean` (1,108 lines). `UcRealizes S pk Recorded` is
   `∀ m σ, verify pk m σ → Recorded m`, and the headline is `ucRealizes_iff_eufCma`
   `[READ UcSignature.lean:1-40]`. A later banner in the same file: "This §7.5 advantage is DEGENERATE — it is
   not yet genuine computational UC" `[READ UcSignature.lean:625-627]`. Header and banners only; body not read.
3. Verified FIPS 204: see section 1.2. The 07-09 "discharge" was the scalar model; the real-byte verify,
   sign and keygen cores came later and are the one frontier that became real.
4. Executor seam (no live path keys identity by raw ed25519): a Rust change, consistent with what I read in
   `blocklace/src/finality.rs` and `docs/QUANTUM-AWARE-FINALITY.md:118-128` `[READ, partly doc claim]`.

A per-theorem triage on 2026-07-26 lists the two Hermine no-forgery theorems as "RE-GROUND": their
hypothesis "no short nonzero kernel vector exists" is "false at any compressing A", while "the reduction
itself is floor-free and fully citable" `[READ docs/CLAIMS-LEDGER-vacuity.md:236-246]`.

---

## 4. DKG

- `federation/src/dkg.rs` (1,560 lines): joint-Feldman (GJKR's JF-DKG) over BLS12-381 G1, with Ack/Complaint,
  public reveal, `compute_qual`, abort if `|QUAL| < t`, and proactive resharing that keeps `f(0)` and the group
  key across a committee change `[READ federation/src/dkg.rs:1-80]`. It argues the known JF-DKG key bias is
  harmless for a unique-signature beacon and says to upgrade "if a future application ever uses the GROUP KEY
  ITSELF as randomness" `[READ federation/src/dkg.rs:55-70]`. Private shares are "a PLACEHOLDER for a
  ciphertext" at this layer `[READ federation/src/dkg.rs:45-51]`.
- `federation/src/dkg_ceremony.rs` (1,593 lines): ed25519-signed round messages, X25519 + ChaCha20-Poly1305
  sealed shares bound to ceremony/dealer/recipient, a deterministic common view with per-round roots, kept
  equivocation pairs, and offence attribution (a verifying reveal convicts the complainer; an unanswered
  complaint convicts the dealer) `[READ federation/src/dkg_ceremony.rs:1-55]`.
- `node/src/dkg_service.rs` (1,805 lines): the ceremony state is a cell; "each round close is ONE turn pinning
  that round's agreed-view root into its write-once slot, admitted only past the round's published deadline";
  residue: "The node sequences the broadcast ... not yet BFT-agreed" `[READ node/src/dkg_service.rs:1-45]`.
  Five in-module tests, no multi-process script `[RAN rg "#\[test\]|tokio::test"; rg -l dkg scripts cli sdk-ts]`.
- Security fix: the slashing witness verified with cofactored ed25519, so "a party holding NO SECRET forges a
  valid-looking ceremony signature" under a small-order roster key (commit `0bd353ae5`, "8th forgery")
  `[READ commit body]`.
- Lattice DKGs: `crypto-hermine/src/dkg.rs` (in-memory; "detection without complaint-round arbitration, no
  rushing-adversary bias fix") `[READ crypto-hermine/src/lib.rs:62-73]`; fhegg bivariate VSS (section 6.3).
  Lean `HermineDkg.lean` proves group-key assembly, Lagrange reconstruction and Feldman share soundness, and
  information-theoretic non-determination; computational hiding of the short secret is left to the MLWE/MSIS
  floor `[READ, doc claim docs/PQ-CRYPTO.md:240-266]`.
- Fit: everything is classical where it is complete and incomplete where it is lattice. The ceremony-as-cell
  shape and the resharing chain are the reusable parts.

---

## 5. Randomness (item 4)

- Consensus uses no randomness. The wave leader is round-robin by participant index
  `[READ blocklace/src/ordering.rs:282-288; RAN rg -n -i "beacon|random|vrf" blocklace/src/ordering.rs → no output]`.
- `federation/src/beacon.rs` (996 lines): `beacon_at(epoch, height) = blake3(domain ‖ σ)` with σ the unique
  threshold BLS signature on `(epoch, height)`. Bias statement: any t-subset gives the same σ, no subset below
  t can compute it early; share issuance by a dealer is "the deliberate shortcut", replaceable by the DKG
  `[READ federation/src/beacon.rs:1-33]`. It explains why hinTS cannot be a beacon (subset-dependent
  aggregate, so an aggregator can grind over subsets) `[READ federation/src/beacon.rs:14-25]`. Classical.
  Users: SDK only (`beacon_cell`, `council_seal`, `sealed_governance`, `identity`) and `procgen-dregg`
  `[RAN rg]`. Nothing under `node/src` imports `dregg_federation::beacon` `[RAN rg "dregg_federation::.*beacon"]`; the
  `beacon` words in `node/src` are game-slot names.
- `sdk/src/beacon_cell.rs`: a "single-machine cell" that iterates "sample / hold a fresh random common secret
  → REVEAL it at the tick → RESHARE the next", with the genesis group key verifying every tick because
  resharing preserves `f(0)` `[READ sdk/src/beacon_cell.rs:1-45]`. This is the closest prior art to the pqois
  "beacon derived from the released keys", in pairing form and in one process.
- `federation/src/vrf.rs` (825 lines): RFC 9381 ECVRF-EDWARDS25519-SHA512-TAI for private jury sortition over
  the beacon output `[READ federation/src/vrf.rs:1-45]`. Classical. One external caller, `sdk/src/identity.rs` `[RAN rg]`.
- `dice/` is what games use and has the most careful trust statement. Sources: `Deterministic` ("no
  unpredictability"), `CommitReveal` ("does NOT prevent selective abort"), `MockBeacon`, `ServerVrf` (the
  one-time lattice VRF), `HashChainBeacon` (trusts one operator), `DrandBeacon` (League of Entropy threshold
  BLS, verified by pairing), and `Hybrid` = a genesis-committed Merkle chain of one-time LB-VRF keys mixed
  with a schedule-bound beacon plus timeout finalization `[READ dice/src/lib.rs:1-60; dice/src/source.rs
  outline]`. Trust therefore rests on drand, which is classical `[INFERRED]`.
- `pqvrf/` (917 lines): Esgin et al. LB-VRF Set I (ePrint 2020/1222): one evaluation per key, paper sizes
  4.94 KB proof, 84 B value, 3.32 KB key; schoolbook multiplication; "no compressed/canonical wire codec,
  constant-time audit, secret zeroization ... It is not production cryptography"; rollback of key state is
  the application's problem `[READ pqvrf/src/lib.rs:1-83]`. I did not check it against the paper.
- `crypto-hashrand/` (803 lines, zero dependents): named after HashRand (Bandarupalli, Bhat, Bagchi, Kate,
  Reiter, ePrint 2023/1755). The paper is an asynchronous Monte-Carlo beacon for t < n/3 built from batched
  asynchronous weak VSS, Gather and approximate agreement, with the hash modelled as a quantum random oracle;
  committed secrets are reconstructed whether or not their dealer cooperates `[READ mirror 2023/1755,
  abstract, §2 model, §3.1]`. The crate is two rounds of commit then reveal, with every one of the n reveals
  required `[READ crypto-hashrand/src/ceremony.rs:96-137]`. It says the VSS/Gather/AA layer "is deliberately
  NOT implemented" `[READ crypto-hashrand/src/lib.rs:38-50]` but still claims "a coalition below threshold
  cannot steer it" `[READ crypto-hashrand/src/lib.rs:22-27]`. A last revealer who withholds is not handled
  `[RAN rg -i "withhold|abort|timeout" crypto-hashrand/src, no protocol hits]`. The Lean property called
  unbiasability is "distinct honest contributions give distinct outputs"
  `[READ metatheory/Dregg2/Crypto/HashRandRefinement.lean:27-33]`, which does not model withholding `[INFERRED]`.
- `fhegg-fhe/src/joint_beacon.rs` (1,092 lines) is the same commit-reveal idea written later and stated
  correctly: "Commit-reveal does **not** remove last-revealer abort bias ... The only safe local result is
  then no beacon" `[READ fhegg-fhe/src/joint_beacon.rs:17-36]`.

---

## 6. Threshold decryption, sealing, "decrypt after finality" (item 5)

### 6.1 `federation/src/threshold_decrypt.rs` (772 lines)

Shamir over GF(256) of a 32-byte ChaCha20-Poly1305 key, split by a trusted dealer per epoch. "In this
prototype, the 'public key' is actually the epoch ID plus the raw symmetric key (which the submitter needs to
encrypt)", and "the decryption share IS the key share itself" `[READ federation/src/threshold_decrypt.rs:7-24,
34-46, 68-72]`. So every submitter can read every other submitter's ciphertext for the epoch, and one opening
reveals the epoch key `[INFERRED]`. Symmetric, hence not broken by a quantum computer, but not a threshold
public-key scheme. An agent-written scope note ranks retiring it as launch-blocking
`[READ docs/MPC-STACK-SCOPE-2026-07-25.md:63-65]`.

### 6.2 Was "decrypt after finality" wired?

`intent/src/trustless.rs` models seven layers: submit encrypted, batch boundary "determined by consensus
(blocklace finality)", threshold decrypt, solve, prove, select, settle `[READ intent/src/trustless.rs:1-25]`.
The node exposes `POST /intents/trustless` and `POST /intents/trustless/share`
`[READ node/src/api.rs:7535-7575]`. `close_batch` is called only inside `intent/` and in tests, never from
`node/` `[RAN rg "\.close_batch\(" : exec-lean/tests 1, intent/src 7, intent/tests 5, node 0]`. So the
boundary was never driven by finality in the running node, and shares arrive over plain HTTP `[INFERRED]`.

### 6.3 fhegg threshold BFV (`fhegg-fhe/src/threshold/`, about 10.6K lines; `fhegg-core/src/threshold.rs`)

- Scheme: each of n dealers shares a ternary BFV secret contribution with a symmetric bivariate polynomial of
  degree t−1; recipients check rows and pairwise cross-evaluations; the joint secret is never constructed. An
  opening names exactly t parties; each applies its Lagrange coefficient locally, adds a smudge in
  `[−2^80, 2^80]`, and emits one share; a party refuses to open the same ciphertext twice (in-memory state)
  `[READ fhegg-fhe/src/threshold/quorum.rs:1-30, 47-52]`.
- Share correctness: "a zero-knowledge decryption-share certificate anchored to coefficient-wise Pedersen
  commitments ... Bulletproof range arguments and batched Schnorr" `[READ fhegg-fhe/src/threshold/quorum.rs:44-52]`.
  Those are discrete-log tools on Ristretto `[READ fhegg-fhe/src/threshold.rs:9-11]`. A lattice replacement,
  `pq_share_commitment.rs`, exists as "a real algebraic rung, not a parameter claim ... This module does
  **not** claim full post-quantum security", and "cannot replace that live commitment by a type-only
  substitution" `[READ fhegg-fhe/src/pq_share_commitment.rs:17-37]`.
- Limits it states: "This is **not yet malicious-secure BFV DKG**"; all dealers must be online at setup; no
  zero-knowledge proof that dealt secrets are short; the certificate "ranges tens of thousands of scalar
  witnesses per share"; relinearization is n-of-n `[READ fhegg-fhe/src/threshold/quorum.rs:32-43, 68-73;
  fhegg-fhe/src/threshold.rs:22-25]`.
- Multi-process: `threshold-committee-party` is "ONE process of a distributed t-of-n threshold custody
  committee" over TCP with sealed envelopes and an Ed25519 + ML-KEM-768 transport identity
  `[READ fhegg-fhe/src/bin/threshold_committee_party.rs:1-40]`; a test spawns the binary
  `[READ fhegg-fhe/tests/distributed_threshold_committee.rs:211-230]`. This is the only threshold cryptography
  in the tree that ran as separate processes.

### 6.4 `sdk/src/council_seal.rs` (605 lines) and `sealed_governance.rs` (1,465 lines)

Threshold hashed-ElGamal over the BLS pairing: seal with `U = g₁^r`, mask `e(Y, H(label))^r`; open with the
threshold BLS signature `σ = H(label)^{f(0)}` and `e(U, σ)`; the group key comes from the JF-DKG
`[READ sdk/src/council_seal.rs:1-45]`. Opening is per label, so one opening does not expose other labels
`[INFERRED]`. `sealed_governance` builds sealed-bid auctions and ballots on it, with the argument that
"revealing is the council's K-of-N act, not the participant's" `[READ sdk/src/sealed_governance.rs:1-30]`.
The header says a sub-threshold coalition "CANNOT LEARN M — its pooled view is information-theoretically
consistent with every value of f(0)" `[READ sdk/src/council_seal.rs:50-58]`; with `Y = g₁^{f(0)}` public the
hiding of M is computational, and a quantum adversary recovers it from recorded seals `[INFERRED]`.
In-process orchestration only.

### 6.5 Other sealing code (headers only)

`intent/src/commit_reveal_fulfillment.rs` (hash commit then reveal for fulfillers), `intent/src/sse.rs`
(keyword tokens + X25519 sealed box), `intent/src/pir.rs` (two-server additive PIR), `coord/src/private_leg.rs`
(tests for a ZK-proved private leg bound to a joint turn id) `[READ first 40 lines of each]`. None is a
threshold or release primitive.

---

## 7. Lessons (item 6)

### 7.1 The retraction: "naming is faking"

- `GOAL-VERIFIED-SYSTEM.md:3-9`: "RETRACTED / SUPERSEDED 2026-07-09. This campaign declared its seven criteria
  'done' while resting on NAMED carriers (`StarkSound`, `RestHashIffFrame`, the faithfulness family) that are
  `class`/`def : Prop` assumed as hypotheses — which `#assert_axioms` cannot see." `[READ]`
- `HORIZONLOG.md:17446-17449`: "**'Naming IS faking' (ember).** `class StarkSound : Prop` is assumed 38× and
  instanced 0× ... `#assert_axioms` passes only because it never inspects typeclass hypotheses. That is the
  laundering mechanism." `[READ]`
- What was deleted: a `ZMod 5` "deployed effect-VM", a toy `circuit_sound` at `|F| = 5`, a definitional
  capability weld, a `by decide` security-level theorem `[READ HORIZONLOG.md:17436-17440]`.

### 7.2 The crypto floors were vacuous at deployed parameters

- `docs/PQ-CRYPTO.md:61-80`: `MSISHard` and `MLWESearchHard` are stated as "no short solution exists", which is
  false at compressing parameters (pigeonhole) and for any real public key (the secret key is the short
  solution), so theorems conditioned on them are vacuously true; `SchnorrDLHard` is trivially true on any
  finite group. "`#assert_axioms` cannot see this; a hypothesis is not an axiom." `[READ]`
- `docs/CLAIMS-LEDGER-vacuity.md` (2026-07-26) triages "the 98+ laundered security claims"; the commit body
  adds that the in-tree MSIS refutation is itself "at [id | 1] over ZMod 5 — a toy, despite
  `deployed_boolean_floor_refuted`'s name" `[READ commit e1f2771c6 body; ledger lines 236-246]`.
- `HashCR`, used as "the hash is injective", was "refuted at every compressing combine" and the exports
  conditioned on it deleted on 2026-07-24 `[READ metatheory/Dregg2/Crypto/RandomnessBeacon.lean:25-36]`. Every
  07-09 "reduces to HashCR" statement (XM-VRF, HashRand, the commitment leg of the threshold proofs) inherited
  that `[INFERRED]`.

### 7.3 The numbered forgeries (commits whose subject starts with SECURITY)

25 such commits `[RAN git log --grep='^SECURITY' | wc -l]`. The "five" tallied in commit `f00a10113`, "all
five invisible to ~15k green tests":

1. `8258de1c8`: the hybrid revocation attestation verified its ed25519 half non-strictly, so a small-order
   key gave "a UNIVERSAL FORGERY of the classical half". "The Lean PROVED a model of strict ed25519, the code
   USED non-strict, and NOTHING validated that the artifact matched the model."
2. `bac9e2b95`: "dregg-credentials default present()+verify() did ZERO crypto".
3. `e93d0f1c1`: "peer-exchange rule-5 was fail-OPEN (phantom cfg gate)".
4. `ca2bdab56`: "fold-delta verify never recomputed new_root — attenuation that ESCALATES returned Valid".
5. `f00a10113`: equivocation exhibits verified non-strictly against a key read out of the exhibit, so "a
   no-secret exhibit could SLASH an honest node".

Later: `0bd353ae5` (8th, the DKG slashing witness), `b7646fd28` (9th, the credential chain). The repair that
mattered was a tree-wide guard test that every first-party ed25519 verify is strict, with a named allowlist of
unaudited sites; the 8th forgery was item 1 on that allowlist `[READ commit bodies f00a10113, 0bd353ae5]`.

### 7.4 Places a PQ or security claim was weaker than stated

| # | Claim | What was true | Source |
|---|---|---|---|
| 1 | Hybrid finality survives a classical break | Re-verifiers trusted a self-carried ML-DSA key: "ZERO quantum security" | `[READ commit 8ad78e9df]` |
| 2 | Turn authorization is hybrid | ML-DSA key was carried in the authorization and not pinned to the cell; later enforced at the node while the doc still says default-off | `[READ docs/PQ-CRYPTO.md:191-215; docs/ASSESS-require-pq-enforcement.md:1-30, doc claims]` |
| 3 | "Every consensus authority artifact is hybrid-signed" (`docs/QUANTUM-AWARE-FINALITY.md:38`) | The equivocation exhibit that feeds slashing verifies only two ed25519 signatures against a key carried in the exhibit; `verify` never checks that key against the carried hybrid id and has no ML-DSA half. Whoever can forge ed25519 can frame an honest validator `[INFERRED]`. | `[READ blocklace/src/evidence.rs:99-120, 170-185, 216-241; RAN rg "pq_signature\|verify_hybrid\|ml_dsa" blocklace/src/evidence.rs → one comment line]` |
| 4 | Shielded pool is post-quantum | "the code/comments currently *claim* a post-quantum posture the deployed path does not have. That's a lie in the tree"; conservation runs on Ristretto Pedersen legs; a prover-supplied Merkle root was pinned to nothing | `[READ docs/DECISION-shielded-redesign-2026-07-20.md:8-12, 32-45]` |
| 5 | Verified FIPS 204 verify | Scalar model with an `rfl` lemma, later replaced | `[READ dregg-pq/src/mldsa.rs:13-25]` |
| 6 | Node runs verified PQ | Silent fallback to unaudited crates on three ordinary paths | `[READ dregg-pq/src/audit.rs:1-25]` |
| 7 | Adaptive threshold security formalized from "Unmasking TRaccoon" | Wrong paper; the theorem is an algebraic identity paired with the static statement | section 3.4 |
| 8 | Hermine threshold signature "verified to its irreducible line" | The paper's insecure naive design, no norm check, FNV challenge | section 3.2 |
| 9 | HashRand beacon, unbiasable | Plain commit-reveal; withholding unmodelled | section 5 |
| 10 | Validators have a per-epoch XMSS key tree | An opaque hash nobody verifies against | section 2.1 |
| 11 | Deployed XM-VRF / deployed HashRand / deployed Hermine signer (Lean file titles) | Crates with zero or one staged dependent | sections 2.2, 3.2, 5 |
| 12 | Council seal is information-theoretically hiding below K | Computational, and classical | section 6.4 |
| 13 | Owned-cell fast path with validator certificates | "it signed with a public key as its seed"; no honest certificate could ever assemble; deleted, not repaired | `[READ commit a9f75d8a4 body]` |
| 14 | FRI query sampling | `qidx = squeeze mod 2^logN` is "provably non-uniform" over an odd field: "the deployed FS query sampling is biased" | `[READ docs/reference/CRYPTO-EXCELLENCE-FRONTIER.md:66-71, doc claim in a file that labels itself HYPOTHESIS]` |

### 7.5 Process observations that explain the above `[INFERRED from git log dates]`

- `crypto-hermine`, `-tanuki`, `-traccoon`, `-xmvrf`, `-hashrand` and the Lean files that "refine" them were
  written between 2026-07-07 and 2026-07-09 and not touched afterwards except to fold them into the workspace.
- The parts that became real (byte-level ML-DSA and ML-KEM cores, the roster pin, the strict-ed25519 guard,
  the fhegg committee) each came from a measurement or an adversarial test, not from a goal file marked done.

---

## 8. What pqois should reuse, learn from, or avoid

| Item | Verdict | Reason |
|---|---|---|
| Identity = `H(classical_pk ‖ pq_pk)`, verifier supplies the enrolled key, id check before any signature check (`blocklace/src/finality.rs:822-853`) | Reuse the rule (with pqois's own key types) | It turned a roster lookup into a cryptographic pin and closed GAP #0. |
| One domain-separation context per signing surface (`BLOCK_PQ_CTX`, `HYBRID_PQ_CTX`) | Reuse | Stops a block signature replaying as a vote. A release share bound to (round, digest) needs the same. |
| Membership Join carries the new member's PQ key in the ordered payload (`blocklace/src/finality.rs:260-281`) | Reuse | Otherwise the committee cannot agree on the key at one point in the order. With hash-based keys this is where a Merkle root gets fixed. |
| Skip verification of an already-counted (block, voter) pair; never store or name a member on unverified bytes (`node/src/finalization_votes.rs:879-922`) | Reuse | Votes are re-gossiped and piggybacked many times; verify cost decided liveness. |
| Hold a derived signing key inside the object that owns the seed (`blocklace/src/signer.rs`) | Reuse | Two keygens per block was the measured default otherwise. For stateful hash-based keys the owner object is also where leaf state must live. |
| DKG ceremony as an on-chain object: round roots pinned by turns, deadlines, signed attributable messages, offence rules (`node/src/dkg_service.rs`, `federation/src/dkg_ceremony.rs`) | Learn the structure | Fits "chain-owned threshold keys". The crypto underneath is BLS and the broadcast was node-sequenced. |
| Resharing chain that keeps the group key across committee change; beacon tick = reveal then reshare (`sdk/src/beacon_cell.rs`) | Learn the structure | Same shape as "beacon derived from released keys"; here pairing-based and single-process. |
| Label-bound threshold seal (`sdk/src/council_seal.rs`) | Learn the interface | Seal to (key, label); opening is a threshold act on the label. pqtr has to supply a PQ construction with that interface. |
| `dice` `Hybrid` source: committed one-time key chain + external beacon + timeout finalization | Learn | The only randomness design in the tree that states its abort and grinding behaviour per source. |
| fhegg multi-process committee (`fhegg-fhe/src/bin/threshold_committee_party.rs`, `threshold/supervisor.rs`) | Learn from, as engineering | Enrolment, sealed envelopes, chunking past 8 MiB, naming a dead party. Its share-correctness proof is discrete-log based. |
| `crypto-xmvrf` | Rewrite if wanted, do not import | 642 lines; correct idea for a committed per-slot value; outputs fixed at keygen; not the paper's scheme. |
| ML-DSA-65 through Lean-extracted cores on the vote path | Avoid on the hot path | 376–1880 ms per verify, 146 s init. Keep an executable-spec differential in tests if wanted. |
| Per-signer list certificate with a redundant public key | Avoid | 5,357 B per signer. |
| `crypto-hermine`, `HermineHybridQC` | Avoid | Insecure construction, unsound verifier. |
| `crypto-tanuki`, `crypto-traccoon` | Avoid as code | From slides, reference parameters, uniform masks. |
| `crypto-hashrand` | Avoid | Not HashRand; commit-reveal with unhandled withholding. |
| `federation/src/threshold_decrypt.rs` | Avoid | The encryption key is public to submitters; dealer. |
| Circuit WOTS/XMSS | Avoid | 31-bit values. |
| Security statements whose hypothesis is "no solution exists" or "the hash is injective" | Avoid | False at real parameters; the theorem is then empty. State advantage bounds over bounded adversaries. |
| "Deployed X refines model" file titles for code with no caller | Avoid | Check callers before writing the word deployed. |
| Self-contained evidence verified against a key carried in the evidence | Avoid | Forgeries 5 and 8; and the exhibit is still classical-only. |

---

## 9. What contradicts or complicates the pqois sketch

1. "Hash-based votes and compact certificates": breadstuffs never had either. Its one hash-based signature was
   a name (section 2.1), and its certificate is a list. Nothing here supports assuming these are cheap.
2. "Threshold-release shares carried on locked votes": in breadstuffs a vote is re-emitted for 30 sweeps and
   8–19 votes ride every frontier message `[READ node/src/finalization_votes.rs:889-893]`. Anything attached
   to a vote is multiplied by that, in bytes and in verification time, unless dedup happens before verify.
3. "Accountability with an external judge": the constant-size exhibit covers only same-slot forks;
   different-sequence incomparable forks "cannot be checked from a constant-size exhibit"
   `[READ blocklace/src/evidence.rs:22-33]`. And the exhibit is not PQ (table 7.4 row 3).
4. "Owned objects need no total order": the owned-cell fast path was built, could not certify anything, and
   was deleted on 2026-09-30 `[READ commit a9f75d8a4]`. The consensus lane should say more; from the crypto
   side the point is that its certificate path was never exercised by an honest run.
5. "Chain-owned threshold keys": the only key that survives committee change is the BLS one. The lattice DKGs
   need every dealer online and have no proof of shortness.
6. "A randomness beacon derived from the released keys": the JF-DKG comment warns that a biased group key is
   harmless only while the key itself is not used as randomness `[READ federation/src/dkg.rs:55-70]`.

---

## 10. What I did not read

- Lean: `HermineTSUF.lean` beyond the `Forger` structure and the headline statement; `HermineHintMLWE`,
  `HermineDkg`, `Frost`, `ShamirPrivacy`, `ThresholdReduction`, `ThresholdForking`, `VRF`, `SortitionGame`,
  `RandomnessBeacon` bodies; `HashSigMerkleRegrounded`; the ML-KEM files (`MlKemDelta`, `MlKemFips203FullDim`,
  …); `Distributed/ThresholdDecrypt.lean`; `UcSignature.lean` past its header and banners. Statements about
  them that come from documents are tagged doc claim.
- Rust: `dregg-pq/src/hybrid_kem.rs` beyond its header and combiner; `cell-crypto/*` (stealth, note
  encryption, oblivious transfer, value commitments); `federation/src/threshold.rs` (hinTS wrapper) beyond its
  header; `hints/`; `tee-verify`, `tee-produce` (only the audit document's first 30 lines); fhegg beyond the
  module headers named above; `pqvrf` body; `crypto-tanuki` and `crypto-traccoon` bodies; the wasm and
  light-client verifiers.
- Docs: `docs/deos/PQ-EVERYTHING-DREGG.md`, `docs/deos/RESHARING-CHAINS.md`, `docs/reference/KEM-DELTA-FRONTIER.md`
  past line 40, `FHEGG-MARKET-SCOPE`, `PRIVATE-MARKET-DEV-PLAN`, the `DESIGN-shielded-*` and `PLAN-shielded-*`
  files, `CORE-AUDIT.md` past line 40 (it is about a desktop layer, not cryptography),
  `DISCLAIMER-LEDGER-2026-08-09.md` (grep for PQ/threshold/beacon terms returned nothing), `audits/*`,
  `GOAL-HONEST-VERIFICATION.md`.
- `uc-crypthol/`: three Isabelle theories, 797 lines; I read one header. It is a June 2026 scaffold of an
  ideal ledger functionality with the realization theorem "stated, NOT proved"
  `[READ uc-crypthol/Dregg2_FDregg.thy:1-30, 219]`. Not PQ-specific.
- MLS: `rg -i "mls|treekem|ratchet"` over `*.rs` found no MLS implementation; transport confidentiality is the
  X25519 + ML-KEM-768 session KEM in `dregg-pq`.
- Papers: Hermine (2026/419) abstract, §1, Table 1, Thm 6.4 statement; TRaccoon (2024/184) abstract, §6
  opening, Thm 7.2 statement; Unmasking TRaccoon (2025/849) title and abstract only; HashRand (2023/1755)
  abstract, §2–3.1; XM-VRF (2026/052) abstract and introduction only; Raccoon (2024/1291) abstract only. I did
  not read any proof.
- I ran no code and no tests. Every "tested" above means tests exist in the tree.

## 11. Files added to paperbin / WANTED

None added to `~/paperbin` and nothing appended to `WANTED.md`. All six papers were already in the
ePrint mirror: `~/archive/IACR-eprint-mirror/2026/419.pdf`, `2026/052.pdf`, `2025/849.pdf`,
`2024/184.pdf`, `2024/1291.pdf`, `2023/1755.pdf`. Their `pdftotext -layout` output is in
`<scratch>`
(`e2026-419.txt` and so on). No web searches were made.
