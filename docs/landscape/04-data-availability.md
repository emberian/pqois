# 04 — Data availability and block dissemination (landscape sub-lane D)

Survey date: 2026-12-21. Tags: `[READ <source>, <where>]` I read that text; `[READ abstract]`;
`[SEARCH]` search-result snippet, page not opened; `[RECALL]` from memory, unchecked; `[INFERRED]` my
reasoning or arithmetic. Local paper paths are under `~/archive/IACR-eprint-mirror/` (written
`eprint YYYY/NNN`) and `~/paperbin/`. Fetched web sources are in the scratch directory listed
in section 10.

## 0. Answers in brief

1. Two problems are mixed under "data availability". **(a) Dissemination**: get a block's bytes to every
   validator of one chain fast, and let the protocol know enough of them hold it before it votes.
   **(b) Availability for outsiders**: convince someone who does not download the block that it was
   published. A chain needs (a). It needs (b) only if light clients, rollups or other chains are to
   rely on it without trusting its quorum, or if its own validators are to stop downloading everything.
2. For (a), the deployed state of the art is erasure-coded shreds with a Merkle root, sent once through
   a stake-weighted relay layer (Solana Turbine today, Rotor specified, Monad RaptorCast, Commonware
   `marshal::coding`). Every one of these is hash-based except for one leader signature per block or per
   32 to 64 shreds. Per validator the download is still the whole block; what coding changes is the
   leader's upload (from n·|B| to κ·|B|, κ = 2 to 3) and the latency (δ to 2δ).
3. The hash-only reliable-broadcast line (Cachin–Tessaro, AVID-M, DXR, MiniCast, Balanced CT) gives the
   same thing with proofs in asynchrony: about 1.5·n·|B| to 3·n·|B| total bytes, no signatures.
4. "Enough validators hold it" is established in one of three ways: reconstruct before voting; vote on
   a verified shard and nullify later if the block does not decode; or a separate certificate of
   availability (2f+1 or f+1 signatures on a digest) formed before ordering.
5. For (b), three families are deployed: sampling with fraud proofs (Celestia L1, hash-only), sampling
   with KZG validity (Ethereum PeerDAS, Avail), and committee-attested dispersal (EigenDA, Celestia
   Fibre, Espresso, 0G, Walrus, NEAR, Polkadot). The third family is not sampling: the outsider trusts
   a quorum's signatures.
6. Pairings are used only for KZG commitments and BLS certificates. Hash-based replacements exist for
   the first, and four are in production or specified in 2026: Celestia's square (Merkle plus fraud proofs,
   since 2023), Celestia Fibre (Reed–Solomon plus Merkle plus random-linear-combination checks, a ZODA
   derivative, mainnet release October 2026), Espresso's AVID-M over GF(2) (KZG VID removed November
   2026), and Ethereum's draft EIP-8479 (Merkle roots plus a STARK of Reed–Solomon membership).
7. Per-node cost that is sublinear in the data exists only for nodes that do not need the data:
   O(|B|/n) storage per node in dispersal with n nodes; a constant 1/8 of the blob data per node in
   PeerDAS as deployed; O(λ·√|B|) per sampler in the hash-only schemes (Celestia headers, the
   Hall-Andersen–Simkin–Wagner "Hash" scheme, ZODA); polylog(|B|) per sampler in FRIDA and KZG, each
   under the assumption that enough other honest samplers exist to reconstruct.
8. Every production DA layer ran below 40% of capacity in the one cross-protocol measurement I found
   (November 2025 to February 2026). Demand, not capacity, is the binding constraint, and no protocol
   slashes for withholding.
9. On 2026-12-06 the Ethereum Foundation warned that BN254 "should now be treated as insecure,
   including against classical, non-quantum attackers". EigenDA and 0G use KZG and BLS over BN254.
   Ethereum's own KZG is over BLS12-381 and is scheduled for replacement by "leanDA" after leanVM.
10. For pqois the cheapest complete answer to (a) uses hashes only and adds no certificate object. The
    open questions are when a validator may vote relative to holding data, whether availability is ever
    a transferable object, and whether to pay for (b) at all.

**The cold reader's question, answered directly.** A post-quantum chain can get a block to everyone who
needs it with Reed–Solomon shreds under a Merkle root, relayed once by the other validators, with one
hash-based or lattice signature from the leader on the block commitment (Quantumglow's design). Each
validator downloads about |B| and uploads about κ·|B| averaged over blocks; the cryptographic overhead
is one Merkle path per shred (192 B at 64 shreds per slice). It can convince everyone else in one of
three pairing-free ways. (i) Do nothing extra: an outsider who accepts the chain's finality evidence
already assumes at most f faulty validators, and then 2f+1 votes imply f+1 honest holders; cost zero,
trust equal to the consensus quorum. (ii) Sampling with fraud proofs: a two-dimensional Reed–Solomon
square with a Merkle root per row and column; a sampler downloads 2·√(|B|/share) roots plus a few tens
of shares with logarithmic proofs, and relies on one honest full node, a synchrony window, and enough
other samplers. (iii) Sampling with hash-based validity: FRIDA (commitment 150 to 500 KB, 4 KB per
sample, polylogarithmic), ZODA-style tensor checks (about 2·λ·√|B| per sampler, 8.7 MiB at 32 MiB of
data), or a Merkle root plus a STARK that the cells are a codeword (32 B commitment per blob, 224 B per
2,048 B cell, prover cost unmeasured). Details and sources follow.

## 1. Two problems, kept apart

| | (a) dissemination inside the validator set | (b) availability for outsiders |
|---|---|---|
| Who must be convinced | the n validators, who will hold the data anyway | a party that will never hold the data |
| What is proved | "at least f+1 honest validators hold enough to rebuild exactly one block for this commitment" | "enough of an encoding is public that anyone could rebuild exactly one payload for this commitment" |
| Usual evidence | receipt of bytes; votes; a signature quorum | random samples against a code commitment; or a quorum certificate |
| Trust | the consensus fault bound (f of 3f+1) | from "the same quorum" down to "enough honest samplers and one honest full node" |
| Per-node bytes | ≥ \|B\| if the validator executes | from O(1) openings to O(√\|B\|) |

What earlier notes already cover, not redone here:

- Hash-only erasure-coded dissemination in the Simplex family (DispersedSimplex, Simple-IT, Kudzu,
  Hydrangea, Quantum Chorus, Quantumglow) and its measured throughput:
  `~/dev/pqois/docs/prior-art/E-lit-mcp-simplex-sigfree.md`, lines 27, 128 to 132, 227, 316.
- DAG mempools and their certificates (Narwhal, Bullshark, Mysticeti, Autobahn lanes):
  `.../prior-art/D1-lit-blocklace-grassroots-dag.md`.
- Sizes of post-quantum certificates: `.../prior-art/F-lit-pq-certificates-accountability.md`, the table
  after line 124 (rows 1 to 14). Section 5.4 below reuses those figures.
- Hiding the payload in shreds (the Anza multiple-proposer gadget): E note lines 186 to 188; encrypted
  mempools: the L16 report named in the common brief.

## 2. Dissemination inside a validator set

### 2.1 Whole-block push and gossip

**How it works.** The proposer sends the block to peers, who validate and forward it over a gossip
mesh. Cost per node: one download of |B| plus forwarding to mesh peers, so total traffic is a small
multiple of n·|B|, and latency is several gossip hops.

**Ethereum.** Blocks travel over gossipsub; since Fusaka (mainnet 2025-12-03 21:49 UTC) blob data
travels as 128 data-column sidecars on 128 subnets instead of whole blob sidecars
[SEARCH, long excerpt of blog.ethereum.org/2025/11/15/checkpoint-7 (activation table), page not
opened; READ EIP-7594, Specification]. Blob transactions are gossiped in the execution-layer pool with all cell
proofs precomputed by the sender, "since proof verification is much cheaper than proof computation"
[READ EIP-7594, Networking]. Measured on mainnet for 2026-06-04: the spread between the first and last
of the 128 columns seen by the observer was median 159 ms, P90 249 ms, P99 567 ms, max 1,470 ms over
705 slots; 8 slots (1.1%) had at least one column never observed; the first column is typically seen
about 104 ms *before* the block itself [SEARCH, excerpt of observatory.ethp2p.dev/latest/column-propagation
and /block-column-timing; a measurement site run by Ethereum p2p researchers, pages not opened].
Reconstructing one blob with all its proofs takes "~100ms", which is why reconstruction does not help
on the critical path today [READ ethresear.ch/t/22762, B. Wagner et al., 2025-07-17, "Partial
reconstruction"].

**Bitcoin compact blocks (BIP 152, status Deployed).** A block is announced as a header plus 6-byte
short transaction identifiers (SipHash-2-4 keyed from the header, truncated to 48 bits); the receiver
rebuilds it from its mempool and asks only for what is missing. In high-bandwidth mode up to three
chosen peers push compact blocks before validating them. The BIP states its goal is bandwidth, with
latency as a side effect [READ github.com/bitcoin/bips bip-0152.mediawiki, Abstract, Motivation, short
ID section, Implementation Notes]. This is the only deployed technique here that makes block transfer
sublinear in |B|, and it does so by assuming the receiver already has the transactions.

**Erlay (BIP 330, status Draft as of 2026-12).** Transaction announcements are reconciled pairwise
with BCH-based set sketches (minisketch) over 32-bit short IDs instead of flooding INVs on every link;
the aim is announcement bandwidth of O(nodes) rather than O(nodes × connections)
[READ bip-0330.mediawiki, Abstract, Motivation, Short ID sketches]. The Erlay paper's figure of about
40% bandwidth saved is `[RECALL]`. Not deployed by default in Bitcoin Core to my knowledge `[RECALL]`.

**Pain.** Push is bounded by the proposer's uplink: "with 1,000 validators and a block size of 2MB, the
leader would need to upload approximately 2GB of data ... a bandwidth of 1 Gbps ... around 16 seconds"
[READ category.xyz RaptorCast post, 2025-05-01]. Commonware reports the same for its uncoded path:
"Even on multi-Gbps links, distributing a block this way can take hundreds of milliseconds"
[READ commonware.xyz/blogs/coding, 2026-02-20].

**Post-quantum status.** Nothing here depends on pairings. Peer authentication and block signatures
change with the chain's signature scheme; short IDs and sketches are keyed hashes.

### 2.2 Erasure-coded relay: Turbine, Rotor, RaptorCast, marshal::coding

**How it works.** The leader cuts the block into slices, Reed–Solomon (or fountain) encodes each slice
into packet-sized fragments, commits to them with a Merkle tree, and sends each fragment to a different
relay; relays forward. Any γ of Γ fragments of a slice rebuild it. The leader uploads κ = Γ/γ times
the block instead of n times.

**Solana Turbine (deployed).** Agave master, read 2026-12-21: `DATA_PLANE_FANOUT = 200`,
`MAX_NUM_TURBINE_HOPS = 4`, root distance at most 3 (layer 1 holds 200 nodes, layer 2 up to 200·201);
broadcast protocol is UDP; each forward-error-correction set is 32 data plus 32 coding shreds
("32:32 erasure coding batch"), Merkle-chained, with data and coding payloads of 1,203 and 1,228 bytes
[READ github.com/anza-xyz/agave turbine/src/cluster_nodes.rs lines 46-47, 613-627; ledger/src/shred.rs
lines 148-159; ledger/src/shred/merkle.rs lines 45-50]. The tree is shuffled per shred by stake
`[RECALL]`.

**Alpenglow's Rotor (specified, not deployed).** Votor, the voting half of Alpenglow, went live on
mainnet at epoch 1064 on 2026-10-21; Rotor is listed as a "later release, unscheduled" and Turbine still
carries block data [SEARCH, snippets of solana.com/upgrades/alpenglow ("Updated November 2026") and
solana.com/alpenglow; both pages sit behind a bot check and I could not open them]. From the whitepaper
v1.2 (`~/paperbin/2026-alpenglow-whitepaper-v1.2.txt`; I read §1.5, §1.6, §2.1, §2.2, §5.3,
§6.1 figure, §6.3 to §6.5):
- one relay layer: the leader sends shred i of each slice to relay i, sampled by stake for every slice;
  each relay broadcasts to all nodes, next leader first [§2.2];
- parameters in the paper's simulations: γ = 32 data shreds, Γ = 64 total, 200 ms block time, n ≈ 1,500
  assumed, "closer to n ≈ 750" in reality [Table 21, §6.3];
- Lemma 7: with a correct leader and κ > 5/3, Rotor succeeds with probability 1 as γ → ∞ (each relay
  fails with probability < 40% by Assumption 2); Lemma 8: latency at most 2δ, approaching δ for large
  κ; Lemma 9: with out-bandwidth proportional to stake every correct node receives block data at rate
  β_ℓ/κ, "up to the data expansion rate ... optimal" [§2.2];
- all messages are below 1,500 bytes and go over "QUIC-UDP or UDP with a pair-wise message
  authentication code"; sending 1,500 shreds at 1 Gb/s takes 18 ms [§1.5];
- simulated with Solana's stake distribution and measured inter-node latencies, leader in Zurich: the
  median node finalizes in roughly 110 ms and the last in under 200 ms [§6.5, Fig. 27]. These are
  simulations, without execution time.
- Vote traffic, separate from Rotor: 63.8 Mbit/s per node at n = 1,500 with BLS [§6.4; also E note
  line 59].

**Quantumglow's change to Rotor (the post-quantum version).** "existing post-quantum schemes feature
much larger signatures, which would themselves take up more than half of the MTU. Together with the
shred Merkle path, the cryptographic overhead would take more than two-thirds of the shred size." So
shreds carry the Merkle path but no signature, which "reduces the cryptographic overhead per shred from
256 B to 192 B"; the leader sends one signed block commitment at the end of the block, copied (not
coded) through the relays, and it counts as the leader's notarization vote. "Incorrect data slices are
only revealed at the end of the slot"; nodes use the predominant slice root and vote to skip on a
mismatch; a leader that equivocates must sign two block commitments [READ v1.2 §5.3, Fig. 16, 17].
With QUIC datagrams 1,160 B remain for payload, against 1,200 B for plain UDP [READ v1.2 §5.1].

**Monad RaptorCast (deployed with Monad mainnet `[RECALL: November 2025]`).** UDP; R10 Raptor code
(RFC 5053); a two-hop tree in which "each validator receives a number of packets proportional to its
stake and is responsible for then re-broadcasting those packets"; redundancy chosen from expected loss
and up to 1/3 non-forwarding stake, with factor (3S_T − 3S_L)/(2S_T − 3S_L) for leader stake S_L; each
packet carries 232 B of overhead (108 B header including a 65 B signature shared by 32 chunks, 24 B
chunk header, 100 B Merkle proof of five 20-byte hashes) and 1,268 B of data [READ category.xyz
RaptorCast post]. Validators reconstruct before voting ("reconstruct-first") [READ eprint 2026/2338 §1].

**Commonware `marshal::coding` (alpha, February 2026).** The proposer commits to all shards; each
validator verifies its shard against the commitment, relays it and votes to notarize; "Full block
reconstruction is deferred to certify", a second local decision that nullifies the view if the block
does not decode or is invalid. 50 validators in 10 AWS regions: about "14Mb/s" at ~300 ms view latency
with 4 MiB blocks, "17Mb/s" below 500 ms with 8 MiB blocks, using Reed–Solomon and BLAKE3
[READ commonware.xyz/blogs/coding]. (4 MiB per 0.3 s is 13 MiB/s, so the unit is megabytes
`[INFERRED]`.) Commonware also shipped a ZODA variant so that one shard proves a valid encoding; a
note dated 2026-09-30 says "ZODA is no longer provided by the Commonware Library" without giving a
reason [READ commonware.xyz/blogs/zoda; SEARCH excerpt of the code comments at
commonware.xyz/code/v2026.9.0/coding/src/zoda].

**Celestia Matcha (v6, CIP-38, mainnet late 2025 `[SEARCH]`).** Replaces "Celestia's existing
full-replication model" of block propagation to allow 128 MB blocks and a 512 square
[READ blog.celestia.org/matcha, 2025-09-09]. I did not read CIP-38 itself.

**Cost.** Leader upload κ·|B|. Each relay uploads its fragments to n − 2 nodes; averaged over slices a
node with stake fraction ρ uploads ρ·n·κ·|B| per block, so the average node uploads κ·|B| and a node
with ten times the average stake uploads ten times that [INFERRED from the proof of Lemma 9]. Each
node downloads between |B| (stops at γ) and κ·|B|. Hardware in the Alpenglow simulation: 1 Gbit/s
minimum uplink, 100 Gbit/s for the largest [§6.5].

**What it buys.** The leader bottleneck goes away; latency δ to 2δ; loss tolerance without
retransmission; fragments from several transports can be mixed ("scavenging encoded fragments from all
available platforms" [v1.2 §1.5]).

**Pain observed.**
- Solana, December 2020, about 6 hours down: a validator sent two different blocks for one slot through
  Turbine to different partitions; blocks were tracked by slot number, so the forks could not be
  repaired. September 2022, about 8.5 hours: a validator's primary and spare both produced blocks;
  fork-choice bug. February 2023, almost 19 hours: a custom shred forwarder emitted a block of almost
  150,000 shreds, deduplication failed, shreds looped, and block data fell back to the slower Repair
  path [READ helius.dev/blog/solana-outages-complete-history, a vendor's summary; the Solana
  Foundation's own post-mortems not opened]. All three are implementation faults around equivocation
  and flooding, not failures of erasure coding; they do show that an unsigned or weakly bounded relay
  path is a denial-of-service surface, which bears on Quantumglow's unsigned shreds.
- Stake-proportional relaying concentrates upload on the largest validators: on Monad's distribution
  (n = 200, largest validator 12.0% of stake) the heaviest validator relays about 24 times the average
  [READ eprint 2026/2337 §1].
- Fountain codes are not MDS. Shoup (October 2026) shows that designs which certify availability on
  2f+1 attestations and reconstruct later are insecure with R10 and RaptorQ: for RaptorQ at n = 3f+1 an
  empirical attack succeeds "at every tested f from 9 to 45"; Walrus's preliminary design and an early
  testnet used RaptorQ this way and switched to Reed–Solomon before mainnet; RaptorCast is not affected
  because it reconstructs first; "Reed–Solomon is often faster than, and never more than a small
  constant factor slower than, either R10 or RaptorQ" [READ eprint 2026/2338, abstract and §1, §5.5
  headings; I did not read the proofs].

**Post-quantum status.** Hash-only apart from the leader's signature. With unsigned shreds the overhead
is one Merkle path (192 B of ~1,200). With per-FEC-set signatures the scheme does not survive a 952 B
to 3,309 B signature per packet, which is why Quantumglow moves the signature to the end of the block.

**Strongest known version.** Rotor with PS-P relay sampling (failure probability curves in v1.2
Fig. 20) for the partially synchronous setting; for asynchrony, section 2.3.

### 2.3 Reliable broadcast and verifiable information dispersal (hash-only)

**How it works.** Cachin–Tessaro: the sender Reed–Solomon encodes M into n fragments under a Merkle
root; each party echoes its fragment to all; a party that collects enough fragments for one root
decodes, re-encodes, and checks the root, outputting ⊥ consistently if the sender cheated. AVID stops
before retrieval: parties keep only their fragment, and anyone can retrieve later.

**Results, with what each proves.**
- Cachin–Tessaro AVID (2005): n > 3f, asynchronous; "each of the n replicas eventually learns the
  entire message M in order to verify consistency", so dispersal costs at least n·|M|; storage |M|/k
  per replica is optimal [READ eprint 2024/685 §1, describing CT05]. Dispersal O(n|M| + κn² log n)
  [READ eprint 2022/775 §1].
- AVID-M (DispersedLedger, NSDI 2022) and Alhaddad et al.: dispersal O(|M| + κn²), retrieval
  O(|M| + κn log n), Merkle commitments only; invalid encodings are detected at retrieval by
  re-encoding [READ eprint 2022/775 §1 "Existing works"; the DispersedLedger paper itself `[RECALL]`].
- Alhaddad, Das, Duan, Ren, Varia, Xiang, Zhang (eprint 2022/775): AVID with total dispersal
  O(|M| + κn²), retrieval O(|M| + κn) per client, per-node storage O(|M|/n + κ), "only assumes the
  existence of collision-resistant hash functions", with a lower bound showing it is within O(κ) of
  optimal [READ abstract and §1].
- Das–Xiang–Ren and Alhaddad–Duan–Varia–Zhang (eprint 2021/777, 2022/171): hash-only reliable broadcast
  at O(n|M| + κn²); DXR's constant is 7n|M| and uses online error correction; 2022/171 lowers it
  [READ eprint 2022/171 abstract].
- MiniCast (Locher–Shoup, eprint 2024/571): reliable broadcast at 1.5·|m|·n + O(κn² log n), hashes only,
  4 rounds; the follow-up (eprint 2025/779) gets the same in 3 rounds, "essentially optimal (for
  3-round protocols with somewhat balanced communication)", and 2-round variants with signatures
  [READ both abstracts].
- Balanced CT and Balanced MiniCast (Shoup, eprint 2026/2337, October 2026): in a stake-weighted
  network give one fragment per validator and size the code by ν_θ, the smallest number of validators
  exceeding stake fraction θ. Maximum relay upload on Monad's distribution: 72.2·|M| for
  stake-proportional CT, 8.7·|M| for Balanced CT, 2.2·|M| for Balanced MiniCast; total relay traffic
  rises by a factor of about θn/ν_θ [READ abstract and §1].
- Commitment-free, information-theoretic: COOL (Chen, DISC 2021) and "Simple is COOL" (Abraham,
  Asharov, Chandramouli, eprint 2024/2036) give perfectly secure reliable broadcast and verifiable
  dispersal at O(nL + n² log n) with no hash at all, t < n/3 [READ abstract].
- With homomorphic commitments (not post-quantum): Semi-AVID-PR (Nazirkhanova, Neu, Tse, eprint
  2021/1544) disperses 22 MB to 256 nodes (85 adversarial) with about 70 MB total and 41 s
  single-thread on BLS12-381 [READ abstract]; Committing AVID (eprint 2024/685) detects a cheating
  dealer at dispersal time using vector plus polynomial commitments [READ abstract].
- Dispersal for a known committee that also supports sampling and local repair: Boneh, Neu,
  Nikolaenko, Partap, "Data Availability Sampling with Repair" (eprint 2025/1414), with locally
  correctable multiplicity codes and a new pairing-based multivariate commitment [READ abstract and
  first page of §1 only].

**Cost.** Total bytes between 1.5·n·|M| and 3·n·|M| for broadcast (everyone ends with M), or
O(|M| + κn²) for dispersal (everyone ends with a fragment of size 3|M|/n at k = f+1). Rounds: 3 to 4.

**What it buys.** Agreement on the payload without signatures and without timing assumptions; in the
dispersal form, per-node storage that falls as 1/n.

**Pain.** No deployment of pure asynchronous hash-only RBC for blocks that I found; the measured
systems are the Simplex-family ones in the E note (Dispersed-Simple-IT: about 61 MB/s at 50 nodes,
[E note line 227]). The deployed dispersal systems (section 3.3) all add a signature quorum.

**Post-quantum status.** Hash-only or unconditional. This is the cleanest post-quantum corner of the
whole piece.

### 2.4 Certificates of availability inside the set

**How it works.** Dissemination is separated from ordering. A validator broadcasts a batch, collects
signatures from peers that stored it, and the resulting certificate (a digest plus a quorum of
signatures) is what consensus orders. Narwhal uses 2f+1 signatures per DAG vertex; Aptos Quorum Store
uses a "proof of store"; Autobahn and Morpheus use per-validator lanes with f+1 "proofs of
availability" `[RECALL for Narwhal and Quorum Store; D1 note line 388 and 562 for the lane designs,
which "assume O(κ)-size threshold signatures"]`. Sui replaced certified Narwhal with uncertified
Mysticeti `[RECALL; D1 note]`.

**What replaces the signature quorum post-quantum.** Three options, sizes in section 5.4:
1. A plain list of hash-based or lattice signatures (f+1 or 2f+1 of them).
2. No object at all: make the availability statement part of the consensus vote. In DispersedSimplex,
   `marshal::coding` and Quantumglow a notarization quorum already implies that f+1 honest validators
   held a verified shard or the block. In the signature-free Simplex protocols the quorum is a local
   event, not a transferable certificate (F note line 208, "There is nothing to hold"; E note line 307).
3. Reliable broadcast of every batch (section 2.3), which the E note records as O(n³) bits per view
   when applied to every DAG vertex (line 298).

**Pain.** With BLS a certificate is 96 B plus a bitmap; that is why lane and DAG designs can afford one
per batch per validator. At n = 100 a list of f+1 = 34 WOTS-TS signatures is about 32 KB and of
ML-DSA-65 about 113 KB [INFERRED: 34 × 952 B and 34 × 3,309 B, per-item sizes from F note rows 1 and
3]. A design with one certificate per validator per round then spends megabytes per round on
availability evidence alone.

### 2.5 Mempool-to-block pipelines and transports

- **Gulf Stream (Solana).** Clients and RPC nodes forward transactions straight to the next few
  scheduled leaders instead of gossiping a mempool; ingress is QUIC with stake-weighted connection
  limits since 2022 `[RECALL; no primary source opened]`. It works because the leader schedule is known
  an epoch ahead. It gives up mempool-wide visibility and makes the leader the only holder of pending
  transactions; the L16 and L24 reports cover what that means for sealed transactions and sender
  anonymity.
- **QUIC versus UDP.** Alpenglow keeps every protocol message under one MTU and allows "QUIC-UDP or UDP
  with a pair-wise message authentication code", with channel keys from a key exchange; for the
  post-quantum version "ML-KEM-768 ... the ciphertext even fits into a single MTU-sized packet" and
  channels are reused for an epoch [READ v1.2 §1.5, §5.7]. Monad chose raw UDP over QUIC for block
  data: "QUIC introduces additional overhead of handshakes and encryption that outweigh the benefit"
  [READ RaptorCast post]. Turbine shreds are UDP [READ agave cluster_nodes.rs line 613].
- **DoubleZero.** A dedicated fibre network with multicast. Its own measurements: publishing a shred
  stream once into a multicast group was "approximately 2 to 3 milliseconds faster at the median" and
  "more than 10 milliseconds faster at P99" than unicast fan-out; across 66 measured corridors an
  average round-trip improvement of about 21.6% over public-internet paths (mid-June 2026); leader
  shreds via its Edge product reach subscribers "6ms faster on average" than other shred services
  [SEARCH, excerpts of doublezero.xyz/journal posts and Q2 2026 token holder update; vendor-reported,
  pages not opened]. Leaders publish shreds "both into Turbine and into the DoubleZero multicast group"
  [SEARCH, same]. The Alpenglow paper names DoubleZero and SCION as optional multicast providers
  [READ v1.2 §1.5].
- **Firedancer networking.** Kernel-bypass (XDP) packet handling and its own QUIC and shred tiles
  `[RECALL; nothing opened]`. I have no primary 2026 measurement.

### 2.6 What a validator set actually has to decide

Collected from 2.2 to 2.4, the designs differ on four axes:

| Axis | Options seen |
|---|---|
| Topology | gossip mesh; stake-weighted tree (Turbine, fanout 200); one relay layer (Rotor, RaptorCast); everyone echoes (CT, MiniCast) |
| Code | Reed–Solomon 32:32 or 32:64 per slice; R10 fountain; Reed–Solomon over the whole block with one fragment per validator |
| Authentication of fragments | signature per FEC set plus Merkle path (Turbine, RaptorCast); Merkle path only plus one signed block commitment (Quantumglow); Merkle path plus echo quorum (CT) |
| When a validator may vote | after reconstructing (RaptorCast/MonadBFT, Turbine replay); after verifying its own shard, with a later certify-or-nullify step (DispersedSimplex, `marshal::coding`); after an availability certificate exists (Narwhal family) |

## 3. Data availability for outsiders: sampling and DA layers

### 3.1 Sampling with fraud proofs: the original construction and Celestia's square

**How it works.** The block is arranged as a k×k square of shares, extended by Reed–Solomon in both
directions to 2k×2k, with a Merkle root per row and per column in the header. A light client samples
random shares with Merkle proofs. If a full node finds a row or column that does not decode to its
root, it broadcasts a fraud proof consisting of enough shares of that line. The client's guarantee is:
if I accept, then (given enough other samplers) at least one honest full node has or will have the
block, and if the encoding was wrong I would have received a fraud proof within the synchrony window.

**The paper** (Al-Bassam, Sonnino, Buterin, arXiv 1809.09044,
`~/paperbin/2018-al-bassam-sonnino-buterin-fraud-das-1809.09044.txt`; I read the threat
model, §5.4 to §5.7 and Table 1, not the state-fraud-proof half):
- Assumptions: no honest majority of block producers; at least one honest full node connected to each
  light client; a maximum network delay δ; "a minimum number of honest light clients to allow for a
  block to be reconstructed" [§3, threat model].
- Theorem 1: data is unrecoverable only if at least (k+1)² of the (2k)² shares are withheld. Theorem 2
  and Fig. 6: a client sampling 15 shares hits a withheld one with probability above 99%.
- Table 1, minimum number of light clients so that their samples jointly allow reconstruction with
  probability > 0.99: for k = 64, 4,516 clients at s = 5 samples, 1,129 at s = 20, 451 at s = 50; for
  k = 128, about 18,000 at s = 5 and 1,811 at s = 50 (column labels as extracted from the PDF text;
  the first column of the table lost its label).
- Selective share disclosure [§5.4]: a producer that answers sample requests one by one can satisfy
  "the first" c clients and then stop before the block becomes recoverable. Corollary 2 (standard
  model): soundness can fail for up to c clients. Corollary 3 (enhanced model): if "different sample
  requests cannot be linked to the same client" and arrive in uniformly random order, "for example by
  using a mix net", the producer cannot target clients.
- Fraud-proof size is O(√n) shares for a block of n shares, the reason for two dimensions [§5.3].

**Celestia L1 (deployed since 2023 `[RECALL]`).** 2D Reed–Solomon (k to 2k), namespaced Merkle tree roots per row
and column, bad-encoding fraud proofs [SEARCH, excerpts of the celestiaorg.github.io/celestia-app fraud_proofs and
networking spec pages, not opened]. Light nodes take 16 samples; about 100 validators
[READ chainscorelabs.com/reports/state-of-da-2026, Exhibit 1 and §9; a third-party measurement study
funded by the Web3 Foundation, see section 3.4]. 2025 to 2026 changes:
- Matcha (v6): maximum block 8 MB to 128 MB and square 128 to 512 in the software limits, the actual
  size "coordinated later via a community governance vote"; trusting period and light-node sampling
  window cut to 7 days; minimum pruning window 7 days + 1 hour; inflation 5% to 2.5%
  [READ blog.celestia.org/matcha].
- Square size raised 128 to 256 on 2025-12-03, capacity about 5.3 MiB/s; v9 on 2026-07-01 cut block
  time to about 3 s on 32 MiB blocks; in September 2026 Celestia's docs said Blobstream, its Ethereum
  bridge for data roots, is no longer maintained [READ chainscore report §7, §11].
- A second protocol, Fibre, that does not use sampling at all (section 3.3).
- Post-quantum plan (2026-12-04): circuit breakers now; ML-DSA-65 "in late Q1 2027" via CometBFT and
  the Cosmos SDK; ECDSA phase-out from v14 in Q3 2027. The post is about signatures; it does not
  mention the data square, which is already hash-based [READ
  blog.celestia.org/celestias-transition-to-post-quantum-cryptography].

**Cost.** Header carries 2·2k roots, so it grows as √|B|: at a 512 square that is 2,048 roots of about
90 B each, roughly 184 KB per block [INFERRED; the 90 B namespaced-root size is `[RECALL]`]. A sample
is one 512-byte share plus a logarithmic proof. Total redundancy 4× [chainscore Exhibit 1].
Reconstruction needs any (2k)² − (k+1)² + 1 shares, or k per line, line by line.

**What it buys.** Availability checks for light nodes under a dishonest validator majority, with only
hashes. Namespaced proofs let a rollup fetch just its own data.

**Pain.**
- Demand: mean utilization about 1.7% over November 2025 to February 2026; the largest demand event
  (80× the baseline for five days in December 2025) "consisted of large blobs posted at the minimum gas
  price" and did not move the median fee [READ chainscore §3, §7].
- Fraud proofs need an honest full node that re-encodes every block and a delay before a light node may
  trust a header. ZODA's authors describe the fraud-proof design as requiring "some nodes to
  redundantly recompute the encoding" and present ZODA as removing "the need for fraud proofs"
  [READ eprint 2025/034 §1, §6].
- Selective disclosure has no deployed mitigation that I found; Celestia's 2026 high-throughput path
  (Fibre) drops sampling for validator signatures.

**Post-quantum status.** Hash-only (SHA-256 Merkle trees), no trusted setup. Validator signatures on
headers are Ed25519 today.

**Strongest known version.** The same square with ZODA's check replacing fraud proofs (section 4.3).

### 3.2 Sampling with KZG validity: Ethereum blobs and PeerDAS, Avail

**How it works.** Data is the evaluation vector of a polynomial; the commitment is one group element;
each sample comes with a constant-size opening proof that it lies on the committed polynomial. No
fraud proof and no waiting period, at the price of pairings and a trusted setup.

**Ethereum, as of 2026-12.**
- EIP-4844 (2024): blobs of 4,096 field elements (2^17 bytes), one KZG commitment (48 B) each, all
  nodes download all blobs. A separate blob-gas fee market [READ eprint 2024/1362 §1 and parameter
  list for the sizes; the rest `[RECALL]`].
- PeerDAS (EIP-7594, Fusaka, 2025-12-03): each blob is extended 1D at rate 1/2 to 8,192 field elements
  in 128 cells of 2,048 B; column j of a block is cell j of every blob; nodes custody at least 4 of 128
  custody groups (`CUSTODY_REQUIREMENT = 4`), sample at least 8 (`SAMPLES_PER_SLOT = 8`), and any 64
  columns reconstruct everything [READ EIP-7594; consensus-specs fulu/das-core.md constants; eprint
  2024/1362 §3 parameter list]. "With the current parameters, this is 1/8 of the total data ... which
  can in the future be decreased to 1/16 or even 1/32" [READ EIP-7594 Rationale]. Security argument:
  with 10,000 nodes the probability of convincing 2% of them that withheld data is available is at most
  10^−20.04, and it is 1 for 1% [READ EIP-7594 Security Considerations]. Proofs of the cryptographic
  part: Wagner–Zapico in the algebraic group model (eprint 2024/1362) and then under the falsifiable
  ARSDH assumption (eprint 2025/1683) [READ both abstracts].
- Blob-parameter-only forks (EIP-7892): target/max 6/9 at Fusaka, 10/15 on 2025-12-09, 14/21 on
  2026-01-07; a third "is not a priority until blob usage ticks up" [SEARCH, long excerpts of blog.ethereum.org
  checkpoint-7 and checkpoint-8, pages not opened]. At 21 blobs of 128 KiB per 12 s that is 224 KiB/s
  maximum, 149 KiB/s at target [INFERRED; chainscore reports "Max MiB/s 0.22"].
- EIP-7918 (Fusaka): a reserve price, blob base fee ≥ `BLOB_BASE_COST` (2^13) × execution base fee /
  `GAS_PER_BLOB`, i.e. 1/16 of the execution base fee per unit of blob gas, because under the old rule
  the fee "can ... end up ... at 1 wei" and then needs "over an hour of near-full blocks" to recover
  [READ EIP-7918 Abstract, Motivation, Specification].
- Glamsterdam (enshrined proposer-builder separation, block-level access lists) activated on Sepolia
  2026-10-06 and Hoodi 2026-12-15; "The mainnet activation date has not yet been decided"
  [SEARCH, long excerpt of blog.ethereum.org/2026/12/01/glamsterdam-hoodi-reschedule].
- Next steps for sampling: RowDAS (EIP-8371, draft, proposed for Hegotá) adds row topics with
  cell-level messages so that reconstruction is not left to supernodes; its authors state "This EIP is
  not FullDAS. It does not introduce sub-linear (cell-level) sampling. The bandwidth requirement of
  sampling nodes is still proportional to the number of blobs" [READ EIP-8371 Abstract, Motivation,
  Rationale]. FullDAS (2D code, cell-level sampling, "200+" blobs) and SEACAST remain research posts
  [SEARCH, ethresear.ch/t/22477, /19529, /26167].
- Post-quantum replacement: section 5.2.

**Avail (mainnet since 2024 `[RECALL]`).** 1D Reed–Solomon per row at about 2× redundancy, KZG commitments, light
clients take 10 samples, 20 s blocks, 4 MiB per block, about 100 validators [READ chainscore Exhibit 1,
§9]. Commitment generation takes "between 200-400ms"; the roadmap to "10GB blocks" has validators
themselves act as samplers of blob commitments checked at the mempool [READ
blog.availproject.org/scaling-to-10gb-infinity-blocks]. A pull request "Add FRI-based commitment
scheme" (header supports both KZG and FRI, switchable by a runtime constant) was merged on 2026-01-21
[READ api.github.com/repos/availproject/avail/pulls/790]; the FRIVail paper is in section 4.5; a
December 2026 news item says FRIVail and Infinity testnets are live, not mainnet [SEARCH].

**Cost per node.** PeerDAS: 8 of 128 columns, 1/16 of the extended data, 1/8 of the blob bytes, plus a
48 B commitment per blob in the block and a 48 B proof per 2,048 B cell (2.3%) [INFERRED from the
parameters]. This is a constant fraction, not sublinear. The 2D analysis in section 4.6 says what
would make it sublinear.

**What it buys.** Immediate validity of samples (no fraud-proof window), constant-size openings,
homomorphic commitments that allow reconstructing proofs.

**Pain.**
- 2025-12-04, hours after Fusaka: Prysm nodes exhausted resources replaying states for attestations
  that referenced a previous-epoch block root; 42 epochs affected, 248 of 1,344 slots missed (18.5%),
  participation as low as 75%, about 382 ETH of attestation rewards missed. The cause was attestation
  validation, not PeerDAS, but it happened at the fork that shipped it [SEARCH, long excerpt of
  prysm.offchainlabs.com/docs/resources/mainnet-postmortems, the team's own post-mortem; page not opened].
- Demand below capacity: average 4.48 blobs per block from 2026-01-07 to 2026-12-02 against a target
  of 14 (32%); 6.27 in November 2026; 4.4% of blocks reached the target [SEARCH, long excerpt of blog.stake.fish
  fusaka-one-year-later; a staking operator's analysis of chain data, page not opened].
- Pricing set by the floor: "In 89% of blocks since Fusaka, the blob fee sat within 20% of the reserve
  price"; median blob fee about 790 gwei per blob since BPO2 [same source], i.e. about 6.3×10^−6 ETH
  per MiB [INFERRED].
- Reliance on supernodes for reconstruction, "a high burden on supernodes that scales linearly with
  blob count" [READ EIP-8371 Abstract].
- Trusted setup and pairing assumptions (section 5.1).

**Strongest known version.** PeerDAS with a 2D code and cell-level sampling (FullDAS), or the
locally-repairable design of eprint 2025/1414. Both still pairing-based.

### 3.3 Committee-attested dispersal (no sampling): EigenDA, Celestia Fibre, Espresso, 0G, Walrus, NEAR, Polkadot, committees

**How it works.** The publisher erasure-codes the blob, sends each committee member its chunks with a
proof that they belong to a commitment, collects signatures from a stake-weighted quorum, and posts
commitment plus signatures on a chain. An outsider checks the signatures. Availability then rests on
the quorum: the outsider is told "enough members signed that an honest subset holding k chunks exists".

| System (2026 state) | Code | Commitment / chunk proof | Quorum and certificate | Retention | Deployed capacity, source |
|---|---|---|---|---|---|
| **EigenDA V2** (mainnet 2025-07-30) | Reed–Solomon, 8,192 chunks, any 1,024 rebuild (8×) | KZG over BN254 | "55% of stake by default"; BLS aggregate over BN254 checked by an Ethereum contract | chunks stored two weeks | "comfortably sustains 100 MB/s", average latency 5 s, P99 10 s; tested with 14 validators on Holesky for 60+ hours [READ eigenlabs.org/blog/eigenda-v2-core-architecture; BN254 for both: SEARCH excerpt of pqtracker.xyz/bn254/eigenda, a third-party summary citing the EigenDA integration spec and BLSSignatureChecker.sol; mainnet date INFERRED from "coinciding with Ethereum's 10th anniversary"] |
| **Celestia Fibre** (app v10 release for mainnet published 2026-10-07 [SEARCH, GitHub release v10.4.0]) | 1D Reed–Solomon over GF(2^16) (Leopard), 4,096 original + 12,288 parity rows, any 4,096 of 16,384 | SHA-256 Merkle tree over rows plus a tree over random-linear-combination values in GF(2^128), challenges by Fiat–Shamir ("RSEMA1D", a ZODA derivative) | signatures reach `floor(2 * total_voting_power / 3)`; Ed25519 consensus keys; rows assigned by voting power, cap 4,096 rows per validator; design "targets recovery from an honest, reachable subset ... using a one-third voting-power liveness parameter" | "Shard retention 4 hours"; "Fibre is not archival storage" | benchmark: 3.07 Tb/s average over 143 s with 120 validators on AWS, 2 GiB blobs, 1 s blocks, experimental branch; mainnet to start at 128 MiB blobs [READ celestia-app specs/src/fibre.md, fibre/README.md, pkg/rsema1d/SPEC.md §1 to §4; blog.celestia.org/celestia-fibre-hits-3-tb-s, 2026-10-01] |
| **Espresso** (proof-of-stake mainnet 2026-03-04, 100 nodes / 20 operators) | Reed–Solomon over a binary field (`reed_solomon_simd`) | Merkle (AVID-M, "whose name came after the DispersedLedger paper"); the KZG-based ADVZ and the first AVID-M dispersal objects were deleted from consensus on 2026-11-10, "leaving current GF2 dispersal" | HotShot quorum `[RECALL]` | set by node operators | block limit 5 MB; fee fixed at 1 wei per byte [READ EspressoSystems/espresso-network crates/vid/src/avidm.rs and avidm_gf2.rs module docs; PR #5533 [SEARCH excerpt of the pull-request description]; chainscore §4, §9, §11] |
| **0G DA** | 1,024×1,024 matrix of 31-byte elements extended to 3,072 rows | KZG over BN254 ("perpetual powers of tau") plus a Merkle data root | "More than 2/3 of the DA nodes sign"; BLS aggregate; quorums of 3,072 slots reassigned every ~8-hour epoch | reward lottery ("DA Sampling") pays nodes that still hold slices | "50 Gbps on the Galileo Testnet" (vendor claim) [SEARCH, long excerpt of docs.0g.ai da-deep-dive and concepts/da; pages not opened] |
| **Walrus** (mainnet 2025-03, storage, on Sui) | "Red Stuff": Reed–Solomon in two dimensions over an (f+1)×(2f+1) symbol matrix; 4.5× total | Merkle trees over slivers, a Merkle root over those as blob commitment | 2f+1 signed acknowledgements posted on Sui as the availability certificate | paid storage epochs | 95 storage nodes in 17 countries, 1,000 shards, 686 TB written by July 2026; reads of 135 MB blobs in under 5 s [READ sonnino.com/papers/walrus.pdf (CCS 2026 version), abstract, §1 to §3, parts of §7] |
| **NEAR DA** | Nightshade chunks, 1D Reed–Solomon among chunk producers (~3×) | Merkle | the chain's own consensus; blob is call data to a contract; no sampling | about 1.5 days (5 epochs) | max ~59 MiB/s across 9 shards; its one confirmed production user (RSS3 VSL) halted on 2026-04-24 [READ chainscore Exhibit 1, §3, §11] |
| **Polkadot ELVES** | 1D Reed–Solomon among validators (~3×) | Merkle trie | availability bitfields; "GRANDPA will not finalize a block whose data is not available" | 25 hours | 10 MiB × 100 cores per 6 s; about 26 of 100 cores engaged [READ chainscore Exhibit 1, §8, §9] |
| **Data-availability committees** (Arbitrum AnyTrust, StarkEx validium and similar) | none or replication | hash | k-of-n signatures by named members | by contract | `[RECALL; nothing opened]` |

**Cost per node.** A member stores its share: stake fraction × redundancy × |B| (EigenDA 8×, Fibre 4×,
Walrus 4.5×, AVID-M 3×). With n equal members that is O(|B|/n) each and a constant total. The
publisher does the encoding (Fibre: 0.9 s for a 2 GiB blob after NEON kernels; "Compared to KZG-based
protocols, Fibre processes data up to 881x faster" [READ both Fibre posts]).

**What it buys.** Throughput that scales with members instead of being capped by the slowest full
node; seconds-level confirmation; no light-client network needed.

**Pain.**
- The trust is a signature quorum. The benchmark report's summary: "No; trust the validator set" /
  "No; trust the committee" for light-client verification [chainscore §2].
- Reconstruct-later hazard with non-MDS codes (section 2.2, Shoup 2026/2338).
- EigenDA: after the 2026-12-06 BN254 warning a third-party tracker lists it as "Partially mitigated
  ... BN254 BLS stays, but only each rollup's own sequencer can post a certificate", with "No
  statement, release or advisory from Eigen Labs by 7 Dec" [SEARCH, long excerpt of pqtracker.xyz/bn254/eigenda,
  dated 2026-12-07]. Mantle left EigenDA in April 2026 [chainscore §11].
- Fibre keeps data for 4 hours; Walrus needed a multi-stage epoch-change protocol for churn.
- Stake-proportional assignment gives the largest members the most data to serve (Shoup 2026/2337 §1
  names RaptorCast, EigenDA and Walrus).

**Post-quantum status.** The dispersal itself is hash-only in Fibre, Espresso (current), Walrus, NEAR
and Polkadot, and KZG-based in EigenDA and 0G. The certificate is classical everywhere (BLS, Ed25519).
Replacing it is the certificate problem of section 5.4.

**Strongest known version.** AVID with the 2022/775 bounds plus a verifiable encoding check at
dispersal time (ZODA-style RLC, as Fibre does), with a Reed–Solomon (MDS) code.

### 3.4 What the DA market looked like, measured

One cross-protocol measurement exists: Kumkar and Sarode, "State of Data Availability 2026" (Chainscore
Labs, 2026-10-15; DOI 10.5281/zenodo.23276229; window 2025-11-15 to 2026-02-14; funded by the Web3
Foundation, authors work in the Polkadot ecosystem). I read the web report in full; it is a third
party, not the protocols' own data.

| Protocol | Median $/MiB | Mean utilization | Max MiB/s | Retention |
|---|---|---|---|---|
| Polkadot ELVES | 5.3×10^−6 (covers execution too) | ~25.8% | ~167 (upper bound) | 25 hours |
| Ethereum blobs | 7.3×10^−3 | ~35% | 0.22 | ~18 days |
| Celestia | 0.02 | ~1.7% | 1.33 → 5.31 | 7 days |
| Espresso | 3.1×10^−9 (placeholder fee) | ~1.5% | 0.37 | operators |
| NEAR | 0.53 | ~0.18% | ~59 | ~1.5 days |
| Avail | 9.6×10^−3 | <1% | 0.21 | operators |

Its findings that bear on design: "Mean utilization was below 40% on every protocol"; "Ethereum's blob
price is now set by its fee floor"; annualized for retention NEAR costs about $129 per MiB and Celestia
about $1; "None of the six protocols slashes for withholding data, because withholding cannot yet be
attributed to a specific actor"; Polkadot's rule that finality waits for availability "is the most
direct mechanism observed". EigenDA and Fibre are not in the study. Fibre's own price formula is
`ceil(0.004 * (650000 + 45000 * ceil(upload_size / 262144)))` utia [READ specs/src/fibre.md], which is
0.00072 TIA per MiB plus 0.0026 TIA per blob [INFERRED].

### 3.5 Network-level attacks on sampling

- **Selective disclosure** (section 3.1): the cryptography says nothing about who else sampled. The
  formal version is *subset soundness*: an adversary that sees all queries and chooses which εn nodes
  to fool. PeerDAS's parameters are set for it, which is why 8 samples of 128 are needed where 1 would
  do if all nodes had to be fooled together: for 1D, k ≥ 2m/(nε) + log2 C(n, nε)/(nε); the C(n, nε)
  term is the price of adaptivity [READ ethresear.ch/t/22762, "Security Notion", "Number of samples",
  and the closed forms near the end; READ EIP-7594 Security Considerations].
- **Who serves samples.** PeerDAS ties custody to node identity and samples from peers; a node's
  "sampling horizon" is what its peers custody, and "large coordinated attacks of a dishonest majority
  (90%) are still a challenge" [SEARCH, ethresear.ch/t/20912 excerpt].
- **Enforcement.** Peer scoring on Ethereum, fraud proofs on Celestia, nothing attributable anywhere
  [chainscore §9].
- **Privacy.** Watkins, Mohnblatt, Jovanovic (eprint 2026/325) show "no secure DAS scheme can satisfy"
  a natural zero-knowledge notion and define eDAS over encrypted data [READ abstract]. Relevant to a
  chain whose block bodies are ciphertexts until release: availability of the ciphertext is what gets
  sampled.

## 4. Theory

### 4.1 Hall-Andersen, Simkin, Wagner, "Foundations of Data Availability Sampling" (eprint 2023/1079)

Read: abstract, §1, Table of Contents, §10 (Tables 1 to 3 and discussion). Not read: the proofs in
§6 to §9 and the appendices.

- Defines DAS as a primitive with completeness, **soundness** (enough accepting samplers' transcripts
  allow recovering some data) and **consistency** (at most one data string per commitment). "one light
  node alone cannot be convinced that the data is fully available".
- Introduces **erasure code commitments**: vector commitments whose openings are always consistent with
  some codeword ("code-binding"). A DAS scheme is an erasure code commitment plus an index sampler.
  KZG is one for Reed–Solomon.
- Four constructions: vector commitment plus SNARK (the "trivial solution"); **Hash**, from
  collision-resistant hashes in the random oracle model, using interleaved Reed–Solomon codes with a
  Ligero-style check; **HomHash**, from homomorphic hashes (discrete log); and polynomial commitments
  (Ethereum's, proved here in the AGM).
- Concrete sizes at 40-bit statistical reconstruction security [Table 3]:

| data size | Scheme | commitment | encoding | per query | samples to reconstruct | total |
|---|---|---|---|---|---|---|
| 1 MB | RS + KZG (rate 1/4) | 0.05 KB | 8 MB | 0.10 KB | 35,901 | 3.52 MB |
| 1 MB | Tensor + KZG | 27.84 KB | 32.3 MB | 0.10 KB | 46,315 | 4.50 MB |
| 1 MB | Hash | 256 KB | 4 MB | 2.00 KB | 899 | 1.80 MB |
| 1 MB | HomHash (Pedersen) | 80 KB | 4.01 MB | 5.67 KB | 343 | 1.94 MB |
| 32 MB | RS + KZG | 0.05 KB | 256 MB | 0.10 KB | 1,147,604 | 113 MB |
| 32 MB | Hash | 1,448 KB | 128 MB | 11.32 KB | 4,908 | 55.6 MB |
| 32 MB | HomHash | 452 KB | 128 MB | 32 KB | 1,760 | 56.3 MB |

  Assumptions [Table 2]: Hash needs only the random oracle and no setup; RS and Tensor need a q-type
  assumption, the AGM and a trusted setup. The Hash scheme's commitment and query both grow as
  √|data| ("the commitment contains L random columns of the codeword"), and it "avoids computationally
  expensive public key operations".

### 4.2 FRIDA (Hall-Andersen, Simkin, Wagner, eprint 2024/248) and its extensions

Read: abstract, §5 evaluation (Tables 1 and 2). Not read: the opening-consistency proofs.

- Proves that "any IOPP meeting an additional consistency criterion can be turned into an erasure code
  commitment", and that FRI meets it. Result: DAS "without a trusted setup and only polylogarithmic
  overhead", hash-only, in the random oracle model.
- Asymptotics [Table 1], D = data size: commitment λ²·log²D, per-sample λ·log²D, encoding D·λ·log²D,
  samples to reconstruct λ + D; against Hash: commitment λ√D, sample √D, encoding D.
- Concrete, rate 1/4, 128-bit field [Table 2]: D = 1 MB: commitment 255 KB, encoding 17.6 MB, 2.15 KB
  per query; D = 32 MB: 465 KB, 1,032 MB, 3.94 KB; D = 128 MB: 496 KB, 4,396 MB, 4.19 KB. The encoding
  is 32 to 34 times the data because every symbol carries its FRI opening; that is the cost.
- **Beyond unique decoding** (Mohnblatt, Wagner, eprint 2026/1055, May 2026; read in full except the
  proofs of §4.3): a new "opening-consistency with assign" property that does not depend on the unique
  decoding radius, satisfied by batched FRI under mutual correlated agreement. Commitment at D = 32 MB:
  rate 1/2, 735 → 671 KB; rate 1/4, 465 → 339 KB; rate 1/8, 395 → 232 KB; rate 1/16, 369 → 181 KB;
  rate 1/32, 363 → 152 KB; all other columns unchanged ("8.8% for rate 1/2 and ... more than 40% at
  rates 1/8 and below"). Concurrent DEEP-FRIDA (Yang, Zhang, Deng, Cybersecurity 2026) gets the same
  range with out-of-domain samples; the note says it has "a minor technical issue". The local copy is
  also at `~/paperbin/mohnblatt-wagner-frida-beyond-unique-decoding.pdf`.
- FoldDAS (Springer P2P Networking and Applications, 2026): the same idea over foldable codes, "field-
  agnostic" [SEARCH, abstract snippet only].

### 4.3 ZODA and the "accidental computer" (Evans, Mohnblatt, Angeris)

ZODA (eprint 2025/034, `~/paperbin/2025-evans-mohnblatt-angeris-zoda.txt`). Read: abstract,
§1, §3 overview, §4 costs and comparison, §6. Not read: the proximity proofs of §2 and §3.1.

- Construction: encode the data matrix by rows, commit to the rows with a Merkle tree, derive a random
  vector from the root, scale, then encode by columns. A node that samples |S| rows and |S| columns
  and checks one random-linear-combination identity is convinced "(a) ... the encoding was correctly
  constructed, and (b) ... is a unique encoding", and the sampled rows and columns are themselves
  usable for decoding ("zero overhead"). "requires no trusted setup and is plausibly post-quantum
  secure".
- Sample count: |S| = ⌈log p / log((1+ρ)/2)⌉; at rate 1/2, 17 for error 2^−7, 51 for 2^−20, 193 for
  2^−80. Sampler communication is dominated by 2·|S|·√(N·log2|F|) for N bits of data.
- Comparison [Table 1], per-node download / total network traffic / ratio of total to data size:

| Data | ZODA | 2D KZG, rows and columns | 2D KZG, single cells | interactive FRIDA |
|---|---|---|---|---|
| 32 MiB | 8.7 MiB / 137 MiB / 4.3 | 12 MiB / 271 MiB / 8.5 | 96 KiB / 1.6 GiB / 51 | 799 KiB / 27 GiB / 867 |
| 1 GiB | 48 MiB / 4.1 GiB / 4.1 | 70 MiB / 8.1 GiB / 8.2 | 461 KiB / 246 GiB / 246 | 1.1 MiB / 1.2 TiB / 1,219 |
| 1 TiB | 1.5 GiB / 4.0 TiB / 4.0 | 2.2 GiB / 8.1 TiB / 8.1 | 13 MiB / 7.4 PiB / 7,567 | 1.9 MiB / 2.1 PiB / 2,147 |

  The trade is explicit: small per-node downloads (KZG cells, FRIDA) cost the network orders of
  magnitude more total traffic for the same reconstruction guarantee, because most of what each sampler
  downloads is proof, not data.
- Deployments: Celestia Fibre's RSEMA1D is named after the three authors and uses the RLC idea in one
  dimension, checked by validators rather than samplers (section 3.3). Commonware shipped and then
  withdrew a ZODA shard check (section 2.2).

"The Accidental Computer" (eprint 2025/918,
`~/paperbin/2025-evans-angeris-accidental-computer.txt`; abstract and §1 read): the ZODA
tensor variation "act[s] as a multilinear polynomial commitment scheme over the data in a block", with
"zero prover overhead" for the whole block, so a succinct proof about the block's contents can reuse
the encoding the DA layer already computed. Ligerito (Novakovic, Angeris, eprint 2025/1187) is the
associated small polynomial commitment: 255 KiB proof and 1.3 s proving for 2^24 coefficients over a
32-bit binary field on an M1 laptop [READ abstract]. For a chain that wants both sampled availability
and hash-based proofs about block contents, this is the one line of work that makes the two share
their largest cost.

### 4.4 Sampling by coding: random linear network coding (Grundei, Vasudevan, Konwar, Médard, arXiv 2509.21586v2)

`~/paperbin/2025-from-indexing-to-coding-rlnc-das-2509.21586.txt`; read abstract, §1,
§2 overview, the protocol steps, parameter table. The claimer holds the uncoded data and answers each
sampler with a fresh random linear combination; the commitment is on the uncoded rows. One such sample
"can provide the same certainty about availability as approximately 73 samples from a ... r = 0.25
two-dimensional Reed–Solomon code"; for failure probability 10^−4 a verifier needs 33 samples of the RS
code and 1 RLNC sample when the field is larger than two bytes. The commitment is a Pedersen vector
commitment with an inner-product argument, so it rests on discrete log and is **not post-quantum** as
written; the claimer must hold all the data to answer. Ethereum's FullDASv2 post considers RLNC for
dissemination [SEARCH]. Replacing Pedersen by a lattice homomorphic commitment is the obvious open
step; I found no paper doing it for this scheme.

### 4.5 Other 2025 to 2026 results

- **FRIVail** (Srivastava, Avail, eprint 2025/2292, March 2026): one FRI-Binius proof per row plus an
  aggregation layer in three variants, a ZK proof of proofs, a "fully post-quantum construction that
  recursively applies FRI-Binius", and a KZG hybrid [READ abstract]. Search snippet: proofs "below
  300 KB" [SEARCH].
- **Lattice-based DAS**: "Lattice-Based Data Availability Sampling, Verified on a Smartwatch" (eprint
  2026/3410) claims the first lattice-based DAS [SEARCH, title and one line]. It is newer than the
  local mirror; I appended it to WANTED.md. Lattice Bingo (eprint 2026/2432) builds "a commitment
  scheme for two-dimensional linear codes based on the PowerBASIS assumption" for verifiable secret
  sharing, replacing "Reed–Solomon encoding and KZG commitments" [READ abstract]; it is an erasure-code
  commitment in the 4.1 sense, not yet a DAS scheme.
- **Repair**: eprint 2025/1414 (section 2.3); block circulant codes for PeerDAS (eprint 2026/708);
  locally recoverable DAS (eprint 2025/1851); TB-IOPP, a hash-based proximity proof for locally
  recoverable Tamo–Barg codes "tailored for authenticated distributed storage" (eprint 2026/3043)
  [READ abstracts only]. The last is the first hash-based proposal I saw that addresses local repair,
  which Reed–Solomon lacks.
- **Archives rather than payloads**: BORG (Alhaddad, Tromer, Varia, eprint 2026/1552) distributes an
  evolving authenticated log across weak maintainers with a sparse Merkle tree and linearly updatable
  coded storage [READ abstract and §1 first column].

### 4.6 How sublinear, exactly

N is the data size, n the number of nodes or samplers, λ the security parameter. "Per node" means
bytes one node must download to do its job.

| Construction | Per-node cost | Total across nodes | Assumption under which the saving is real |
|---|---|---|---|
| Full replication | N | n·N | none |
| Compact blocks | O(#tx · 6 B) + misses | — | receiver already holds the transactions |
| Erasure-coded relay (Turbine, Rotor, RBC) | N to κN down, κN up on average | about κ·n·N | none; saves leader upload and time, not per-node bytes |
| Dispersal / VID with n members (AVID-M, Fibre, EigenDA, Walrus) | (redundancy/n)·N + O(λ log n) | redundancy · N (3× to 8×) | a quorum of members is honest and keeps its chunks; the member does not need the data itself |
| PeerDAS as deployed | N/8 (8 of 128 columns of a rate-1/2 code) | n·N/8 | ≥ ~2% of 10,000 nodes cannot all be fooled; supernodes reconstruct |
| 1D column sampling, optimal k | max(1, (2m+30)/n) of 2m columns, so about 2N/n down to a floor of N/m | Θ(N) until the floor | n samplers all honest and unlinkable-or-subset-sound [ethresear.ch/t/22762] |
| 2D cell sampling (FullDAS, Celestia-style) | k ≈ 8mb/(nε) cells of 4mb, i.e. a fraction 2/(nε) of the extended data (4N), down to one cell plus proof | Θ(N/ε) | a fraction ε of n samplers suffices to reconstruct; cell-level networking exists |
| Celestia light node | 2·2k roots (Θ(√N)·λ) + 16 shares with log-size proofs | — | one honest full node; fraud-proof delay; enough samplers (Table 1 of 1809.09044) |
| HSW Hash | Θ(λ√N) commitment + Θ(√N) per sample | 1.8× data at 1 MB | random oracle; enough samplers |
| ZODA | ≈ 2·\|S\|·√(N log\|F\|), \|S\| = 193 at 2^−80 | ≈ 4·N | random oracle; (m+40)/80 independent samplers for a matrix side m |
| FRIDA | Θ(λ² log² N) commitment + Θ(λ log² N) per sample | hundreds to thousands × N | random oracle; many samplers |
| KZG cells | 48 B per blob + (cell + 48 B) per sample | 50× to 7,500× N for cell sampling | pairings, trusted setup, AGM or ARSDH |

Two things follow [INFERRED]. First, every sublinear row is conditional on the node not needing the
data and on other honest parties holding or sampling the rest; nothing here lowers the cost of a
validator that executes the block. Second, the per-node cost can be driven toward 1/n of the data only
if the sample unit shrinks with it, and then either the commitment (hash schemes: √N) or the total
network traffic (KZG cells, FRIDA: ×100 and more) pays. ZODA's table states this trade directly.
"Scale-free" in ember's sense would need the unit, the commitment and the traffic to stay flat
together; no construction I read does that.

## 5. Post-quantum status

### 5.1 What depends on pairings today

| Layer | Pairing-based part | Curve, setup | Source |
|---|---|---|---|
| Ethereum blobs / PeerDAS | KZG blob commitments and cell proofs; BLS attestations | BLS12-381; trusted setup ceremony `[RECALL]` | EIP-7594; eprint 2024/1362 |
| Avail | KZG row commitments | `[RECALL: BLS12-381]` | chainscore Exhibit 1 |
| EigenDA | KZG commitments; BLS operator signatures | BN254 | pqtracker summary of the EigenDA spec; Eigen Labs blog (KZG) |
| 0G DA | KZG "erasure commitment"; BLS aggregate | BN254, "perpetual powers of tau" | docs.0g.ai [SEARCH excerpt] |
| Espresso (until 2026) | ADVZ VID ("Polynomial VID", "KZG + vector") | — | chainscore Exhibit 1; removed from consensus code 2026-11-10 |
| Celestia L1, Fibre, Walrus, NEAR, Polkadot | none in the data path | — | section 3 |

KZG fails against a quantum adversary because binding rests on a discrete-log-type assumption in a
pairing group, and it needs a structured reference string whose trapdoor nobody may know. A forged
opening lets a producer show samplers cells that are not on any low-degree polynomial, which breaks
consistency (two different reconstructions) rather than secrecy.

BN254 is now a classical concern too: "BN254 should now be treated as insecure, including against
classical, non-quantum attackers ... Rollups, bridges and applications using BN254 proofs, on any
chain, should re-examine their defence in depth" [READ blog.ethereum.org/2026/12/06/bn254-security-warning,
J. Drake and A. Sanso]. The post gives no technical detail and I did not look for the underlying
result. Celestia's post of 2026-12-04 cites "recent guidance from the NSA to drop support for 256-bit
elliptic curve cryptography and adopt lattice-based cryptography" [READ]. I report these as the
organisations' statements; I have not seen the NSA document.

### 5.2 Stated migration plans

- **Ethereum.** "Data: Blobs switch to hash-based commitments" is one of three parts of the
  post-quantum programme [READ blog.ethereum.org/2026/11/23/pqai-0]. On 2026-12-08 the EF declared
  "war mode": post-quantum work "is now the top priority of everyone at the EF", with Hegotá targeted
  for mainnet in Q1 2027 for execution-layer protection [READ blog.ethereum.org/2026/12/08/pqai-2].
  The data part is last in line: "leanDA sampling ... comes after the L1 is PQAI ready, once leanVM is
  ready", with "leanVM ready, end Jul 2027" on a roadmap page that labels itself a "Review draft of 15
  December 2026 ... Not yet checked against published sources" [READ pq.ethereum.org/plan]. The
  concrete design is **EIP-8479, "Post-Quantum PeerDAS"** (draft pull request, created 2026-10-26, no
  fork assigned, authors Risitano, Coratger, Wambsgans, Wagner) [READ the draft at
  github.com/ethereum/EIPs pull 12604, commit 3df20cb: Abstract, Terminology, Constants, Cryptography,
  Blob Proof, Rationale, Security Considerations; not the execution-layer and sidecar sections]:
  - blob commitment = 32-byte Keccak Merkle root over the 128 cells of the rate-1/2 extended blob
    ("Blob-Local Merkle Trees", one tree per blob so cells can be seeded before the block is fixed);
  - a sampled cell (2,048 B) is authenticated by a 7-hash path, 224 B;
  - a STARK ("LeanDA", run in the Lean Ethereum stack and folded into the block's recursive proof)
    shows that each Merkle root was computed from an extended blob that passes "two probabilistic
    Reed–Solomon membership checks" at two Fiat–Shamir challenges, over the binary field
    GF(2^64)[Y]/(Y²+tY+1) (16-byte symbols, additive FFT domain);
  - "PeerDAS retains its existing column custody and sampling mechanisms";
  - stated limits: "The current security analysis does not establish the full targeted security level
    for this construction; however, no attack matching the weaker proven bound is currently known";
    "Merkle authentication paths increase bandwidth relative to KZG proofs"; and from the EF's own
    tracker, "Needs prototypes, bandwidth and proof benchmarks, and a completed guest specification"
    [READ pq.ethereum.org/briefs/eip8479, status of 2026-12-19].
  In the terms of section 4.1 this is construction (1), vector commitment plus SNARK, which the 2023
  paper called the trivial solution; what changed is that Ethereum will have a hash-based proof system
  in every block anyway.
- **Avail.** FRI commitment support merged into the node in January 2026; FRIVail paper (March 2026)
  includes a "fully post-quantum" variant; testnets reported in December 2026 [section 3.2]. I found
  no dated mainnet plan.
- **EigenDA.** No statement found as of 2026-12-07 [third-party tracker, section 3.3].
- **Celestia.** Data path already hash-based; signatures to ML-DSA-65 in 2027 [section 3.1].
- **Espresso.** Already moved its dispersal from KZG to Merkle over a binary field.

### 5.3 Hash-based alternatives, side by side

All assume a collision-resistant hash and, for the non-interactive ones, the random oracle model. No
trusted setup in any row.

| Scheme | Commitment | Opening per sample | Sampler work | Encoder / prover cost | Source |
|---|---|---|---|---|---|
| Merkle roots per row and column + fraud proofs (Celestia) | 2·2k roots, Θ(√N) | one share + log₂(2k) hashes | 16 samples; must wait a fraud-proof window; needs an honest full node | Reed–Solomon in two directions + hashing; no proof | 1809.09044; Celestia specs |
| Merkle root per blob + STARK of RS membership (EIP-8479 draft) | 32 B per blob (plus the block's STARK) | 224 B per 2,048 B cell | Merkle path; the STARK is verified once per block | unmeasured; needs leanVM | EIP-8479 draft |
| HSW "Hash" (interleaved RS, Ligero-style) | 256 KB at 1 MB; 1.45 MB at 32 MB | 2 KB at 1 MB; 11.3 KB at 32 MB | hash and small-field arithmetic | "only needs hash operations and arithmetic over small fields" | eprint 2023/1079 Table 3 |
| FRIDA (FRI as erasure-code commitment) | 255 KB at 1 MB; 465 KB at 32 MB (339 KB with the 2026 analysis; 152 KB at rate 1/32) | 2.15 KB; 3.94 KB | FRI query verification | encoding 17.6 MB for 1 MB, 1.03 GB for 32 MB; O(λ·D·log²D) | eprint 2024/248 Table 2; 2026/1055 Table 1 |
| ZODA (tensor code + RLC) | Merkle roots over rows and columns; the sampler's cost is the samples | 2·\|S\| whole rows and columns | 8.7 MiB at 32 MiB, 48 MiB at 1 GiB; about \|S'\|(\|S\|n + 2n log n) field operations | "essentially no incremental costs ... beyond those of the tensor encoding" | eprint 2025/034 §4, Table 1 |
| RSEMA1D (Celestia Fibre) | 32 B = SHA-256(row root ‖ RLC root) | assigned rows + Merkle proofs + RLC vector | RLC check over GF(2^128) per shard; done by validators, soundness "depends on the number of random samples verified by the application layer" | 0.9 s for a 2 GiB blob (ARM NEON) | celestia-app pkg/rsema1d/SPEC.md; Fibre benchmark post |
| WHIR / BaseFold / Ligerito as polynomial commitments | one Merkle root | WHIR: 63 KiB for degree 2^22 at 100 bits; Ligerito: 255 KiB for 2^24 coefficients | WHIR verify 360 µs | WHIR commit + open 1.2 s; Ligerito 1.3 s on an M1 | eprint 2024/1586 abstract; 2025/1187 abstract |
| FRIVail | header commitment + per-row FRI-Binius proofs | "below 300 KB" proofs | — | — | eprint 2025/2292 abstract; size from a search snippet |

Notes. (1) The WHIR-family row gives the size of an *evaluation* proof. Using such a scheme for DAS
needs the FRIDA-style argument that openings are code-binding; that is proved for FRI (and for batched
FRI beyond unique decoding), claimed for foldable codes in FoldDAS, and I found no proof for WHIR or
STIR. A local survey of the family is `~/paperbin/sok-hash-based-pcs-fri-basefold-stir-whir-2026-1367.pdf`
(not read for this piece). (2) Lattice-based options: HSW's HomHash needs a homomorphic hash and was
instantiated with Pedersen; a lattice instantiation, Lattice Bingo's PowerBASIS commitment for 2D codes
and eprint 2026/3410 are the candidates, none read beyond an abstract. The F note records a November
2026 quantum-algorithm manuscript bearing on some rank-1 Module-SIS instances (F note line 264); any
lattice DAS inherits that caveat. (3) Everything hash-based makes the sampler download more than KZG's
48 B per cell; the smallest per-sample overhead that is hash-only is a Merkle path (224 B in EIP-8479),
bought with a general-purpose proof.

### 5.4 What a certificate of availability costs without pairings

With BLS a 2f+1 certificate is one 96 B signature plus a bitmap (Alpenglow Table 22: 336 to 368 B per
certificate at n = 1,500). From the prior-art F note
(`~/dev/pqois/docs/prior-art/F-lit-pq-certificates-accountability.md`, table rows 1 to 14),
for 2f+1 = 67 / 199 / 667 signers at n = 100 / 300 / 1,000:

| Certificate | Bytes at n = 100 / 300 / 1,000 | Names a digest? | Assumption |
|---|---|---|---|
| List of ML-DSA-65 | 222 KB / 659 KB / 2.21 MB | yes | Module-LWE/SIS |
| List of Falcon-512 | 45 / 133 / 444 KB | yes | NTRU-SIS |
| List of WOTS-TS (w = 32), keys pre-exchanged | 64 / 190 / 635 KB; 96 / 285 / 955 KB for an outside verifier | yes | hash only, one-time key per (slot, type) |
| Bundle of 24 B reveals | 1.6 / 4.8 / 16 KB | no, the statement must be fixed in advance | hash only |
| QUASI attestation (d = 1) | 2.2 / 6.4 / 21.5 KB (128-bit), keys pre-held | yes | hash only; weak unforgeability (all honest signers sign one statement) |
| SNARK aggregate (Aerie over Falcon; Dovetail over ML-DSA; leanVM over leanXMSS) | about 62 to 102 KiB; 106 to 109 KB; 185 to 230 KiB, nearly independent of n | yes | lattice / lattice / hash |
| Threshold Raccoon | 12.7 KiB | yes, but interactive signing and no signer identities | MLWE/MSIS, dealer or DKG |

For an f+1 proof of availability (34 / 100 / 334 signers): WOTS-TS 32 / 95 / 318 KB, ML-DSA-65
113 / 331 KB / 1.1 MB, Falcon-512 23 / 67 / 222 KB [INFERRED from the per-signature sizes in F rows 1
to 3].

Consequences [INFERRED]:
- A design that issues one availability certificate per batch per validator (Narwhal, Quorum Store,
  Autobahn lanes) pays tens to hundreds of kilobytes per certificate where BLS paid under 400 B. At
  n = 100 with one f+1 WOTS-TS certificate per validator per round that is about 3.2 MB per round of
  certificates.
- An availability statement about a digest that consensus has already fixed ("the data of the block
  notarized in slot s") is payload-free, so the 24 B reveal row applies: 1.6 KB at n = 100 in-protocol.
  That needs the one-time commitments registered in advance, as in Quantumglow's final and skip votes.
- If the chain's ordinary votes already imply possession (section 2.4, option 2), the marginal cost of
  availability evidence inside the validator set is zero, and an outsider reuses whatever finality
  evidence the chain publishes (F note section on finality certificates for light clients).
- None of these certificates is evidence against anyone if the data later cannot be retrieved:
  withholding is not attributable (section 3.4). A validator that signed and then deleted its chunk
  looks the same as one that never answered.

## 6. What a monolithic L1 with a known validator set needs, and what sampling would add

**Needs, in any case (problem (a)).**
1. A binding commitment to the block body that every validator can check piecewise: a Merkle root over
   erasure-coded fragments. Hash-only.
2. A code that reconstructs from any f+1 honest validators' fragments. With n = 3f+1 equal validators
   and one fragment each, k ≤ f+1, so rate about 1/3 and total relay traffic about 3·n·|B| (CT) or
   1.5·n·|B| (MiniCast). It should be MDS (Reed–Solomon); the Raptor results in section 2.2 are the
   reason.
3. A rule for when a validator may vote. Either it has the whole block, or it has verified its own
   fragment and the protocol has a later step that either reconstructs or nullifies consistently
   (re-encode and compare roots, as in AVID-M), or the fragment check itself proves a valid encoding
   (ZODA-style). pqois orders first and executes later, and its block bodies may be sealed
   transactions, so validity of contents cannot be checked before the vote anyway; what the vote can
   attest is "I hold a verified fragment of a body with this root" [INFERRED from the working
   directions in the common brief].
4. Authentication of the proposer's commitment: one signature per block (hash-based one-time or
   ML-DSA), not per packet (Quantumglow §5.3), and MAC-authenticated links with ML-KEM-derived keys.
5. A repair path: request fragments by (slot, index, root) from any peer, checked against the root
   (Alpenglow §2.8, not read in detail).
6. Retention policy for bodies after execution.

It does not need: KZG, a trusted setup, a certificate of availability as a separate transferable
object, or sampling. Per-validator bytes are at least |B| down and about κ·|B| up; nothing in the
literature reduces that for a validator that executes.

**What offering sampled availability to outsiders would add (problem (b)).**
- For a light client or bridge that accepts the chain's finality evidence, availability already follows
  from the quorum assumption. Sampling adds a guarantee that holds when that assumption fails for
  data: a validator supermajority cannot finalize a block and withhold its body without samplers
  noticing. For a rollup or another chain posting data here, that is the difference between "a DA
  layer" and "a committee" in the sense of section 3.3.
- It is also the only known route to validators that do not download every block, which is where the
  1/n per-node costs of section 4.6 come from. Avail's roadmap and Ethereum's are both this.
- Costs: a larger header (Θ(√N) roots, or a 150 to 500 KB FRIDA commitment, or a per-block proof); a
  population of independent samplers (hundreds to thousands for the fraud-proof design, by Table 1 of
  the 2018 paper); a network path for sample requests that does not let the producer link them
  (section 3.5); someone able to reconstruct; and, for fraud proofs, a delay before a header is safe.
- A middle option that several 2026 systems chose (Fibre, EigenDA, Espresso, Walrus): keep the trust
  in the quorum, erasure-code so that each member holds 1/n of the data, and publish a certificate.
  It gives the storage saving without the light-client guarantee.

## 7. Options table

| Approach | Systems | Cost | What it buys | Pain observed | PQ status |
|---|---|---|---|---|---|
| Whole-block gossip | Ethereum blocks; Bitcoin | n·\|B\| total; proposer uplink-bound | simplicity | hundreds of ms to seconds at multi-MB blocks | signature scheme only |
| Compact blocks / set reconciliation | Bitcoin BIP 152 (deployed), BIP 330 (draft) | 6 B per transaction already in mempool | block transfer sublinear in \|B\| | needs a shared mempool; none with sealed or leader-direct transactions | keyed hashes |
| Erasure-coded relay, tree | Solana Turbine | κ·\|B\| leader upload; 2 to 3 hops; signature per 32:32 set | removes leader bottleneck | 2020, 2022, 2023 Solana outages around duplicate blocks and shred floods | Merkle + one classical signature per set |
| Erasure-coded relay, one layer | Rotor (not live), RaptorCast, `marshal::coding` | κ·\|B\| leader; δ to 2δ; upload ∝ stake | lowest latency | stake skew loads the largest validators; fountain codes unsafe if reconstruct-later | Quantumglow: Merkle path per shred (192 B) + one signed block commitment |
| Hash-only reliable broadcast / AVID | CT, AVID-M, DXR, MiniCast, Balanced CT; Simplex-family dispersal | 1.5 to 3·n·\|B\|; 3 to 4 rounds; or O(\|B\| + κn²) to disperse | agreement on payload with no signatures, in asynchrony | few deployments outside Simplex-family prototypes | hash-only or unconditional |
| Certificate of availability before ordering | Narwhal, Quorum Store, Autobahn lanes | one quorum certificate per batch | parallel dissemination, ordering on digests | Sui dropped certified DAG; certificate size post-quantum | 23 KB to 2.2 MB per certificate as a list, or a SNARK aggregate |
| Sampling + fraud proofs | Celestia L1 | Θ(√N) header; 16 samples; honest full node; delay | light-client availability under dishonest majority | 1.7% utilization; selective disclosure unmitigated; Blobstream unmaintained | hash-only |
| Sampling + KZG | Ethereum PeerDAS, Avail | 48 B commitment and proof; N/8 per node on Ethereum | immediate validity, tiny openings | supernode reliance; price at the floor; 32% of target used | pairings + trusted setup; replacement drafted (EIP-8479), Avail FRI |
| Sampling + hash-based validity | FRIDA, HSW Hash, ZODA, FoldDAS, FRIVail, EIP-8479 | 150 KB to 1.5 MB commitments or √N per sampler or a per-block STARK | pairing-free validity without fraud proofs | none deployed for sampling as of 2026-12 | hash-only, random oracle |
| Committee-attested dispersal | EigenDA, Celestia Fibre, Espresso, 0G, Walrus, NEAR, Polkadot, DACs | (redundancy/n)·\|B\| per member; quorum signature | throughput (100 MB/s claimed; 3 Tb/s benchmarked) | trust in the quorum; BN254 exposure (EigenDA, 0G); 4-hour retention (Fibre) | data path hash-only in Fibre/Espresso/Walrus; certificates classical |

## 8. Open variables for pqois

Each lists the options most worth keeping open and what would decide. None is picked.

**V1. When may a validator vote, relative to holding the block body?**
- (a) After reconstructing the whole body (RaptorCast with MonadBFT; Turbine).
- (b) After verifying its own fragment, with a certify-or-nullify step after notarization
  (DispersedSimplex, `marshal::coding`; hash-only via re-encode check).
- (c) After a fragment check that itself proves a valid encoding (ZODA-style RLC, as in Fibre).
- Decides: a latency measurement of (a) against (b) at the intended n and block size (Commonware's
  300 ms at 4 MiB and 50 nodes is the only number I have for (b)); whether the signature-free Simplex
  variant in the working direction tolerates a second local decision point (the E note's protocols
  would need to be checked for it); and why Commonware withdrew (c).
- Interaction: with sealed bodies, (a) buys nothing in validity checking; with release shares riding
  on COMMIT, a validator must not release for a body that later fails to decode, which constrains (b)
  (see the L19 timing report).

**V2. Topology and bandwidth balance.**
- One relay layer sampled per slice (Rotor); everyone echoes one fragment (Balanced CT / MiniCast);
  leader-to-all with coding only for loss.
- Decides: n and uplinks. Rotor's optimality lemma assumes out-bandwidth proportional to stake.
  **Conflict:** with no token staking there is no stake weight; with equal weights ν_{1/3} = f+1 and
  Balanced CT is plain CT, so Shoup's imbalance does not arise, but neither does Rotor's
  stake-proportional argument. A simulation at the intended membership would decide.

**V3. Code and commitment.**
- Reed–Solomon with a Merkle root (re-encode check on decode); Reed–Solomon with an RLC tree
  (RSEMA1D/ZODA); a two-dimensional square (if V5 is yes).
- Decides: whether V1 is (b) or (c), and whether the body's encoding should double as a polynomial
  commitment for hash-based proofs about the block (the "accidental computer" line), which matters
  only if pqois proves execution.

**V4. Is availability ever a transferable object?**
- No: votes imply possession and outsiders reuse finality evidence. Yes, as a list of hash-based or
  lattice signatures. Yes, as payload-free reveals on an already-fixed digest.
- Decides: whether dissemination is separated from ordering (multiple proposers or lanes each needing
  a proof of availability, 23 to 113 KB each at n = 100) and who the outside consumers are. **Conflict:**
  pairing-free rules out the 96 B BLS certificate that makes per-batch certificates cheap elsewhere.

**V5. Offer sampled availability to outsiders?**
- No (quorum trust). Fraud-proof square (hash-only, deployed, needs honest full node, delay, samplers).
  Hash-based validity (FRIDA-style, ZODA-style, or Merkle plus a proof the chain already produces).
- Decides: whether rollups or other chains are meant to post data here; whether validators are ever
  meant to stop downloading everything (the scale question); and whether a sampling population and an
  unlinkable request path will exist (the L24 anonymity report covers the path). The demand figures in
  section 3.4 are evidence against building it for external customers first.

**V6. Retention and who serves history.**
- Hours (Fibre 4 h), days (Celestia 7 d, Ethereum ~18 d), or archival with a BORG-style distributed log.
- Decides: what accountability evidence needs (the F note's unbonding-window retention of votes) and
  how late a client may sync.

**V7. Transaction ingress.**
- Gossip mempool with reconciliation; direct-to-leader forwarding; per-validator lanes.
- Decides: the encrypted-mempool design (L16) and sender anonymity (L24). Compact-block savings apply
  only if validators already hold the (sealed) transactions before the block.

**V8. Transport.**
- Single-MTU datagrams over UDP with per-link MACs (Alpenglow, Monad); QUIC datagrams; an optional
  multicast network.
- Decides: fragment sizing (a 192 B path in a 1,200 B shred is 16%), and measurements on the real
  validator links. DoubleZero's figures are vendor-reported.

## 9. What I did not read

- **Primary sources I could not open.** solana.com Alpenglow pages (bot check): the statement that
  Rotor is not live is from search snippets. The Solana Foundation post-mortems (I used a vendor's
  summary). The NSA guidance and the cryptanalysis behind the BN254 warning.
- **Left at `[SEARCH]`.** Ethereum p2p Observatory latency figures; DoubleZero measurements; 0G docs;
  Celestia fraud-proof spec pages; Prysm post-mortem and EF checkpoint posts (long excerpts, pages not
  opened); stake.fish blob analysis; FullDAS, FullDASv2 and SEACAST posts; FoldDAS; eprint 2026/3410;
  the Celestia v10.4.0 release note; Avail testnet news.
- **Left at `[RECALL]`.** Narwhal and Quorum Store certificate details; DispersedLedger's own numbers;
  Gulf Stream and Solana's QUIC ingress; Firedancer networking; Erlay's measured savings; data-
  availability committees; Monad's mainnet date; the namespaced-root size used in my header estimate;
  Avail's curve; Ethereum's KZG ceremony.
- **Papers read only in part.** Hall-Andersen–Simkin–Wagner: no proofs. FRIDA: no proofs. ZODA: no
  proximity proofs. Shoup 2026/2337 and 2026/2338: abstract and introduction, plus the Walrus history.
  Boneh et al. 2025/1414: abstract and half a page. Abstract only: 2024/1362 (plus its parameter list),
  2025/1683, 2026/708, 2026/325, 2025/2292, 2026/3043, 2026/1552, 2026/2432, 2024/685, 2021/1544,
  2022/171, 2022/775 (plus §1), 2024/571, 2025/779, 2024/2036, 2025/1187, 2024/1586, 2025/918 (plus §1).
  Not opened although extracted: 2019/1139 (Coded Merkle Tree), 2024/1299 (permissionless VID),
  2024/1189 (Espresso Tiramisu paper), 2025/1851, 2025/865, 2025/567, 2021/777, 2022/52.
- **Covered thinly.** Polkadot's availability design (only via the benchmark report); NEAR; 0G;
  committees; Aptos and Sui dissemination; Celestia CIP-38's propagation mechanism; EigenDA's actual
  usage (I have its claimed capacity only); Walrus pricing; Kadcast and other structured-broadcast
  proposals; block-propagation incidents outside Solana and the Fusaka Prysm event.
- **Not checked.** The Chainscore report's numbers against chain data; whether Fibre is active on
  Celestia mainnet (I have the release and spec, not an activation record).
- **Process note.** Free space on the data volume fell from 169 GiB to about 157 GiB while I worked.
  This lane's scratch directory is 11 MB, so the writer is elsewhere; I stopped downloading when I saw
  it.

## 10. Files

Written:
- `~/dev/pqois/docs/landscape/04-data-availability.md` (this file).
- Appended one line to
  `<scratch>`
  (eprint 2026/3410).

Added to paperbin:
- `~/paperbin/2026-danezis-et-al-walrus-decentralized-storage-ccs26-2505.05370.pdf` and
  `.txt` (the CCS 2026 version from sonnino.com/papers/walrus.pdf).

Scratch, `<scratch>` (11 MB):
- `txt/eprint-*.txt`: `pdftotext -layout` of 32 mirror papers (2019/1139, 2021/777, 2021/1544, 2022/52,
  2022/171, 2022/775, 2023/1079, 2024/248, 2024/571, 2024/685, 2024/1189, 2024/1299, 2024/1362,
  2024/2036, 2025/34, 2025/567, 2025/779, 2025/865, 2025/918, 2025/1187, 2025/1414, 2025/1683,
  2025/1851, 2025/2292, 2026/325, 2026/708, 2026/1055, 2026/1552, 2026/2337, 2026/2338, 2026/2432,
  2026/3043).
- `dl/`: EIP-7594, EIP-7892, EIP-7918, EIP-8371 and the EIP-8479 draft; `fulu-das-core.md`; BIP 152
  and BIP 330; Agave `cluster_nodes.rs`, `shred.rs`, `shred/merkle.rs`; Espresso `crates/vid` sources;
  Celestia `fibre.md`, `fibre_server.md`, `fibre/README.md`, `rsema1d/SPEC.md`; `walrus.pdf`; HTML of
  the Celestia, Ethereum Foundation, pq.ethereum.org, Eigen Labs, Commonware, Category Labs, Avail,
  Chainscore and Helius pages cited above.
- `txt/*.txt`: text of those pages. `search-01.txt` to `search-08.txt`: raw search output.
- `fetch.sh`, `strip.py`: the fetch helper and HTML stripper I wrote.
