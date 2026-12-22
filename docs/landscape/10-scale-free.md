# 10. Why chains are expensive, and which scale-free mechanisms keep a Byzantine guarantee

Survey lane J, written 2026-12-21. Design-space survey for pqois; nothing here is a decision.

Tags: `[READ <source>, <where>]` (I read that text), `[READ abstract]`, `[SEARCH]` (search-result
snippet, page not opened), `[RECALL]` (my memory, unchecked), `[INFERRED]` (my reasoning).
Downloaded sources are in the scratch directory listed under "Files"; a name such as `dl/brahms`
refers to a file there. Notation: n = number of nodes or validators, f = number (or, where stated,
fraction) of Byzantine nodes, T = transactions per second, D = diameter.

Neighbouring files: Byzantine-agreement protocol theory (Dolev–Reischuk, King–Saia, Algorand,
Snow as a protocol, asynchronous subquadratic agreement) is `02-consensus-scalable.md`; data
availability and erasure-coded dissemination is `04-data-availability.md`; membership admission
is `01-sybil-membership.md`. Consensus-free transfer and the owned/shared split are in
`../prior-art/D2-lit-consensus-free-async-exec.md`; the grassroots line is in
`../prior-art/D1-lit-blocklace-grassroots-dag.md`; post-quantum vote aggregation is in
`../prior-art/F-lit-pq-certificates-accountability.md`.

## 0. Answers in brief

The cold question: which parts of a chain's cost are logically necessary, which are artefacts
of everyone doing everything, and which scale-free mechanisms keep a real guarantee against
Byzantine participants?

1. **Necessary** (1.2): one execution of each transaction (or one proof of it); data stored with
   a constant-factor redundancy; for each object that can be double-spent, a quorum of the
   validators, or a random sample with a small failure probability, seeing each operation on it;
   agreement on what is global by nature (membership, parameters, objects with several
   distrusting writers); one signature per author per operation.
2. **Artefacts** (1.1, 1.3): every validator executing, storing and receiving everything (the
   factor n on execution, storage and bytes); a total order over operations that commute;
   everyone checking every signature; all-to-all voting without aggregation. Each has a known
   remedy (sampling, erasure coding, succinct proofs, partial order, aggregation, hierarchy), each
   remedy leaves a cost in place, and no deployed chain combines them with post-quantum
   primitives as of 2026-12.
3. **Mechanisms that keep a Byzantine guarantee at per-node cost of O(log n) or polylog(n):**
   sample-based reliable broadcast (constant fraction, static adversary, probabilistic; enough
   for owner-sequenced transfers) (2.8); almost-everywhere agreement on polylog-degree graphs
   (constant fraction, gives up O(t / log n) honest nodes) (2.3); recursive proofs (validity with
   no honest checker; availability and ordering not covered) (2.8); sampled audits and
   availability sampling (one honest checker per sample) (2.8); Byzantine-tolerant CRDTs (any
   number of Byzantine nodes, but only for operations that need no invariant) (2.7).
4. **Mechanisms that keep a weaker one:** Byzantine-resilient peer sampling holds below roughly
   20 to 40% of identities and needs identities to be scarce (2.2); GossipSub's scoring was
   defeated for liveness in a 2026 paper by a constant number of low-latency nodes (2.1);
   social-graph Sybil defences bound Sybils per attack edge under a mixing assumption that
   measurements did not support on trust-rich graphs (2.4); agent-centric ledgers detect a fork
   after the fact and do not prevent it (2.7).
5. **Mechanisms that keep almost none:** sampling dynamics (approximate majority, median rule,
   3-majority) tolerate about √n adversarial nodes, because √n is the size of the random
   fluctuation they rely on; the Snow family keeps safety against a constant fraction and fast
   liveness only against O(√n) (2.5). Classical gossip, SWIM, HyParView and DHTs tolerate
   crashes only (2.1, 2.3).
6. **Biology** (2.6): ant, bee and neural algorithms have proofs (Θ(log n) house-hunting,
   winner-take-all with O(log n) inhibitors) against noise, crashes and transients, with no
   adversary in the model. The fly brain's wiring is measured: mean degree 20.5 among 127,978
   neurons, diameter 13, and it fragments when its hubs are removed. A brain is not a replicated
   state machine and nothing in it requires exact agreement. What carries over is sparse,
   low-diameter wiring and inhibition for tie-breaking; what must be added is authentication,
   verifiability, non-equivocation and accountability, and non-equivocation is where the quorum
   or sample cost comes back.
7. **Locality** (2.9): conservation of supply and owner-sequenced transfers need no global
   order; a single order, membership change and multi-writer objects do; anything spanning two
   conflict domains pays an atomic commit.

## Part 1. The cost accounting

### 1.1 The baseline: where the n-fold multipliers come from

A replicated chain in its plain form is state-machine replication with n validators: one log,
every validator holds all of it and applies all of it. Write T for transactions per second, b for
bytes per transaction, c for the execution cost of one transaction and S for the state size. Then
`[INFERRED]` the system-wide costs are:

| Cost | Plain replicated chain | Why |
|---|---|---|
| Execution | n · T · c | every validator re-executes every transaction |
| Storage | n · (S + history) | every validator stores all state, and history unless pruned |
| Bytes received | n · T · b · (1 + duplication) | every byte reaches every node; gossip adds duplicates |
| Votes | n votes per block, each delivered to n nodes: n² deliveries per block | all-to-all voting |
| Ordering | one total order over all transactions | the log is a sequence, whether or not operations conflict |
| Signatures | n · T transaction-signature checks per second, n² vote checks per block | everyone checks everything |

Measured figures for deployed chains, to make the multipliers concrete:

- **Ethereum.** 823,366 active validators on 2026-10-22, down from 1,089,699 on 2025-08-01 after
  validator consolidation `[SEARCH: blog.stake.fish/ethereum-validator-consolidation-2026, a
  staking operator's analysis, not a primary source]`. Recommended hardware, EIP-7870 (Living,
  created 2025-01-26): full node 4 TB NVMe, 32 GB RAM, 4 cores, 50/15 Mbps; attester 4 TB NVMe,
  64 GB, 8 cores, 50/25 Mbps; local block builder 100/50 Mbps; the EIP records 15 Mbps upload as
  the minimum tested for attesters `[READ dl/eip-7870.md, Specification and Rationale]`. Measured
  gossip traffic of one instrumented beacon node (ProbeLab's Hermes, about 250 peers, more than a
  normal node, 2024): 700 to 800 KB/s out, about 200 KB/s in; about 42% of bandwidth was duplicate
  messages or control messages advertising them, and IHAVE advertisements alone were 23.4% of
  total bandwidth `[READ dl/probelab-bw.md = ethresear.ch topic 19952, whole post]`. Each active
  validator attests once per epoch of 32 slots, so at 823 k validators about 25,700 attestation
  signatures are produced per 12-second slot `[INFERRED from the validator count; the once-per-epoch
  rule is RECALL]`; they are BLS-aggregated in attestation subnets before wider broadcast
  `[SEARCH: ethereum.org attestations page]`. Mainnet gas limit: 60 M since November 2025
  `[RECALL]`; the Glamsterdam fork (enshrined proposer-builder separation EIP-7732, block-level
  access lists EIP-7928) was on Sepolia from 2026-10-06 and on Hoodi from 2026-12-15, with mainnet
  "expected 2027-01-26, date not yet confirmed" `[READ dl/glamsterdam.md = ethereum.org roadmap
  page, lines 18-126; SEARCH for the mainnet date]`.
- **Solana.** 654 validators at the Alpenglow genesis block, which was certified by 446 of them;
  Alpenglow's first phase (Votor) replaced TowerBFT at epoch 1064 on 2026-10-21 `[SEARCH:
  solana.com/upgrades/alpenglow; the page is script-rendered and I could not fetch its text]`.
  Hardware for the Agave validator: 12 cores / 24 threads or more at 2.8 GHz or faster, 256 GB RAM
  or more, separate NVMe drives for accounts and ledger; "for a staked node: at least 2 GBit/s
  symmetric connection is required, 10 GBit/s of available bandwidth is recommended" `[READ
  docs.anza.xyz/operations/requirements, hardware and network sections, fetched 2026-12-21]`.
  Before Alpenglow each vote was an on-chain transaction, "which can cost up to 1.1 SOL per day"
  per validator `[SEARCH: same page, snippet]`; that fee is a direct price on the vote multiplier.
- **Sui.** Suggested minimum for a validator: 24 physical cores, 128 GB RAM, 4 TB NVMe, 1 Gbps
  `[READ docs.sui.io/guides/operator/validator/validator-config, hardware paragraph]`. Validator
  count is on the order of 100 `[RECALL]`.
- **Bitcoin.** 23,169 reachable nodes in a crawler snapshot of 2026-12-21 `[SEARCH: btcnodes.io
  API snapshot shown in a search result]`. Block data is capped at 4 M weight units per roughly
  600 s `[RECALL: BIP 141]`, so a node receives at most about 6.7 kB/s of block data
  `[INFERRED]`. Bitcoin pays its multiplier in a different currency: every node does little, and
  the cost is the proof-of-work and the low T.

The pattern `[INFERRED]`: hardware per validator grows with T (Solana's 256 GB and 2 Gbit/s against
Ethereum's 64 GB and 50 Mbps), and total cost is that figure times n. Chains that raise T shrink n
or raise the hardware floor; chains that keep n large keep T low. Neither changes the product.

### 1.2 Which costs are logically necessary

Each line gives the part of the cost that the literature shows cannot be removed, and the
assumption under which that is so.

1. **Execution: once.** Somebody has to compute the state transition. Everybody re-executing is
   one way for a node to know the result is right; checking a proof, or checking a random sample
   of the work with a dispute path, are the others (1.3). The floor is T · c once, plus the cost of
   convincing the rest. `[INFERRED]`
2. **Storage: a constant-factor redundancy, not n.** To survive f lost or lying holders, data
   needs more than f holders, or an erasure code any k shares of which reconstruct. The floor is a
   small constant times the data (about 3 for f < n/3), with each node holding about 3/n of it
   `[RECALL: Cachin–Tessaro asynchronous verifiable information dispersal; details in
   04-data-availability.md]`.
3. **Non-equivocation: a quorum touch per conflict domain.** Preventing two conflicting
   operations on the same object (a double spend) needs every pair of deciding sets to intersect
   in a correct node. With n known nodes and f Byzantine, deterministic intersection needs sets
   larger than (n + f)/2, so Θ(n) nodes handle a digest of each such operation `[RECALL: Malkhi–
   Reiter Byzantine quorum systems]`. If a small failure probability is accepted, random samples
   of size O(log n) per node replace quorums, against a static adversary `[READ dl/1908.01738,
   abstract and section 2 model]` (2.8 below).
4. **Total order: only for operations that do not commute.** An operation whose outcome is the
   same in every delivery order needs reliable broadcast and no agreement: asset transfer with one
   owner per account has consensus number 1 (D2 §1.1); in database terms, a program has a
   consistent coordination-free implementation exactly when it is monotonic (the CALM theorem)
   `[READ dl/1901.01930, section on monotonicity and Definition 1; proof not read]`, and an
   invariant can be kept without coordination exactly when it is invariant-confluent (D2 §1.2).
   A sequence is logically needed for objects with several mutually distrusting writers, and for
   the chain's own configuration (membership, parameters).
5. **Agreement, where it is needed.** Deterministic Byzantine agreement needs Ω(f²) messages
   (Dolev–Reischuk; see 02). With randomisation and private channels, King and Saia get Õ(√n)
   bits sent per processor against an adaptive adversary controlling just under 1/3, in
   polylogarithmic time `[READ ~/paperbin/2010-king-saia-...-1002.4561.txt, abstract]`.
   So per-node cost that is sublinear in n is not ruled out even with everywhere agreement;
   what is ruled out is a deterministic protocol with o(n²) messages in total.
6. **Authentication: one signature per author per operation, one check per relying party.** The
   n-fold checking of each transaction signature is removed by a proof that the batch verified;
   the n² vote checks are removed by aggregation (1.3, item 5).

Summary `[INFERRED]`: the necessary part is one execution (or one proof), a constant-factor
redundancy of data, one quorum or one sample per conflict domain, and agreement on the things
that are global by nature. The factors of n on execution, storage and bytes, and the total order
over operations that do not conflict, are consequences of "everyone does everything". What the
removal techniques cost instead is in 1.3.

### 1.3 Ways to break the multiplier, the best result for each, and what each leaves

**1. Sampling.** A random subset does the work on behalf of everyone.
- *Committees for voting.* A committee of fixed size (thousands `[RECALL]`) is drawn from any n
  by a verifiable random function; this needs a VRF, a bound on adversarial weight in the base
  population, and an answer to an adversary who corrupts members once they are known (Algorand;
  see 02). The Byzantine fraction tolerated in the committee is below that of the population by
  a sampling margin.
- *Random audits of execution.* Polkadot's ELVES forms an auditing committee per block; the paper
  reports committees "in the order of tens or low hundreds" in expectation that adapt to network
  conditions, with security from the expected cost to the adversary of getting an invalid block
  accepted `[READ dl/eprint-2024-961, abstract; body skimmed for the escalation rule only]`. It
  needs at least one honest and online checker in each committee, a dispute path in which
  everyone re-executes, and a penalty for the backers of an invalid block.
- *Random checks of data.* Ethereum's PeerDAS (Fusaka, December 2025 `[RECALL]`): 128 columns, an
  honest node custodies at least 4 of 128 custody groups and samples at least 8 columns per slot
  `[READ dl/das-core.md, constants tables, lines 164-174]`.
- *Leaves untouched:* the sampled nodes still do the full work; the selection needs shared
  randomness and a global membership list; an adaptive adversary must be prevented from learning
  or corrupting the sample in time.

**2. Erasure coding.** Each node holds and forwards a fraction k/n of each block; any k shares
reconstruct. Owned by 04. *Leaves untouched:* total bytes sent are the block size divided by the
code rate; execution; and it needs a commitment binding the shares (KZG is pairing-based and not
post-quantum; Merkle commitments with fraud proofs or hash-based proximity proofs are).

**3. Succinct proofs.** One prover executes and proves; everyone else verifies in time that
does not depend on the computation, and with recursive composition (proof-carrying data) not on
the length of history either.
- Mina keeps a constant-size recursive proof of the whole chain, described by its documentation
  as "a constant blockchain size of only 22KB" `[SEARCH: docs.minaprotocol.com/glossary; design in
  ~/paperbin/bonneau-2020-mina-decentralized-cryptocurrency-at-scale.pdf, not re-read
  for this file]`. Its proof system is over elliptic-curve cycles and is not post-quantum
  `[RECALL]`.
- Ethereum's target for proving a mainnet block (Ethereum Foundation, 2025-07-10): latency at most
  10 s for 99% of blocks, on-premises capital cost at most 100,000 USD, power at most 10 kW,
  security at least 128 bits (100 accepted initially), proof size at most 300 KiB "with no trusted
  setups" `[READ dl/ef-rtp.txt = blog.ethereum.org/2025/07/10/realtime-proving, whole post]`.
  EIP-8025 (optional execution proofs: provers gossip signed proofs, verifying nodes check them
  statelessly, outside the consensus-critical path) was proposed for the Hegotá fork, the one
  after Glamsterdam `[SEARCH: eips.ethereum.org/EIPS/eip-8025 abstract and
  zkevm.ethereum.foundation blog]`. So as of 2026-12 proofs are not what Ethereum validators rely
  on for validity.
- *Leaves untouched:* the prover does much more work than one execution (the 10 kW figure is
  that cost for Ethereum's current load); the state changes still have to be published and stored
  by someone (a proof shows validity, not availability); which block is canonical is still an
  agreement problem; a prover that stops is a liveness fault. Post-quantum: hash-based proofs
  qualify, at hundreds of KiB per proof.

**4. Partial order and locality.** Order only what conflicts; send data only to those concerned.
D2 covers FastPay, Astro, Sui Lutris, Mysticeti-FPC, pod and Linera, and records that Sui removed
its consensus-free path from mainnet in January 2026 (D2 §2.4). The non-blockchain versions are
in 2.7. *Leaves untouched:* in the validator-set designs a supermajority of all validators still
signs every transfer, so the saving is the ordering wait and not the quorum (D1 §1.4); a
transaction spanning two conflict domains needs an atomic commit across them (2.9).

**5. Aggregation of votes.** n signatures on one message become one object. BLS aggregation is
what Ethereum and Solana's Alpenglow use and it rests on pairings, so it is not post-quantum.
Post-quantum aggregates are proofs that n hash-based or lattice signatures verified, of 60 to
230 KiB for 100 to 1000 validators (F §2, line 145). *Leaves untouched:* every validator still
signs; someone still checks each signature once (the aggregator, or the prover); the signer set
is an n-bit list; and with post-quantum schemes the aggregator's proving time is the new cost.

**6. Hierarchy and recursion.** Small groups decide locally and a higher level combines their
outputs: attestation subnets feeding aggregators, King–Saia's tournament of committees, sharding,
rollups (11), recursive proofs. For sharding, Avarikioti, Kokoris-Kogias and Wattenhofer show
that a sharded ledger "cannot scale under a fully adaptive adversary" and can scale to m shards
with n = c₀ · m log m under an epoch-adaptive one, and "only if the sharded ledgers create
succinct proofs of the valid state updates at every epoch" `[READ dl/1910.10434, abstract]`.
*Leaves untouched:* the root level is still agreed by everyone; each small group has a weaker
honest-majority guarantee than the whole, so groups need a sampling margin, rotation, or an
audit from outside the group.

What no technique removes `[INFERRED]`: (a) the bytes of a transaction have to reach enough nodes
to stay available, so total bandwidth is at least T · b times the redundancy; (b) for a
deterministic guarantee, each conflict decision is touched by Θ(n) validators, though each sees
only a digest and a vote; (c) the shared randomness, the membership list and the parameters are
global, and agreeing on them costs what agreement costs. Combining 2, 3 and 5, a validator's
per-transaction cost can in principle fall to a share of the bytes, one proof check per block and
one vote per block. No deployed chain runs that combination with post-quantum primitives as of
2026-12 `[INFERRED from the items above]`.

## Part 2. The mechanisms

Two readings of "scale-free" are kept apart in what follows. (i) *Per-node cost that does not grow
with n* (or grows as log n): this is what gossip, peer sampling, sample-based broadcast,
expander overlays and recursive proofs offer. (ii) *A scale-free network* in the network-science
sense, with a power-law degree distribution and hubs: such networks keep their connectivity under
random node loss and lose it quickly when the hubs are removed on purpose `[RECALL: Albert, Jeong,
Barabási, Nature 2000]`; the fly connectome shows the same asymmetry (2.6). Reading (ii) is the
wrong shape against an adversary who chooses whom to corrupt; the adversarial analogue is a
bounded-degree expander, where no node matters more than another (2.3).

### 2.1 Epidemic and gossip dissemination

**How it works.** Each node that learns an item forwards it to a few peers chosen at random or
from a maintained overlay. With fanout around log n an item reaches all n nodes in O(log n) rounds
with high probability; per-node cost per item is the fanout, independent of n.

**The classical results, and their fault model.**
- Demers et al. (Xerox PARC, PODC 1987) define anti-entropy (periodic pairwise reconciliation of
  whole databases, which always converges) and rumor mongering (a node stops spreading an item
  after it meets peers that already have it, which is cheaper and leaves a "residue" of nodes that
  never hear it), and back the second with the first; deletions need "death certificates"
  `[READ dl/demers, sections 1-2; the residue formula s = e^-(k+1)(1-s) is RECALL]`. Faults
  considered: crashes, message loss, partitions. Deployed on the Xerox Clearinghouse name service.
- Bimodal multicast (Birman et al., TOCS 1999): delivery is "bimodal": with high probability
  almost all correct processes deliver a message, with small probability almost none do, and
  the middle outcomes are vanishingly unlikely. "We do not consider Byzantine failures" `[READ
  dl/bimodal, line 497 and the failure-model paragraph at line 2590; analysis not read]`.
- SWIM (Das, Gupta, Motivala, DSN 2002): failure detection by random probing with indirect probes,
  and membership updates piggybacked on the probes. "Both the expected time to first detection of
  each process failure, and the expected message load per member, do not vary with group size"
  `[READ dl/swim, abstract]`. Crash faults only. Deployed in HashiCorp Serf/Consul memberlist
  `[RECALL]`.
- HyParView (Leitão, Pereira, Rodrigues, DSN 2007): a small symmetric active view (fanout + 1,
  kept over TCP, which doubles as the failure detector) plus a larger passive view used for
  repair; it "recovers from percentages of node failures as high as 90% in as few as 4 membership
  rounds" `[READ dl/hyparview, abstract and lines 89-106]`. Plumtree (same authors, SRDS 2007)
  sends payloads along a spanning tree embedded in that overlay and sends only digests on the
  other links, which repair the tree when a branch fails `[READ dl/plumtree, abstract]`. Crash
  faults only.

None of these tolerates a Byzantine participant `[INFERRED from the stated fault models]`: a node
that forges membership entries, floods, or silently drops is outside the model. They need no
cryptography at all.

**GossipSub.** The libp2p publish-subscribe protocol used by Ethereum's consensus layer and
Filecoin is the Plumtree idea (a mesh of degree D for eager push, digests to other peers for lazy
pull) with defences added in v1.1: a local, unshared score per peer built from time in mesh, first
message deliveries, mesh delivery rate, invalid messages, application score, IP colocation and
behaviour penalties; flood publishing; outbound-connection quotas; opportunistic grafting. The
evaluation ran with D = 8 (D_low 6, D_high 12) on Testground with Sybil-to-honest connection
ratios up to 40:1 and reports that v1.1 kept delivering under the eclipse, cold-boot and covert
flash attacks where plain GossipSub failed `[READ dl/2007.02754, abstract, sections 4-5 parameter
list, section 8 headings and figures' captions; I did not read the result plots in detail]`.
- *Formal analysis.* Kumar, von Hippel, Manolios and Nita-Rotaru built an ACL2s model endorsed by
  the GossipSub developers and use it to prove and disprove properties of the score function
  `[READ dl/2212.05197, abstract]`. Their finding, as I remember it, is that under Ethereum's
  configuration a peer can misbehave persistently in some topics without its score going negative
  `[RECALL]`.
- *Liveness attack through the score.* Li, Paramonov and Vonlanthen (arXiv 2611.03509, November
  2026): an adversary with "a constant number of geographically distributed nodes with a fixed
  latency advantage" takes over the first-message-deliveries term and separates a constant
  fraction of nodes from the honest mesh; about 3.5 minutes per target, done in parallel; the
  outbound quota is attacked separately under the assumption that attacker identities are about
  2% of the candidate pool; delivery through IHAVE/IWANT from non-mesh peers "remains possible"
  and static peers cannot be displaced `[READ dl/2611.03509, abstract, section 2.4 model,
  section 2.8 result summary and limitations]`. A score that rewards being fast is won by
  whoever is fastest.
- *Graph parameters.* Li, Albrecht, Armknecht and Karame (arXiv 2610.21526, October 2026) measure
  how many honest nodes still receive a message under adaptive corruption for Bitcoin-style
  random graphs, Polkadot's grid, GossipSub and Solana's tree dissemination, against the size of
  a BFT quorum: a random graph needs average fanout of at least 15 for up to 5,000 nodes, the
  common choices (8 as in Bitcoin, or ln n) are not enough, Solana's trees are bandwidth-efficient
  but "fragile under adaptive attacks", Polkadot's grid is robust at high bandwidth cost, and
  GossipSub is efficient and resilient but "highly sensitive to parameter choices" `[READ
  dl/2610.21526, abstract and introduction; the figures were not checked]`.
- *Cost in practice.* The 42% duplicate share in 1.1; GossipSub v1.2 added IDONTWANT to cut it
  `[RECALL]`.

**Bitcoin and Ethereum gossip.** Bitcoin: unauthenticated peers identified by IP address, eight
outbound connections and up to 117 inbound `[READ dl/eprint-2015-263, abstract]`, inventory
announcements followed by requests, compact block relay `[RECALL]`. Ethereum's execution layer
uses a Kademlia-derived discovery table to find peers `[READ dl/eprint-2018-236, abstract]` and
then floods to them `[RECALL]`.

**Eclipse attacks and what stops them.**
- Heilman, Kendler, Zohar, Goldberg (USENIX Security 2015): by filling a victim's address tables
  and waiting for a restart, "a botnet of 4600 bots can always eclipse a victim with at least 85%
  probability; this is independent of the number of nodes in the network", and 400 bots sufficed
  in tests; the countermeasures (deterministic eviction, more buckets, test-before-evict, feeler
  and anchor connections) went into bitcoind `[READ dl/eprint-2015-263, abstract and section 1;
  which release is RECALL (0.10.1)]`.
- Marcus, Heilman, Goldberg (2018): Ethereum nodes could be eclipsed "using only two hosts, each
  with a single IP address", because node identifiers were free to generate; countermeasures
  shipped in geth 1.8 on 2018-02-14 `[READ dl/eprint-2018-236, abstract]`.
- Erebus (Tran et al., IEEE S&P 2020): a large transit autonomous system makes itself the
  man-in-the-middle of all of a node's connections by patiently feeding it addresses whose routes
  cross that system, with no route hijack to detect `[READ dl/erebus, abstract]`. The defence is
  to choose peers by network path and not only by address prefix (Bitcoin Core's asmap)
  `[RECALL]`.
- Gethlighting (Heo et al., NDSS 2023): controlling about half of a node's 50 peer slots and
  applying a low-rate denial of service stops its chain growth for hours; estimated at 5,714 USD
  to target all Ethereum full nodes for 24 hours; a hotfix went into Geth 1.11.0 `[READ
  dl/gethlighting, abstract]`.
- What stops eclipse `[INFERRED from the four papers]`: (1) make identities costly or bound to
  something scarce (address diversity by prefix and by route, or a puzzle); (2) keep some
  connections that the adversary cannot displace (anchors, outbound-only, statically configured);
  (3) take peer-table randomness out of the adversary's control; (4) check liveness of what the
  table holds before evicting good entries. With a known validator list and authenticated direct
  links, a validator cannot be eclipsed by identity flooding at all; what remains is the network
  path (Erebus) and denial of service.

**Post-quantum needs.** Hashes and authenticated channels. GossipSub in Ethereum signs nothing at
the gossip layer `[RECALL: StrictNoSign]`; validity is the application's check.

**Strongest version.** For an open network: GossipSub v1.1 with tuned parameters, with the 2026
attacks as its known limits. For a known validator set: any overlay with enough fanout (the 15 of
Li et al.) or full mesh, since identities cannot be multiplied.

### 2.2 Byzantine-resilient peer sampling and membership

**The problem.** Sampling protocols (2.5, 2.8) need a stream of nearly uniform random peers. In
an open network Byzantine nodes try to be over-represented in everyone's view; if they succeed,
honest nodes are partitioned or eclipsed.

- **Brahms** (Bortnikov, Gurevich, Keidar, Kliot, Shraer, PODC 2008): gossip-based views of
  sublinear size (the paper's example is Θ(∛n)) with limited pushes, detection of push floods, and
  a second list of "history samples" produced by min-wise independent hashing over the stream of
  identifiers seen, which is uniform however biased the stream is. Proved: no partition of correct
  nodes with high probability, and each node's sample converges to uniform (Theorem 4.1, given the
  overlay stays weakly connected); the fraction of faulty identifiers in views converges to a
  fixed point that is below 1 for suitable parameters (Lemmas 5.1, 5.2) `[READ dl/brahms, abstract,
  section 4.1 theorem statement, section 5 lemma statements; proofs not read]`. Measured
  tolerance, as summarised by the AUPE authors: with 24% and 28% of nodes malicious, honest views
  hold 71% and 80% Byzantine identifiers; such protocols tolerate "typically never larger than
  30%" `[READ dl/aupe, introduction lines 92-104]`. Needs hashes and authenticated channels only.
- **BASALT** (Auvolat, Bromberg, Frey, Taïani, 2021): ranks candidates by hash against per-slot
  seeds and biases selection by IP prefix, so the adversary's weight is its share of address
  space and not its node count; samples contain malicious nodes in a proportion "very close to f,
  its theoretical optimum"; prototype run inside AvalancheGo on the live network `[READ
  dl/2102.04063, abstract and introduction]`. Assumes addresses are scarce, which is the same
  assumption Erebus attacks from the routing side.
- **SecureCyclon** (Antonov, Voulgaris, ICDCS 2023 `[RECALL venue]`): node descriptors become
  signed, single-use tokens; a node that reuses or clones one produces two conflicting signed
  objects, which any node can flood as proof, after which the offender is blacklisted by all.
  Simulations hold with 40% malicious nodes `[READ dl/securecyclon, abstract and the experiment
  summary lines]`. Needs a signature on every descriptor: with a post-quantum scheme that is
  kilobytes per descriptor exchanged `[INFERRED]`.
- **HAPS** (Pilet et al., 2020): Sybil-resistant sampling that exploits the hierarchy of network
  addresses `[SEARCH: hal-02965955 abstract; PDF fetch failed]`.
- **RAPTEE and AUPE**: use a minority of nodes with trusted hardware. AUPE (arXiv 2609.18563,
  September 2026) reports near-perfect resilience at 26% malicious nodes with 10% trusted nodes,
  in simulations of 10,000 nodes `[READ dl/aupe, abstract]`. Trusted hardware is an assumption
  pqois has not adopted.

**What they keep against Byzantine participants.** A bound on over-representation, for an
adversary below roughly a fifth to 40% of identities depending on the scheme, and only once
identities are scarce (addresses, signatures plus admission, or hardware). None gives a sample
that is unbiased against an adversary holding a third of the identities with hashes alone
`[INFERRED from the above]`.

**Deployed.** None of these is the membership layer of a major chain as of 2026-12 that I could
confirm; BASALT's AvalancheGo run was a prototype `[READ as above]`. Chains with staked or
listed validators sample from the on-chain list and so do not need the service for validators.

### 2.3 Structured overlays, small-world routing and expanders

- **Kleinberg's small-world theorem** (STOC 2000). On a grid where each node has one long-range
  contact chosen with probability proportional to distance^-r: for r = 2 (in two dimensions)
  greedy routing with only local knowledge delivers in O(log² n) expected steps (Theorem 2); for
  r < 2 any decentralised algorithm needs at least order n^((2-r)/3) steps, and for r > 2 at least
  order n^((r-2)/(r-1)) (Theorem 3) `[READ dl/kleinberg-swn, statements of Theorems 1-3]`. Short
  paths existing is not enough; they are findable only at one exponent. No fault model.
- **Chord and Kademlia.** O(log n) routing state and O(log n) hops per lookup; Kademlia's XOR
  metric and its preference for long-lived contacts `[RECALL; the Kademlia PDF I fetched did not
  extract to text]`. Deployed in BitTorrent's mainline DHT, IPFS and Ethereum discovery. Crash
  and churn tolerant; open to Sybil and eclipse attacks because identifiers are free (the Marcus
  et al. attack above).
- **S/Kademlia** (Baumgart, Mies, 2007): identifiers bound to a public key and made costly by
  crypto puzzles, lookups over d disjoint paths (a lookup succeeds if one path is free of
  adversaries), and signed messages `[READ dl/skademlia, abstract and section 4 formula
  description]`. Needs signatures and a puzzle; no proof against a targeted adversary.
- **Whānau** (Lesniewski-Laas, Kaashoek, NSDI 2010): a DHT built from random walks on a social
  graph. With n well-connected honest nodes it tolerates up to O(n / log n) attack edges
  regardless of the number of Sybil identities, with routing tables of O(√(kn) log n) entries for
  k keys per node and O(1)-hop lookups `[READ dl/whanau, abstract]`. Rests on the fast-mixing and
  sparse-cut assumptions of 2.4.
- **Awerbuch and Scheideler** (SPAA 2006): a DHT in which an adversary holding a constant fraction
  of the peers and choosing adaptively when its peers join and leave cannot gain a majority in
  any region; the tool is the *cuckoo rule* (a joining node is placed at a random point and the
  nodes near that point are evicted to new random points), which keeps every O(log n)-sized
  group honest-majority; overhead polylogarithmic `[READ dl/awerbuch-scheideler, abstract and
  the cuckoo-rule section's statement; proofs not read]`. Assumes a way to give a joining node an
  unbiased random position, and that the adversary cannot create identities freely. Later work
  showed the constants are poor at practical sizes `[RECALL: Sen and Freedman, "Commensal
  cuckoo", 2012]`.
- **Almost-everywhere agreement on sparse networks.** Dwork, Peleg, Pippenger and Upfal (1986)
  asked what agreement is possible when the communication graph has low degree; some honest
  nodes, surrounded by faulty ones, must be given up. Upfal (PODC 1992; Information and
  Computation 1994) showed a bounded-degree network on which a linear number of faults can be
  tolerated `[SEARCH: ScienceDirect abstract snippet; the ACM PDF was not retrievable]`, with a
  protocol that is not computationally efficient `[RECALL]`. Chandran, Garay and Ostrovsky (2010)
  give a polynomial-time protocol with t = αn corruptions, degree O(log^q n), and x = O(t / log n)
  honest nodes left out, and note that before their work the best efficient protocol tolerating a
  constant fraction needed degree n^ε and gave up x = μt `[READ dl/cgo, abstract]`. Information-
  theoretic; no cryptography.
- **A necessary condition.** Reliable communication between two nodes across a graph with f
  Byzantine nodes needs vertex connectivity at least 2f + 1 without signatures `[RECALL: Dolev
  1982]`. With signatures, a single honest path suffices for integrity and f + 1 connectivity for
  delivery `[INFERRED]`. A sparse overlay therefore cannot give *everywhere* delivery against
  f = Θ(n) adaptive corruptions: the adversary corrupts a node's neighbours. That is why the
  sparse results are almost-everywhere, and why the measurement of Li et al. in 2.1 counts how
  many honest nodes are still covered.
- **Random sparse committees for agreement.** King and Saia's protocol and its relatives use
  sampler graphs to assign nodes to committees so that almost all committees are representative;
  owned by 02.

**Post-quantum needs.** Kleinberg, Chord, Kademlia, Awerbuch–Scheideler, the almost-everywhere
results: none or hashes. S/Kademlia: signatures on every message and a puzzle. Whānau: signatures
on routing-table records.

### 2.4 Sybil defence from the structure of a social graph

**Idea.** Honest users form a graph of real relationships; an adversary can create any number of
identities but only a limited number g of edges to honest users ("attack edges"). If the honest
region mixes fast (a short random walk from an honest node ends at a nearly uniform honest node),
walks rarely cross the sparse cut, and a verifier can bound how many Sybils it accepts.

- **SybilGuard** (Yu, Kaminsky, Gibbons, Flaxman, SIGCOMM 2006): a verifier accepts a suspect if
  their random routes intersect; "if the number of attack edges is g and the route length is w,
  a node will accept at most g · w sybil nodes" `[READ dl/sybilguard, section 2 guarantee
  paragraph]`; with w about √n log n that is O(√n log n) Sybils per attack edge, for
  g = o(√n / log n) `[RECALL]`.
- **SybilLimit** (Yu, Gibbons, Kaminsky, Xiao, IEEE S&P 2008): O(log n) Sybils accepted per
  attack edge, for g = o(n / log n), which the authors show is within a log factor of optimal for
  this approach; they report that the graphs they measured were fast mixing `[READ dl/sybillimit,
  abstract and introduction]`.
- **SybilInfer** (Danezis, Mittal, NDSS 2009): Bayesian inference over walk traces, no closed-
  form bound `[RECALL]`.
- **SybilRank** (Cao, Sirivianos, Yang, Pregueiro, NSDI 2012): short power-iteration from trusted
  seeds ranks accounts; O(n log n) computation; deployed at Tuenti, where about 90% of the
  200,000 lowest-ranked accounts examined were fake, against about 5% for the user-report
  pipeline `[READ dl/sybilrank, abstract]`. This is a centralised operator ranking its own graph.

**What measurements supported.**
- Mohaisen, Yun and Kim (IMC 2010) measured mixing time on many social graphs by the second
  eigenvalue and by sampling: "the mixing time of social graphs is much larger than anticipated",
  so the schemes either accept more Sybils or admit fewer honest nodes than their analyses say
  `[READ dl/mohaisen-mixing, abstract]`. The slow graphs are the ones with strong, trust-bearing
  ties and community structure `[RECALL from the paper's body]`.
- Viswanath, Post, Gummadi and Mislove (SIGCOMM 2010): the schemes all work by ranking nodes by
  how well connected they are to the trusted node, that is, they find the local community around
  it; honest nodes in other communities are indistinguishable from Sybils, and networks with
  community structure are "inherently more vulnerable" `[READ dl/viswanath, abstract and
  introduction]`.
- Alvisi, Clement, Epasto, Lattanzi and Panconesi (IEEE S&P 2013): the property that separates
  honest from Sybil regions is conductance; universal defence is not attainable; "sybil defense
  should settle for a more limited goal: offering honest nodes the ability to white-list a set of
  nodes of any given size, ranked accordingly to their trustworthiness" `[READ dl/alvisi-sok,
  introduction]`.

**What is kept.** A bound of the form "Sybils accepted per attack edge", local to the verifier,
under a graph assumption that held on some measured graphs and failed on others. It is not a
bound on a fraction of a validator set, and attack edges are obtained by social engineering,
which scales with effort. Admission by vouching is treated in 01.

**Post-quantum needs.** Signatures on edges and on route registrations; hashes.

### 2.5 Dynamics-based consensus from statistical physics and population protocols

**The model.** n anonymous agents, each holding an opinion. In each step an agent looks at the
opinions of a few uniformly random others and applies a fixed rule. No identities, no memory of
who said what, a few bits of state. The adversary of this literature corrupts a bounded number of
agents, or rewrites the states of up to F agents per round.

| Rule | Result | Adversary tolerated | Source |
|---|---|---|---|
| Three-state approximate majority (states x, y, blank; an x meeting a y blanks it; a blank adopts what it meets) | consensus in O(n log n) pairwise interactions with high probability; the initial majority wins if its margin is ω(√n log n) | o(√n) Byzantine agents | Angluin, Aspnes, Eisenstat, Distributed Computing 2008 `[READ dl/aae-approx-majority, abstract and sections 1-2.1 summary]` |
| Median rule (take the median of own value and two random others) | "almost stable consensus" (from some round on, all but O(T) processes hold one of the initial values) in O(log n) rounds for a constant number of values, O(log m · log log n + log n) for m values | T-bounded adversary with T ≤ √n | Doerr, Goldberg, Minder, Sauerwald, Scheideler, SPAA 2011 `[READ dl/doerr-median, section 1 definitions and Theorems 1-4 statements]` |
| 3-majority (adopt the majority of three random opinions) | consensus on a valid opinion in time polynomial in k and log n for k ≤ n^α opinions | adaptive adversary changing o(√n) nodes per round | Becchetti, Clementi, Natale, Pasquale, Trevisan, SODA 2016 `[READ dl/1508.06782, abstract]` |
| 3-majority, tight | O(k log n) rounds, "even with a stronger adversary" | bounded number per round | Ghaffari, Lengler, PODC 2018 `[READ dl/1705.05583, abstract]` |
| Voter model (copy one random neighbour) | consensus in Θ(n) rounds on the complete graph; the winner is random in proportion to initial support | none: one stubborn agent wins eventually | `[RECALL]` |

**Why √n and not n/3.** Doerr et al. state the bound on T "is essentially tight as T = Ω̃(√n)
would not allow the median rule to stabilize any more w.h.p. because the adversary could keep two
groups of processes with equal values in perfect balance for at least a polynomially long time"
`[READ: the paper's text as quoted in the search result for the Dagstuhl copy, and Theorem 2 in
dl/doerr-median]`. The mechanism `[INFERRED]`: these rules leave a tie only through random
fluctuation, and the fluctuation of n independent samples is of order √n per round. An adversary
who can move √n opinions per round cancels it and holds the tie. Quorum protocols reach n/3
because they have three things the dynamics lack: identities (each node counts once and is known
to have counted), messages a third party can check (a node cannot tell different peers different
things without producing evidence), and decisions backed by a certificate that intersects every
other certificate. A sampling rule with unauthenticated answers lets each Byzantine node answer
every query in whichever way keeps the balance.

**The Snow family.** Snowflake and Snowball are the binary sampling dynamic (sample k, require
α agreeing answers) with a counter of consecutive successes β after which a node decides. The
whitepaper states the guarantees as: P1 safety with probability at least 1 − ε for parameters
chosen against a given f/n (the paper's example is k = 10, α = 0.8, and plots up to 20%
Byzantine); P2 termination with positive probability; P3 "Liveness (Strong Form). If f ≤ O(√n),
then the Snow protocols terminate with high probability in O(log n) rounds", and "when the
adversary surpasses O(√n) nodes, the worst-case number of rounds increases polynomially, and as f
approaches n/2 it approaches exponential convergence rates" `[READ dl/1906.08936, properties
P1-P3, the paragraph after Theorem 3, Lemma 5 statement]`. So the family keeps *safety* against a
constant fraction by never deciding without a long run of supermajority samples, and keeps *fast
liveness* only against the √n adversary of the dynamics literature. It needs a Sybil-resistant
sampling base (stake in Avalanche, the motivation for BASALT) and authenticated query channels.
- Amores-Sesar, Cachin and Tedeschi specified the Avalanche DAG protocol in pseudocode and found
  "a vulnerability that affects the liveness of the protocol" `[READ dl/2210.03423, abstract]`.
  Amores-Sesar, Cachin and Schneider analyse Snow's latency and security, "expose a design issue
  where the trade-off between these two is unfavorable", and propose a modification `[READ
  dl/2401.02811, abstract]`.
- As of 2026 the avalanchego repository has merged configuration that lets a subnet choose
  "either Snowman or Simplex" as its consensus (pull request 4870, merged 2026-03-04) `[SEARCH:
  GitHub PR page snippet]`. Whether and where Simplex is active on mainnet is for 02 to establish.
- IOTA's "fast probabilistic consensus" (Popov, Buchanan) made the sampling threshold a shared
  random number each round, so the adversary cannot know which balance to hold `[RECALL]`. That
  repairs the √n weakness with a common coin, which is itself a global object.

**Deployed.** Avalanche (Snowman on its chains). Population protocols are used in molecular
programming, not in ledgers `[RECALL]`.

**Post-quantum needs.** The dynamics need nothing. A Snow-style protocol needs authenticated
channels and a Sybil-resistant sampling base; a signed vote is needed only if decisions are to be
proved to third parties, and without that there is no accountability evidence.

### 2.6 Biological distributed algorithms with analyses

The fault model is the point of this section. Each result below is a theorem or a measurement
about a system whose components fail by noise, delay or death, and do not lie strategically.

**Ant house-hunting.** Ghaffari, Musco, Radeva and Lynch (PODC 2015) model Temnothorax colony
relocation: n ants, k candidate nests, synchronous rounds, an ant can search, or go to a nest and
count the ants there, or recruit (carry) another ant. They prove an Ω(log n) lower bound on the
time for all ants to agree on one nest, give an optimal O(log n) algorithm, and a simpler
O(k log n) algorithm in which each ant recruits with probability proportional to its nest's
population `[READ dl/1505.03799, abstract]`. Fault tolerance is listed as future work: "a small
number of ants suffering from crash-faults or even malicious faults, should not affect the overall
populations" `[READ same, discussion section near line 1630]`; it is not proved.

**Density estimation.** Musco, Su and Lynch (PODC 2016, PNAS 2017): anonymous agents doing
random walks on a grid estimate their density to within a small multiplicative error by counting
encounters, in a number of steps that "nearly matches what would be required to estimate density
by independently sampling grid locations", despite repeated collisions between the same nearby
agents; the analysis uses local mixing, and extends to network size estimation `[READ
dl/1603.02981, abstract]`. No fault model. An agent that fakes encounters, or one adversary
running many agents, inflates the estimate without limit `[INFERRED]`.

**Honeybee quorum sensing.** A swarm chooses a nest site by scouts that advertise sites with
dances in proportion to quality, and commits when the number of bees at one site crosses a
threshold. Seeley et al. (Science 2012) showed that scouts for one site deliver stop signals to
dancers for other sites, and that this "cross inhibition between populations of scout bees
increases the reliability of swarm decision-making by solving the problem of deadlock over equal
sites" `[SEARCH: PubMed abstract 22157081]`. Pais et al. (2013) analyse the same mechanism as a
dynamical system `[SEARCH: title and first line]`. The agents share one genetic interest; there
is no lying scout in the model.

**Cells.** Afek, Alon, Barad, Hornstein, Barkai and Bar-Joseph (Science 2011) read the fly's
selection of sensory organ precursor cells as a maximal-independent-set algorithm using one-bit
messages and no knowledge of degree `[RECALL]`. Noise-tolerant rumor spreading in anonymous
populations (Feinerman, Haeupler, Korman, PODC 2014) is cited by the house-hunting paper as the
route to handling noise `[READ dl/1505.03799, reference 8 and line 1603; the cited paper itself
not read]`. I found no immune-system-derived agreement protocol with a stated Byzantine
guarantee; Holochain's "immune system" (2.7) is a name for warrant gossip, not a result from
immunology.

**Neural leader election.** Lynch, Musco and Parter (ITCS 2017) define a stochastic spiking
network model and study winner-take-all: n inputs, n outputs, converge to exactly one firing
output among those whose input fires. With O(log_{1/θ} n) inhibitory neurons the network
converges in O(θ) expected rounds, or with O(θ) inhibitors in O(log_{1/θ} n) rounds, and they
prove a nearly matching lower bound for networks with at least log log n inhibitors, using
indistinguishability arguments from distributed computing `[READ dl/1610.02084, abstract]`. The
constructions are self-stabilising (they recover from any transient state) `[READ same, title and
the related-work paragraph near line 1051]`. Follow-ups by the same group cover similarity
testing, compression and short-term memory in the same model `[RECALL]`. The inhibitors are
single neurons that every output obeys: in distributed-systems terms, trusted coordinators.

**Sparse coding in fly olfaction.** Dasgupta, Stevens and Navlakha (Science 2017): the fly's
olfactory circuit computes a locality-sensitive hash. About 50 projection-neuron inputs are
expanded to about 2,000 Kenyon cells, each summing about 6 randomly chosen inputs; inhibition
then silences all but the top 5%; similar odours get overlapping tags `[SEARCH: PubMed text
29123069 for the 6 inputs and 5%; the 50 and 2,000 are RECALL]`. This is a data-structure result
(similarity search), not an agreement result.

**What is known about the wiring.** For the one complete adult brain with every synapse mapped
(Drosophila, FlyWire), Lin et al. (Nature 2024) report, at a threshold of 5 synapses per
connection: 127,978 neurons and 2,613,129 connections; connection probability 0.000161; mean
in- and out-degree of an intrinsic neuron 20.5; one strongly connected component holding 93.3% of
neurons with mean directed path length 4.42 hops and every neuron reachable within 13; a
small-worldness coefficient of 141; a rich club of 40,218 neurons (about 30%, total degree above
37); and when neurons are removed in order of degree the giant component "splits into two when
neurons of approximately degree 50 start to be removed, a deviation from when neurons are removed
randomly" `[READ dl/lin2024.txt = nature.com/articles/s41586-024-07968-y, results sections on
degree, components, small-worldness and rich club]`. For the human brain the evidence is at the
level of regions, from diffusion imaging: hubs "form a so-called rich club" (van den Heuvel and
Sporns, J. Neurosci. 2011) `[SEARCH: PubMed abstract 22049421]`, and the organisation is read as
"an economic trade-off between minimizing costs and allowing the emergence of adaptively valuable
topological patterns" (Bullmore and Sporns, Nat. Rev. Neurosci. 2012) `[SEARCH: PubMed abstract
22498897]`. The largest mammalian reconstruction, MICrONS (Nature 2025), is a cubic millimetre of
mouse visual cortex with more than 200,000 cells and about 0.5 billion synapses `[SEARCH: Nature
abstract]`.

**What "the brain pulls it off" amounts to** `[INFERRED]`.
- The measured fact is degree about 20 among 128,000 nodes with diameter 13: each node talks to
  about 0.016% of the others and everything is a few hops from everything. That is the regime of
  2.1 and 2.3 (degree O(log n), diameter O(log n)).
- A brain is not a replicated state machine. Neurons are not copies holding the same state, and
  no step requires every neuron to agree on a value. Reliability comes from many noisy units
  voting on a quantity (population codes) and from recovery after transients (self-
  stabilisation), which is the fault model of 2.5 without the adversary.
- Hubs are what make the paths short and are also where targeted removal breaks the network, as
  the fly data show. Against an adversary who chooses its targets, uniform-degree expanders
  (2.3) give the short paths without the weak points.
- What carries over: sparse wiring with logarithmic diameter; inhibition as a cheap way to break
  ties (cross-inhibition, winner-take-all); self-stabilisation as a design goal; estimating a
  global quantity from local encounter rates.
- What has to be added for Byzantine tolerance, and what each addition costs: *authentication*
  (so one node counts once: needs identities, hence a membership base); *verifiability* (so a
  node can check a claim without trusting the claimant: a proof or a re-execution, 2.8);
  *non-equivocation* (so a node cannot tell different peers different things: quorum
  intersection or sampled echo, which is where the n or log n per-node factor returns);
  *accountability* (so lying leaves evidence: signatures on what is said). No biological system
  surveyed here has any of the four, because none faces a member whose interest is opposed.

**Post-quantum needs.** None as stated; the additions are those of 2.2, 2.5 and 2.8.

### 2.7 Local-trust and agent-centric ledgers without global consensus

All of these replace "everyone validates everything in one order" with "each author keeps its own
hash-linked log, and others see the parts that concern them". The question for each is what it
does about an author who forks its own log (equivocation), since that is the double spend.

- **Holochain.** Each agent has a signed hash chain (source chain) and publishes its records to
  a DHT, where the agents whose addresses are near a record's hash (its neighbourhood) validate it
  against the application's rules. A double spend is the author forking its chain; because agents
  "also publish all of their Actions to the neighborhood of their own public key, any Actions that
  lead to a forked chain will be easily and immediately detected"; the white paper leaves the
  response to the application ("the protections an application implements against this kind of
  forking may be very different"), offers countersigning for two-party agreement and an optional
  M-of-N witness set where "an authoritative sequence" is needed, and describes warrants (signed
  evidence of an invalid action, gossiped so that others block the author) as "an immune system"
  `[READ dl/holochain-wp = white paper v2.0 dated 2024-11-08, lines 290-313, 555-610, 1028-1048,
  1104-1123]`. State as of 2026: Holochain 0.6, released 2025-12-03, is the first release in
  which validation failure leads to network-level blocking and warrants are served; the release
  note says the immune system "isn't complete yet": warrants are delivered only to the
  authorities for the agent's public key, and an agent with an invalid membrane proof can join
  and communicate for a time before being blocked `[READ dl/hc153.txt = blog.holochain.org dev
  pulse 153, whole post]`. Holochain 0.7.0 was released 2026-07-30 with a redesigned action and
  operation data model `[SEARCH: dev pulse 156 snippet]`. I found no peer-reviewed security
  analysis of the validating DHT; the academic items found are reviews that list eclipse and
  Sybil exposure of the DHT as open risks `[SEARCH]`. *Guarantee:* detection of a fork by the
  author's key neighbourhood, if that neighbourhood contains an honest reachable validator;
  prevention only where the application adds a witness quorum, which is a small consensus.
  Resistance to identity flooding of a neighbourhood is delegated to the application's
  membership rule.
- **Secure Scuttlebutt.** Per-author signed append-only feeds replicated along the follow graph.
  A forked feed is detected by a peer that sees both branches and the feed is then treated as
  broken; there is no shared state to double-spend `[RECALL]`. Status: the main clients have
  stopped receiving updates (Manyverse's author stepped away in April 2024; the successor's
  repositories show no updates after December 2024) `[SEARCH: secondary summaries, not the
  projects' own pages]`.
- **TrustChain** (Otte, de Vos, Pouwelse, TU Delft; FGCS 2020). Each agent has its own chain;
  every block records one transaction and is signed by both parties, so each chain is entangled
  with its counterparties' chains. A fork is detectable by a party that obtains both conflicting
  blocks; NetFlow, a max-flow computation over the interaction graph, bounds what Sybils gain in
  reputation. Deployed in Tribler for bandwidth accounting `[READ dl/trustchain, abstract and
  introduction; the detection argument near line 275]`. *Guarantee:* eventual detection, no
  prevention; the paper's use is reputation, where a detected cheat is punished afterwards.
- **Trust-line credit networks.** Value is IOUs along edges of a trust graph (the original
  Ripple design, and its descendants); a payment is a path of balance changes. A node can lose at
  most the credit it chose to extend to its direct neighbours, however many identities the
  adversary makes; liquidity analysis is Dandekar, Goel, Govindan and Post (EC 2011) `[RECALL]`.
  Each edge is a two-party ledger, so there is nothing to double-spend globally; multi-hop
  payments need an atomic commit along the path (2.9). The grassroots currencies in D1 §1 are in
  this family.
- **Byzantine eventual consistency and Byzantine-tolerant CRDTs.** Kleppmann and Howard define
  BEC for applications that "can tolerate arbitrary numbers of Byzantine-faulty nodes" and give
  an algorithm based on Byzantine causal broadcast over a hash graph `[READ dl/bec.raw = paperbin
  kleppmann-howard2020, abstract]`; the class is the invariant-confluent transactions
  `[RECALL from the paper's body; D2 §1.2 covers invariant confluence]`. Kleppmann (2022): the
  scheme "can tolerate any number of Byzantine nodes (making it immune to Sybil attacks)" `[READ
  ~/paperbin/kleppmann2022-making-crdts-byzantine-fault-tolerant.txt, abstract]`.
  *Guarantee:* correct replicas that can communicate converge to the same state; an equivocating
  author's two updates are both delivered and merged. Precisely because the guarantee holds with
  any number of Byzantine nodes, it cannot enforce an invariant such as a non-negative balance.
- **Nano.** Promised: one chain per account, no global order, votes only when there is a fork.
  Runs: every block is voted on by representatives weighted by delegated balance, and a node
  confirms at "more than 67% of online vote weight"; a representative needs 0.1% of online weight
  to have its votes rebroadcast `[READ dl/nano-orv.txt = docs.nano.org ORV consensus page]`. That
  is a weighted Byzantine quorum per block without total order: the consensus-number-1 design of
  D2 with stake-weighted, unpaid voters. Pain: the spam of March 2021 left millions of
  unconfirmed blocks and slow confirmation `[SEARCH: community reports, not a foundation
  post-mortem]`; version 28 added a bounded backlog of 100,000 unconfirmed blocks `[SEARCH:
  docs.nano.org release notes V28.0]`. With no fee, admission is rate-limited by proof of work and
  balance-based priority.
- **IOTA.** Promised (the 2017 Tangle paper): each transaction approves two earlier ones, no
  blocks, no miners, no global order `[RECALL]`. Ran: a Coordinator operated by the foundation
  issued milestones that defined confirmation, from launch until 2025 `[RECALL]`. Now: the
  "Rebased" upgrade, live 2025-05-05, replaced the ledger with a Move object model and delegated
  proof of stake over a validator committee, with a Mysticeti-family DAG protocol `[SEARCH:
  blog.iota.org rebased posts]`; the project's documentation as of 2026 names the consensus
  protocol Starfish `[SEARCH: docs.iota.org consensus page]`. The design that avoided global
  ordering was never run without a trusted sequencer.
- **Grassroots line.** D1 §1 and §1.4: no consensus for unary and binary transactions between
  the parties themselves; consensus only among the members of the communities a k-ary
  transaction involves.

**Pattern** `[INFERRED]`. Without a quorum these systems *detect* equivocation; with one they
*prevent* it. Detection is enough where a cheat can be punished after the fact (reputation,
bilateral credit with a known counterparty) and not where the cheat can leave with the value.
The two projects that set out to prevent double spends without global machinery (Nano, IOTA) both
ended with stake-weighted quorum voting.

**Post-quantum needs.** A signature per log entry, and hashes. No aggregation is needed where
nothing is certified by a quorum.

### 2.8 Gossip with verification

The designs here keep gossip's per-node cost and add a check that each node can make on its own.

| Design | What a node checks | Honest parties needed | Deployed | Post-quantum needs |
|---|---|---|---|---|
| Recursive-proof chain (proof-carrying data) | one constant-size proof per block | none for validity, given the proof system's soundness; one honest holder of the data for availability; some prover for liveness | Mina `[SEARCH/RECALL as in 1.3]` | a recursive proof system; hash-based ones exist, Mina's is not one `[RECALL]` |
| Optional validity proofs beside re-execution | a proof when one arrives, else re-execute | none for validity once proofs are mandatory | Ethereum: proposed as EIP-8025, not active `[SEARCH]` | hash-based proofs, at most 300 KiB in the stated target `[READ dl/ef-rtp.txt]` |
| Fraud proofs for light nodes | block headers, plus any fraud proof received within a time window | "at least one honest full node" connected to the light node, and synchrony for the window | optimistic rollups `[RECALL]` | hashes |
| Data-availability sampling | a few random shares per block | enough sampling light nodes that together they hold a reconstructing set, and one honest full node to reconstruct; a client "samples at least one unavailable share ... with more than 99% probability after 15 samplings" in the paper's 2-D code `[READ ~/paperbin/2018-al-bassam-sonnino-buterin-fraud-das-1809.09044.txt, lines 1920, 2269, 2696-2704]` | Celestia; Ethereum PeerDAS `[RECALL]`; see 04 | Merkle commitments with fraud proofs are hash-only; KZG is not post-quantum |
| Sampled execution audit (ELVES) | re-execute only when drawn for a block's audit committee | one honest online member in each committee of tens of validators; an escalation in which all re-execute; a penalty | Polkadot, Kusama `[READ dl/eprint-2024-961, abstract]` | a VRF for private self-selection; signatures |
| Sample-based Byzantine reliable broadcast (Murmur, Sieve, Contagion) | echoes from O(log n) randomly sampled peers | a bounded fraction f of Byzantine processes, static adversary, uniform sampling available (the paper points to Brahms); each property may fail with probability ε, computed at 10⁻¹⁶ "for systems with thousands of processes" | research; the basis of Astro's variant (D2 §2.2) `[READ dl/1908.01738, abstract, section 2 model, end of section 1]` | signatures on broadcast messages; authenticated channels |
| Accountable gossip (PeerReview) | witnesses audit each node's signed, hash-chained message log against a reference implementation | at least one correct witness per node; detection only | research systems `[READ abstract: SOSP 2007 paper, via search result text]` | a signature per message |

Notes.
- Sample-based reliable broadcast is the entry that addresses pqois's non-conflicting path most
  directly: consensus-number-1 transfers need reliable broadcast and nothing more (D2 §1.1), and
  Contagion provides it at O(log n) messages per node per broadcast in place of O(n). The price
  is a static adversary, a probabilistic guarantee, and the need for an unbiased sample, which
  with a known validator list is free.
- PeerReview's guarantee is that "Byzantine faults whose effects are observed by a correct node
  are eventually detected and irrefutably linked to a faulty node", and that a correct node can
  always defend itself `[READ abstract as above]`. It turns any deterministic gossip protocol
  into one with evidence, at one signature per message and log audits by the witness set.
- A proof removes the need for honest checkers for validity only. Availability, ordering and
  liveness keep their own assumptions (1.3, item 3).

### 2.9 Locality and its limits

**Lower bounds from the LOCAL and CONGEST models.** In LOCAL (unbounded messages, synchronous
rounds, the question is how far information must travel) 3-colouring a ring needs Ω(log* n)
rounds `[RECALL: Linial 1992]`, and Kuhn, Moscibroda and Wattenhofer give "the first
poly-logarithmic lower bound" on local computation for minimum vertex cover, maximal matching,
maximal independent set and related problems `[READ dl/1011.5470, abstract; the bound
Ω(min{√(log n / log log n), log Δ / log log Δ}) is RECALL]`. In CONGEST (O(log n)-bit messages)
Das Sarma et al. prove nearly tight lower bounds, of order √n + D up to logarithmic factors, for
verifying global properties of a subgraph such as connectivity or being a spanning tree, and from
them for approximating minimum spanning tree, shortest paths and minimum cut `[READ dl/1011.3049,
abstract; the form of the bound is RECALL]`. These concern problems about the communication graph
itself. Their content for a ledger `[INFERRED]`: a property defined over the whole system cannot
be *computed from scratch* in fewer than D rounds, and with small messages may need √n; a
property that is a *conjunction of local checks* can be maintained in O(1) rounds per update.

**Which ledger properties are local in that sense** `[INFERRED, with the cited results]`.

| Property | Local or global | Reason |
|---|---|---|
| Total supply is conserved | local to maintain; global to audit | each transfer conserves the sum, so validity of each transfer (plus a rule for minting) implies the invariant; an auditor who does not trust the validators must read everything or check a recursive proof |
| No double spend of an owned asset | per-owner sequencing plus non-equivocation: no ordering across owners, but a quorum or sample of the whole validator set per transfer | consensus number 1 (D2 §1.1); the quorum is "global" in who participates, not in what is ordered |
| A balance check against concurrent debits by several writers | needs agreement among the writers, k of them: consensus number k | D2 §0 item 1, §1.3 |
| A single order of all operations | global agreement | total-order broadcast is equivalent to consensus `[RECALL: Chandra–Toueg]` |
| Membership and parameter changes | global agreement among the current members | every later quorum is defined by them (D1 §2) |
| Monotone facts (a certificate exists, a key was revoked, a set grows) | no coordination | CALM `[READ dl/1901.01930]` |

**The cost of atomicity across conflict domains.** A transaction touching two shards, two
owners' objects, or two regions needs all of them to commit or none. Atomic commit has its own
lower bounds on messages and message delays, studied for crash faults by Guerraoui and Wang
(PODS 2017) `[SEARCH: ACM abstract; the bounds themselves not read]`. In Byzantine sharded
ledgers each cross-shard transaction costs an agreement instance in every shard involved plus a
lock-then-commit exchange between them (OmniLedger's Atomix, Chainspace's S-BAC) `[RECALL]`.
Divide & Scale's limits were quoted in 1.3, item 6: no scaling under a fully adaptive adversary,
and n = c₀ · m log m for m shards otherwise `[READ dl/1910.10434, abstract]`. Sui's experience
that maintaining two paths cost more than it saved is in D2 §2.4.

**Summary.** Locality removes ordering between operations that commute, and removes data from
nodes it does not concern. It does not remove the per-operation quorum or sample needed for
non-equivocation, and it charges an atomic commit for every operation that spans domains.

## Part 3. Table, open variables, open questions

### 3.1 Every mechanism in one table

Per-node cost is per disseminated item or per decision unless stated. "a.e." = almost everywhere
(all but a bounded set of honest nodes). Tags are in the sections cited; a figure in the
table that is not in its section is `[RECALL]` or, where it is a consequence, `[INFERRED]`.

| Mechanism (section) | Per-node cost in n | Diameter / latency | Faults tolerated, adversary | Global property given | Deployed | Pain observed | Post-quantum needs |
|---|---|---|---|---|---|---|---|
| Plain replicated chain (1.1) | all of T; n votes per block | one or a few network delays per block | f < n/3 Byzantine, adaptive | everywhere agreement on a total order | every chain | hardware floor rises with T; n × everything | per protocol (see 02, F) |
| Epidemic gossip: Demers, bimodal, SWIM, HyParView, Plumtree (2.1) | fanout O(log n) or constant | O(log n) rounds | crashes, loss, churn (HyParView: 90% simultaneous crashes); no Byzantine | probabilistic delivery to almost all | Clearinghouse, Serf/Consul, many datastores | none against its own fault model | none |
| GossipSub v1.1 (2.1) | mesh degree D = 8 plus digests | O(log n) hops | Sybil floods up to 40:1 connection ratio in emulation; broken for liveness by a latency-advantaged adversary with a constant number of nodes (2026) | probabilistic delivery | Ethereum consensus layer, Filecoin | 42% duplicate bandwidth (2024); score manipulation; parameter sensitivity | hashes, authenticated channels |
| Bitcoin / Ethereum-execution flooding (2.1) | 8 outbound peers (Bitcoin) | O(log n) hops | open to eclipse without the countermeasures; fanout 8 below what quorum coverage needs under adaptive corruption | probabilistic delivery | Bitcoin, Ethereum | eclipse attacks 2015, 2018, 2020, 2023, each patched | hashes |
| Brahms peer sampling (2.2) | view Θ(∛n) | converges over many rounds | Byzantine below roughly 20% of identities; views 71 to 80% polluted at 24 to 28% | near-uniform sample, no partition | research | bias grows steeply near 30% | hashes |
| BASALT (2.2) | view of about 100 to 200 | continuous | adversary weight = its share of IP prefixes | sample with adversary share close to f | prototype on AvalancheGo | rests on address scarcity | hashes |
| SecureCyclon (2.2) | Cyclon view, signed descriptors | continuous | 40% malicious in simulation; offenders provably evicted | near-uniform sample with evidence | research | probabilistic detection | a signature per descriptor |
| AUPE / RAPTEE (2.2) | Brahms-like | continuous | 26% malicious given 10% trusted-hardware nodes | near-uniform sample | research | trusted hardware | hashes, attestation |
| Kleinberg small world (2.3) | O(1) long links | O(log² n) greedy hops at r = 2 only | none modelled | findable short paths | Symphony-style DHTs `[RECALL]` | none | none |
| Chord, Kademlia (2.3) | O(log n) state | O(log n) hops | crashes, churn; not Sybils | lookup | BitTorrent, IPFS, Ethereum discovery | eclipse through free identifiers (2018) | hashes |
| S/Kademlia (2.3) | O(log n) state, d parallel paths | O(log n) hops | a fraction of adversarial nodes, no proof | lookup succeeds if one path is clean | partially in libp2p-based systems `[RECALL]` | puzzles tax honest nodes too | signatures, puzzle |
| Whānau (2.3) | O(√(kn) log n) table | O(1) hops | any number of Sybils behind O(n / log n) attack edges | lookup | research | graph assumptions (2.4) | signatures |
| Awerbuch–Scheideler cuckoo rule (2.3) | polylog n | polylog n | constant fraction, adaptive join-leave | every O(log n) group keeps an honest majority | research; idea reused in sharding proposals | poor constants `[RECALL]` | none or hashes |
| a.e. agreement on sparse graphs: Upfal; Chandran–Garay–Ostrovsky (2.3) | degree O(1) (Upfal, inefficient) or O(log^q n) | polylog n | t = αn Byzantine | a.e. agreement, O(t / log n) honest nodes given up | none | not practical as stated | none (information-theoretic) |
| Social-graph Sybil defence: SybilGuard, SybilLimit, SybilRank (2.4) | O(√n log n) routes; or central O(n log n) | n/a | O(log n) Sybils accepted per attack edge, g = o(n / log n), if the honest graph mixes fast | local whitelist | Tuenti (SybilRank) | fast mixing failed on trust-rich graphs | signatures on edges |
| Three-state approximate majority (2.5) | O(1) state, O(log n) interactions each | O(log n) parallel time | o(√n) Byzantine | a.e. agreement on the majority if margin ω(√n log n) | molecular computing | n/a | none |
| Median rule, 3-majority (2.5) | 2 or 3 samples per round | O(log n) to O(k log n) rounds | ≤ √n, or o(√n) changed per round | almost-stable agreement (all but O(T)) | research | n/a | none |
| Snow family (2.5) | k samples per round (k = 10 to 20), β rounds | O(log n) rounds when f = O(√n) | safety: a constant fraction set by parameters; fast liveness: f = O(√n) | probabilistic agreement, no certificate | Avalanche | liveness flaw in the DAG protocol (2022 analysis); unfavourable latency/security trade-off (2024 analysis); Simplex option added to the node software in 2026 | authenticated channels; Sybil-resistant sampling base |
| Ant house-hunting, density estimation, bee quorum, neural winner-take-all (2.6) | O(1) state | Θ(log n) (house-hunting); O(θ) with O(log_{1/θ} n) inhibitors (WTA) | noise, crashes, transients; not Byzantine | agreement among non-adversarial agents | nature | n/a | n/a |
| Holochain (2.7) | own chain plus a DHT arc | DHT lookups | detection of forks by the author's neighbourhood; blocking by warrants (partial as of 0.6/0.7) | eventual consistency; no global double-spend prevention | Holochain apps | immune system incomplete (2025-12); no formal analysis found | a signature per action |
| Scuttlebutt, TrustChain (2.7) | own log plus followed/counterparty logs | gossip | eventual detection of forks | eventual consistency | SSB clients (unmaintained), Tribler | SSB development stopped | a signature per entry |
| Byzantine eventual consistency / Byzantine CRDTs (2.7) | messages for the updates one replicates | gossip | any number of Byzantine nodes | convergence for invariant-confluent operations only | research; local-first software | cannot keep a balance invariant | a signature per update, hashes |
| Nano (2.7) | every block, plus votes of principal representatives | under 1 s typical `[READ dl/nano-orv.txt]` | less than 1/3 of online vote weight | per-account agreement, no total order | Nano | 2021 spam backlog | a signature per block and per vote |
| IOTA Tangle (2.7) | intended O(1) approvals | n/a | never run without a coordinator | (as run) coordinator finality | replaced in 2025 by a validator-committee DAG chain | the open design was not made to work | n/a |
| Recursive-proof chain (2.8) | verify one proof; store O(1) | block time | validity: none needed; availability and liveness separate | everywhere validity | Mina | prover cost and concentration | hash-based recursion, hundreds of KiB |
| Fraud proofs and availability sampling (2.8) | headers plus O(1) samples | challenge window | one honest full node reachable; enough samplers | validity and availability with high probability | rollups, Celestia, Ethereum PeerDAS | see 04 | hashes if Merkle-based |
| Sampled execution audit, ELVES (2.8) | re-execute a 1/(committee share) fraction of blocks | tranche delays | one honest online checker per committee; 2/3 honest overall | validity with expected-cost security | Polkadot, Kusama | see 02/11 | VRF, signatures |
| Sample-based reliable broadcast, Contagion (2.8) | O(log n) messages per broadcast | O(log n) rounds | fraction f, static adversary; failure probability ε | reliable broadcast (enough for consensus-number-1 transfers) | research (Astro) | none deployed | signature per broadcast |
| Accountable gossip, PeerReview (2.8) | a signature per message plus audits by w witnesses | eventual | any number, if each node has one correct witness | every observable fault eventually attributed | research | overhead of logging and audit | signature per message |
| Random committees by sortition; King–Saia tournaments (1.3, 2.3; owned by 02) | Õ(√n) bits (King–Saia); committee-size messages (sortition) | polylog n | just under 1/3, adaptive (King–Saia, private channels); 2/3 honest weight plus VRF (sortition) | everywhere agreement with high probability | Algorand; Ethereum committees | see 02 | King–Saia: none; sortition: a post-quantum VRF |

### 3.2 Open variables for pqois

Each variable lists the options most worth keeping open and what would decide. pqois working
directions referred to: known validators with n ≥ 3f + 1, hash-based votes, no pairings, no
staking of its own token, order first and execute afterwards, accountability evidence.

**V1. The dissemination substrate among validators.**
- (a) *Full mesh of authenticated links.* Each validator sends to all n − 1. No eclipse by
  identity, no overlay to attack, lowest latency. Cost O(n) sends per validator per message;
  with hash-based votes of kilobytes each that is the dominant term as n grows.
- (b) *Sparse random overlay with eager push on a tree and digests elsewhere* (Plumtree/GossipSub
  without the score, since identities are known and cannot be multiplied). Cost O(degree) per
  message; exposed to adaptive corruption of a node's neighbours.
- (c) *Erasure-coded relay trees* (Solana's Turbine and Rotor; details in 04). Lowest bandwidth;
  "fragile under adaptive attacks" in the 2026 measurement.
- *What would decide:* the target n; the adversary (static or adaptive in choosing which
  validators to corrupt); and the quantity measured by Li et al. (arXiv 2610.21526), namely
  whether a quorum of honest validators still receives a message for the chosen degree. Their
  figure of fanout at least 15 for up to 5,000 nodes is the nearest data point; it should be
  recomputed for pqois's n and for a protocol in which only COMMIT is signed.

**V2. The membership and peer-sampling layer.**
- (a) *None beyond the validator list.* With a list agreed by the chain, uniform sampling of
  validators is a table lookup and every result in 2.2 is unnecessary for validators.
- (b) *A Byzantine-resilient sampler for the open outer network* (full nodes, clients, any
  sampling light nodes): Brahms (hashes only, good below roughly 20% Byzantine identities) or a
  SecureCyclon-style sampler (signed descriptors, evidence of misbehaviour, post-quantum
  signatures per descriptor).
- (c) *Address-diversity sampling* (BASALT) for the outer network.
- *What would decide:* whether anything outside the validator set carries a protocol duty
  (availability sampling, relaying sealed transactions, auditing). If not, (a) suffices and
  eclipse resistance for clients becomes the only outer-network question (2.1). How validators
  are admitted is 01's variable; no option here conflicts with "no staking".

**V3. The committee-selection layer.**
- (a) *No committees:* all n validators vote on every block (the current direction).
- (b) *Public selection from a beacon:* committees or audit sets derived from shared randomness
  that the chain already produces. Public selection is checkable by third parties, which suits
  accountability, and is exposed to an adversary that corrupts the selected set after it is known.
- (c) *Private self-selection by a VRF:* resists that adversary; needs a post-quantum VRF, which
  the hash-based direction does not obviously supply (to be checked in 02 and F).
- (d) *Audit committees for execution only* (ELVES-style), leaving ordering to all n. This fits
  "order first, execute afterwards": the audit runs on already-ordered blocks.
- *What would decide:* n (below a few hundred, committees save little); whether the adversary is
  adaptive within a block time; whether a post-quantum VRF of acceptable size exists; and for (d)
  what penalty backs an audit when there is no stake to slash, which is a conflict with the
  no-staking direction that ELVES's expected-cost argument depends on `[INFERRED]`.

**V4. The path for operations that do not conflict.**
- (a) *None:* everything goes through ordering (where Sui arrived, D2 §2.4).
- (b) *Quorum-certified fast path* over the known validator set (FastPay / Flash style;
  deterministic, f < n/3). Each transfer carries or waits for a quorum certificate, which with
  hash-based signatures is large (F §2).
- (c) *Sample-based reliable broadcast* (Contagion): O(log n) per validator per transfer,
  probabilistic, static adversary. Not deployed anywhere; its accountability story (what evidence
  a third party gets) is not worked out in the paper as far as I read.
- (d) *Author-local logs with detection and warrants* (Holochain / TrustChain style) for state
  where after-the-fact punishment is acceptable. Not for value that can leave.
- *What would decide:* D2's evidence on what two paths cost; certificate sizes from F; whether
  sealed transactions can declare their inputs in the clear (D2 §5), since a path cannot be
  chosen by content that is still encrypted; and whether the adversary model for this path may
  be weaker (static) than for ordering.

**V5. How validity is checked.**
- (a) *Every validator re-executes* (asynchronously after ordering).
- (b) *Sampled audit with escalation.*
- (c) *A hash-based proof per block or per object, verified by all;* with recursion, a proof per
  object history so that a node checks only the objects it cares about.
- *What would decide:* measured prover cost for the object/cell model with declared inputs,
  against the Ethereum target of 10 s, 10 kW and 300 KiB for its load; and who is obliged to
  prove (a prover that stops is a liveness fault).

### 3.3 Open research questions, each with the closest existing result

1. **Is there Byzantine agreement with polylogarithmic per-node communication, everywhere
   agreement, f < n/3 adaptive, from hashes alone?** Closest: King–Saia, Õ(√n) bits per node,
   information-theoretic with private channels (2.3, 1.2); sortition protocols reach
   committee-size cost with a VRF (02). The gap is between √n and polylog without a VRF.
2. **Can a sampling dynamic be made to tolerate a constant fraction for liveness, not only
   safety?** Closest: the √n tightness argument of Doerr et al.; Snow's P3; the random-threshold
   variant, which needs a common coin (2.5). The question is whether authentication and evidence
   of equivocation (accountable gossip, 2.8) raise the bound without a global coin.
3. **Byzantine-resilient peer sampling above about 30% of identities, from hashes and
   signatures, without address or hardware assumptions.** Closest: Brahms's fixed-point analysis;
   SecureCyclon's 40% in simulation with eviction on proof; AUPE's 26% with trusted nodes (2.2).
4. **What degree does a validator overlay need so that an honest quorum is always covered under
   adaptive corruption, as a theorem and not a simulation?** Closest: Chandran–Garay–Ostrovsky
   (polylog degree, O(t / log n) nodes lost, 2.3) and the 2026 measurement (2.1). The property to
   prove is quorum coverage, which is weaker than everywhere delivery and may need lower degree.
5. **Proof-carrying data from hash-based proofs, cheap enough that every hop verifies and
   extends.** Closest: Mina (recursive, not post-quantum); the Ethereum real-time proving target
   (hash-based, not yet relied on) (1.3, 2.8). For pqois the specific form is a proof per object
   history, so that verification is local to the objects a node uses.
6. **What is the smallest set of things that needs the total order?** Closest: consensus number
   1 for owned transfers (D2 §1.1), CALM and invariant confluence (1.2), the grassroots split
   (D1 §1.4). Candidates for the irreducible global part: membership, parameters, shared objects
   with distrusting writers, the randomness and release-share material. No source states a
   minimality theorem for a full chain.
7. **Topology when participants are unequal.** Biological and social networks have hubs, which
   give short paths and are the points where targeted removal breaks the network (2.6). The
   adversarial theory (2.3) assumes equal nodes. Weighted validator sets and stake-weighted relay
   trees sit between the two; I found no result on the best overlay for unequal trust weights
   against a targeting adversary.
8. **Sample-based broadcast against an adaptive adversary.** Contagion assumes a static one
   (2.8). An adaptive adversary can corrupt a node's sample once it is used; whether per-message
   resampling with hidden samples restores the guarantee, and at what cost without a VRF, is open
   as far as I found.

## What I did not read

- **Not retrieved:** Upfal's 1992/1994 paper (only an abstract snippet; the claim that its
  protocol is computationally inefficient is from memory); HAPS (abstract snippet only); the
  Alpenglow page on solana.com (script-rendered; figures are from search snippets); Seeley et al.
  2012, Pais et al. 2013, van den Heuvel and Sporns 2011, Bullmore and Sporns 2012, Dasgupta et
  al. 2017, MICrONS 2025 (abstracts or snippets only); Guerraoui and Wang 2017 (abstract snippet;
  no bounds quoted); PeerReview (abstract only).
- **Read at abstract level only:** Kumar et al. on GossipSub (my statement of their finding is
  from memory), SecureCyclon, AUPE, Becchetti et al., Ghaffari–Lengler, the two Avalanche
  analyses, house-hunting, density estimation, winner-take-all, Chandran–Garay–Ostrovsky,
  Awerbuch–Scheideler, Whānau, Divide & Scale, ELVES, Kuhn–Moscibroda–Wattenhofer, Das Sarma et
  al., Byzantine eventual consistency. For none of the theorems cited did I read the proof.
- **From memory, unchecked (`[RECALL]`):** Bitcoin relay details and the release that carried
  the eclipse countermeasures; asmap; Ethereum's mainnet gas limit and attestation schedule; Sui's
  validator count; Mina's proof system; SybilGuard's and SybilInfer's bounds; S/Kademlia's
  deployment; Dolev's connectivity bound; Linial's bound and the exact forms of the LOCAL and
  CONGEST bounds; the voter model; Afek et al. 2011; the Chord and Kademlia parameters (the
  Kademlia PDF did not extract); the IOTA Tangle paper and Coordinator history before 2025; the
  Scuttlebutt fork rule; credit-network results; Atomix and S-BAC; Albert–Jeong–Barabási; the
  fast-probabilistic-consensus variant; GossipSub v1.2.
- **Secondary sources used for numbers:** Ethereum validator count (a staking operator's blog);
  Bitcoin node count (a crawler's API as shown in a search result); Nano's 2021 backlog (community
  posts); Scuttlebutt's status (third-party summaries); IOTA's validator count was not recorded.
- **Thin parts:** immune-inspired agreement (nothing with a stated guarantee found, and I did
  not search deeply); honeybee and neuroscience literature beyond the few papers named; trust-line
  credit networks; GossipSub versions after 1.1; measured bandwidth for Solana and Sui (only
  hardware requirements were found, not per-node bytes per second); the newer Byzantine peer-
  sampling work beyond AUPE. Avalanche's 2026 consensus status is left to 02. The 2026 state of
  Polkadot's audit layer was not checked.
- **Sections 1.2, 1.3's closing paragraph, the "why √n" explanation, the brain summary and the
  locality table are my own reasoning** and are tagged `[INFERRED]`; they should be read as
  argument, not as sourced fact.

## Files

Written:
- `~/dev/pqois/docs/landscape/10-scale-free.md` (this file).

Scratch (downloads and text extractions; `*.raw` and `*.txt` are `pdftotext` output):
`<scratch>` (about 47 MB), holding the
arXiv papers 2007.02754, 2212.05197, 2102.04063, 1508.06782, 1705.05583, 1906.08936, 2210.03423,
2401.02811, 1505.03799, 1603.02981, 1610.02084, 1011.5470, 1011.3049, 1901.01930, 1908.01738,
1910.10434, 2309.02952 (`securecyclon`), 2609.18563 (`aupe`), 2611.03509, 2610.21526; the
author-site PDFs `kleinberg-swn`, `aae-approx-majority`, `brahms`, `swim`, `hyparview`, `plumtree`,
`whanau`, `sybillimit`, `sybilguard`, `alvisi-sok`, `awerbuch-scheideler`, `bimodal`, `skademlia`,
`kademlia` (unreadable text), `sybilrank`, `mohaisen-mixing`, `viswanath`, `doerr-median`,
`doerr-spaa11`, `demers`, `erebus`, `gethlighting`, `cgo`, `trustchain`, `holochain-wp`; text
extracted from the ePrint mirror (`eprint-2015-263`, `eprint-2018-236`, `eprint-2024-961`) and
from paperbin (`bec.raw`); and fetched pages `eip-7870.md`, `das-core.md`, `glamsterdam.md`,
`probelab-bw.md`, `lin2024.txt`, `hc153.txt`, `nano-orv.txt`, `ef-rtp.txt`, `sui-val.txt`,
`req.txt`. One search log: `.../J/search1.log`.

Added to `~/paperbin/` (each with a `.txt` beside it; 31 PDFs):
- `1987-demers-et-al-epidemic-algorithms-replicated-database-maintenance.pdf`
- `2000-kleinberg-small-world-phenomenon-algorithmic-perspective.pdf`
- `2006-awerbuch-scheideler-towards-scalable-robust-dht.pdf`
- `2007-leitao-pereira-rodrigues-hyparview-membership-gossip-broadcast.pdf`
- `2007-leitao-pereira-rodrigues-epidemic-broadcast-trees-plumtree.pdf`
- `2008-angluin-aspnes-eisenstat-fast-robust-approximate-majority.pdf`
- `2008-yu-gibbons-kaminsky-xiao-sybillimit.pdf`
- `2009-bortnikov-gurevich-keidar-kliot-shraer-brahms-byzantine-resilient-random-membership-sampling-tr.pdf`
- `2010-chandran-garay-ostrovsky-improved-fault-tolerance-secure-computation-sparse-networks.pdf`
- `2010-lesniewski-laas-kaashoek-whanau-sybil-proof-dht.pdf`
- `2010-mohaisen-yun-kim-measuring-mixing-time-social-graphs.pdf`
- `2011-doerr-goldberg-minder-sauerwald-scheideler-stabilizing-consensus-power-of-two-choices.pdf`
- `2015-ghaffari-musco-radeva-lynch-distributed-house-hunting-ant-colonies-1505.03799.pdf`
- `2016-becchetti-clementi-natale-pasquale-trevisan-stabilizing-consensus-many-opinions-1508.06782.pdf`
- `2016-kuhn-moscibroda-wattenhofer-local-computation-lower-upper-bounds-1011.5470.pdf`
- `2016-musco-su-lynch-ant-inspired-density-estimation-random-walks-1603.02981.pdf`
- `2017-lynch-musco-parter-self-stabilizing-winner-take-all-networks-1610.02084.pdf`
- `2018-ghaffari-lengler-tight-analysis-3-majority-consensus-dynamics-1705.05583.pdf`
- `2019-hellerstein-alvaro-keeping-calm-1901.01930.pdf`
- `2020-otte-de-vos-pouwelse-trustchain-sybil-resistant-scalable-blockchain.pdf`
- `2020-tran-choi-moon-vu-kang-erebus-stealthier-partitioning-attack-bitcoin.pdf`
- `2020-vyzovitis-et-al-gossipsub-attack-resilient-message-propagation-2007.02754.pdf`
- `2021-auvolat-bromberg-frey-taiani-basalt-byzantine-peer-sampling-2102.04063.pdf`
- `2022-kumar-von-hippel-manolios-nita-rotaru-formal-analysis-gossipsub-2212.05197.pdf`
- `2023-antonov-voulgaris-securecyclon-dependable-peer-sampling-2309.02952.pdf`
- `2023-avarikioti-desjardins-kokoris-kogias-wattenhofer-divide-and-scale-sharding-1910.10434.pdf`
- `2023-heo-et-al-gethlighting-partitioning-ethereum-without-eclipsing.pdf`
- `2024-harris-braun-brock-daoust-holochain-white-paper-2.0.pdf`
- `2026-aupe-collaborative-byzantine-fault-tolerant-peer-sampling-2609.18563.pdf`
- `2026-li-albrecht-armknecht-karame-robustness-gossip-protocols-modern-blockchains-2610.21526.pdf`
- `2026-li-paramonov-vonlanthen-liveness-attacks-gossipsub-dog-2611.03509.pdf`

Already in paperbin and not re-added: the Snow whitepaper (1906.08936), both Avalanche analyses
(2210.03423, 2401.02811), scalable Byzantine reliable broadcast (1908.01738), the Alvisi et al.
SoK. Nothing was appended to WANTED.md.
