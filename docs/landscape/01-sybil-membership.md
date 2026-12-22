# 01. Sybil resistance and validator-set membership without staking the chain's own token

Survey lane A, written 2026-12-21. Question: if pqois has no staked token, what are the concrete
ways to decide who validates, and what does each cost and risk?

Tags: `[READ <source>, <where>]` I read that text; `[READ abstract]` abstract or summary only;
`[SEARCH]` a search-result snippet I did not open; `[RECALL]` my memory, unchecked; `[INFERRED]`
my reasoning. "Fetched 2026-12-21" means the page as served on that day. Builds on
`~/dev/pqois/docs/prior-art/report.md` §3.3, §3.11, §5.6, §5.8 and
`D1-lit-blocklace-grassroots-dag.md` §2 (Constitutional Consensus); those are cited, not repeated.

## 0. Answers in brief

1. **Named set, admitted by an authority or by the incumbents' vote** (Tempo, Arc, Canton's Global
   Synchronizer, Hedera, XRPL's default list). Cheap, fast, deployed at scale in 2026. The attacker
   needs to corrupt a third of a short list of named organisations or the one key or body that
   edits the list. Deterrent is contract and reputation. Validators are paid nothing, or fees, or a
   coin minted for activity.
2. **Each node chooses whom it trusts** (Stellar quorum slices, XRPL's per-server lists). Open in
   principle; in practice a "tier 1" of 7 to 35 organisations forms, and safety rests on the overlap
   of everyone's choices. Validators are unpaid.
3. **One person, one validator** (Idena, Humanode; Ford's pseudonym parties). The scarce thing is a
   live human. Both deployed chains have shrunk to tens of validators as subsidies fell, and both
   lean on something else (stake in Idena, a vendor-run enclave in Humanode).
4. **Work or storage** (Bitcoin, merge-mining, Chia, Filecoin; useful-work proposals). Open and
   needs no identity, but needs a reward stream to pay for the resource, and that has always been
   a native coin. Hash-based work is the one option here that is post-quantum as deployed.
5. **Vouching / web of trust** (Duniter's "smith" sub-web, ember's vouch gate). Works at the
   scale of thousands of people who meet; its Sybil bound is the number of attack edges, so
   vouch budgets, expiry and liability of vouchers are what matter.
6. **Constitutional / grassroots** (Constitutional Consensus, Grassroots Federation): the incumbents
   amend their own participant set by supermajority. This is option 1 with the authority replaced by
   the set itself. Its papers leave Sybil resistance and long-range attacks as future work.
7. **Security borrowed in another asset** (Babylon, EigenLayer, Symbiotic, a stablecoin bond, a
   continuous fee as on Avalanche L1s). All but the fee and merge-mining are still staking in the
   economic sense; Cosmos is removing its version after it failed commercially.
8. **Sortition, subsampling, trusted hardware and reputation are layers, not bases**: each needs
   one of 1 to 7 underneath to supply a weight function.
9. With no stake there is nothing to slash, so misbehaviour costs removal, contract damages or
   reputation, and history-rewrite defences must come from checkpoints, forward-secure keys or
   handoff certificates, not from bonded capital.
10. No deployed system in any of these families is post-quantum in its membership cryptography as
    of 2026-12, except by accident where it only uses hashes. None of the families is blocked by
    post-quantum requirements; the costs fall on VRFs, threshold randomness and anonymous
    credentials.

## 1. Proof of authority and named validator sets

**How it works.** The validator set is a list of public keys with known owners. Something outside
the consensus protocol's fault model decides the list: one administrator key, a foundation's
signed list, or a vote of the current members. Consensus is ordinary BFT with n ≥ 3f+1 over the
list. Sybil resistance is the admission decision itself: an identity is scarce because a named
body said yes.

### 1.1 Systems, as of 2026-12

- **Tempo** (payments chain incubated by Stripe and Paradigm `[RECALL]`; mainnet since 2026-03-18 `[READ https://tempo.com/faq/,
  item 04, via search extract]`). "A permissioned committee of validators ... runs consensus with
  Simplex BFT, which Commonware implements." The registry is a precompile (`ValidatorConfigV2`);
  "Only its owner adds validators." The committee changes at epoch boundaries (21,600 blocks, about
  3.2 hours); a change made in epoch E joins a distributed key generation in E+1 and takes effect in
  E+2. Finality certificate is "one threshold BLS signature"; leaders are chosen by "a verifiable
  random function (VRF) over the committee's threshold signature"; validator keys are ed25519
  `[READ https://tempo.com/docs/concepts/blockspace/finality/, whole page; READ
  https://tempo.com/docs/guide/node/validator-setup/, overview]`. Named validators in 2026-04:
  Stripe, Visa, Zodia Custody, MoneyGram `[READ tempo.com FAQ item 10 and blog 2026-04-14, via
  search extract]`. The docs say "on a path towards permissionless validation" and give no
  mechanism for it. Relevance to pqois: this is the closest deployed analogue of pqois's sketch
  (Simplex family, known committee, threshold object on the finality vote), with pairings.
- **Arc** (Circle; mainnet 2026-09-16 `[SEARCH, secondary sites]`). "Arc uses a permissioned
  Proof-of-Authority (PoA) model instead of anonymous economic staking. Validators are selected,
  known institutions with compliance obligations and operational guarantees": SOC 2 certified,
  geographic distribution, rotating proposer, "Uptime SLAs". Consensus is Malachite (Tendermint)
  `[READ https://docs.arc.io/arc/concepts/consensus-layer, via search extract; my direct fetch
  returned navigation only]`. A founding cohort of 11 or 12 institutions (BlackRock, DTCC, ICE,
  Mastercard, Visa, others) was announced 2026-08-05 `[SEARCH, secondary]`. Gas is paid in USDC
  `[SEARCH]`. I found no published rule for adding or removing a validator.
- **Canton Network, Global Synchronizer.** From Digital Asset's own no-action request to the SEC
  staff, dated 2026-10-30: "To become a Super Validator requires the approval of at least
  two-thirds of the existing Super Validators"; "At launch, there were 13 Super Validators. As of
  September 30, 2026, there were approximately 60 Super Validators"; "there were 13 Super Validator
  Node Operators"; "Each Super Validator Node Operator has one vote, regardless of the number of
  Super Validators it hosts or the amount of Canton Coin it holds"; consensus needs two-thirds of
  the node operators; Super Validators "mint Canton Coin by operating and participating in the
  Global Synchronizer" `[READ https://www.sec.gov/files/corpfin/no-action/canton-incoming-103026.pdf,
  background section and governance paragraphs, about a quarter of the letter]`. An explorer site
  reports the Global Synchronizer Foundation's reward weight at 47% of the 13 nodes' total on
  2026-12-17 `[SEARCH cctools.network]`. So Canton is "incumbents vote, one node one vote, rewards
  by weight set by vote, no stake". Note the two layers: about 60 weight-holders, 13 machines.
- **Hedera.** "The Hedera Mainnet consensus nodes are currently permissioned; operated by the
  Hedera Council" `[READ https://docs.hedera.com/hedera/networks/mainnet/mainnet-nodes, via search
  extract, 2026-12]`. The plan to open up is stated in the same terms as in 2023: "Once the Hedera
  Governing Council has reached 39 members and up to hundreds of permissioned consensus nodes are
  live ... the Hedera network will enter the final phase of decentralization"; "All node operators
  receive hbars for the computing, bandwidth, and storage resources they use" `[READ
  hedera.com/wp-content/uploads/2025/11/hh-decentralization-of-consensus.pdf, intro; the PDF is
  "V1, last updated March 2023"]`. Votes are weighted by hbar staked to each council node
  `[RECALL]`, so Hedera is a named set with token weighting on top. Council membership is
  membership of Hedera Hashgraph LLC with term limits `[RECALL]`.
- **XRP Ledger.** Each server picks a unique node list (UNL), "a list of validators it trusts not
  to collude"; "almost all of them use the two lists published by the XRP Ledger Foundation and
  Ripple"; quorum is 80% of the trusted list; the negative-UNL feature lets the remaining
  validators mark offline ones so quorum is 80% of those online, with "a hard minimum of 60% of
  total validators" `[READ https://xrpl.org/docs/concepts/consensus-protocol/negative-unl and
  .../unl, via search extract]`. "150+ validators on the network with 35+ on the default Unique
  Node List" `[READ https://xrpl.org/about/faq, fetched 2026-12-21]`. Admission to the default
  list: "Applicants first build a track record running a validator outside the UNL. They are then
  reviewed on technical performance, security, community standing and four diversity factors:
  geography, geopolitics, hosting provider and industry." Pay: "the XRP Ledger offers no direct
  reward for validating" `[READ https://xrpl.org/blog/2026/xrpl-validators-who-runs-the-xrp-ledger,
  whole post]`. The list publisher changed keys in 2025 when a new Foundation took over
  `[SEARCH xrpl.org/blog/2025/default-unl-migration]`.
- **Systems that left this family.** VeChain's VIP-253 (created 2025-07-28) "upgrades the existing
  Proof of Authority (PoA) consensus mechanism to a Delegated Proof of Stake", minimum validator
  stake 25M VET `[READ https://raw.githubusercontent.com/vechain/VIPs/master/vips/VIP-253.md,
  overview and parameters; activation date not checked]`. BNB Smart Chain's "Proof of Staked
  Authority" is token staking: 45 validators (21 "Cabinet", 24 "Candidates") ranked daily by BNB
  staked `[READ docs.bnbchain.org staking overview, via search extract]`. Plasma documents a
  "Trusted Validator Launch" followed by proof of stake in XPL in which "Misbehaving validators
  slash rewards, not collateral" `[READ https://www.plasma.org/docs/plasma-chain/architecture/consensus,
  via search extract]`. Libra/Diem planned a member association each running a validator, first
  promised and then dropped a move to permissionless membership, and never launched `[RECALL]`.
- **The "validators vote validators" pattern in code**: Ethereum's Clique (EIP-225, majority of
  signers) and Besu/Quorum QBFT validator contracts `[RECALL]`; Avalanche L1s after ACP-77, where
  "L1s can manage their validator sets externally to the P-Chain" through a validator-manager
  contract that may be proof of authority, and each L1 validator pays "a continuous fee
  denominated in $AVAX" in place of the former 2000 AVAX stake `[READ
  https://raw.githubusercontent.com/avalanche-foundation/ACPs/main/ACPs/77-reinventing-subnets/README.md,
  abstract, motivation, and the validator-balance transaction]`.

### 1.2 The six questions

1. *Scarce thing and attack.* An admission decision by a named body. To hold a third of the
   set an attacker must corrupt or coerce a third of the named operators, or compromise the
   admitting authority (Tempo's precompile owner, XRPL's two list-signing keys, two-thirds of
   Canton's 13 node operators) and add its own. Hosting concentration lowers the real number:
   Canton's 60 weight-holders run on 13 nodes `[READ SEC letter]`.
2. *Join, rotate, remove.* By the authority (Tempo, Arc), by a published review (XRPL), or by
   two-thirds of incumbents (Canton). Key loss is an administrative re-registration (Tempo documents
   "Validator Rotation" and "Manage Validator Keys" pages `[READ tempo docs navigation]`). Long-range
   attacks: a new node learns the current set from a signed list or contract state that it trusts
   out of band; old keys of named institutions are the residual risk, and nothing in these systems'
   documents addresses it `[INFERRED; no source found]`.
3. *What a misbehaving validator loses.* Its seat, its service contract and its name. Arc states
   "This design replaces anonymous economic incentives with institutional accountability" `[READ
   docs.arc.io]`. The evidence needed is the same signed-equivocation evidence as anywhere
   (prior-art §3.11, F), but its consumer is a governance vote or a court, not a slashing function.
4. *Pay.* None (XRPL, where the foundation argues "Paying validators can attract extractive
   players" `[READ xrpl.org 2026 post]`); fees in the transaction asset (Arc's USDC gas, Tempo's
   stablecoin fees `[SEARCH]`); hbar payments to nodes (Hedera); a coin minted by activity weight
   (Canton). Security budget is whatever the members' other business interest in the chain is
   worth to them `[INFERRED]`.
5. *Measured.* Tempo 4 named validators (2026-04); Arc about a dozen (2026-08); Canton 13 nodes;
   XRPL 35+ default; Hedera council nodes only. Incidents: XRPL stopped validating ledgers for
   about 64 minutes on 2025-02-04, cause first described by Ripple's CTO as consensus running
   while validations were not published `[SEARCH The Block 2025-02-05; no formal post-mortem
   found]`. The Ronin bridge loss of about $625M in 2022-03 came from the compromise of 5 of 9
   proof-of-authority validator keys, 4 of them held by one company `[RECALL]`; that is the
   standard example of a named set whose key custody was less diverse than its list.
6. *Post-quantum.* Membership itself uses no cryptography beyond signatures on lists and votes, so
   it moves to ML-DSA or hash-based signatures with no structural change `[INFERRED]`. What the
   2026 systems actually deploy is not post-quantum: Tempo uses ed25519 and threshold BLS with a
   per-change DKG `[READ]`; XRPL uses secp256k1/ed25519 `[RECALL]`. The per-epoch DKG is the piece
   with no cheap post-quantum replacement (prior-art §5.8).

**Strongest version.** Canton's rule set (two-thirds of incumbents admit; one node one vote;
weights and milestones by on-chain vote) plus XRPL's admission criteria (prior track record as a
non-voting validator; diversity of geography, jurisdiction, hosting and industry) plus the D0–D8
install discipline of prior-art §3.3. **Pain that is inherent:** the set is small and its
independence is asserted, not measured; someone holds the pen. **Pain that is implementation:**
shared key custody (Ronin), single owner key (Tempo today), weight-holders outnumbering machines.

## 2. Federated Byzantine agreement (quorum slices)

**How it works.** No global list. Each node declares its own quorum slices (sets of nodes it will
accept agreement from); a quorum is a set that contains a slice of each of its members. Membership
is open: anyone can run a validator and declare slices; it matters only if others include it.
Sybil resistance comes from the fact that creating nodes nobody lists gains nothing.

**Theory.** Losa, Gafni and Mazières abstract Stellar as a Personal Byzantine Quorum System, in
which "each participant has its own, personal notion of a quorum", define *consensus clusters*,
"refute the conjecture that Stellar's notion of intact set is optimally fault-tolerant", and show
the network "may harbor several disjoint consensus clusters which can nevertheless remain
internally in agreement and live" `[READ ~/paperbin/2019-losa-gafni-mazieres-stellar-consensus-pbqs-disc19.pdf,
abstract and §1 only]`. García-Pérez and Gotsman prove Stellar's federated voting implements
reliable broadcast, including when "Byzantine nodes may lie about their trust choices", which
gives a *subjective* quorum system where "different nodes may have different understanding of
what constitutes a quorum" `[READ ~/paperbin/2018-garciaperez-gotsman-federated-byzantine-quorum-systems-1811.03642.pdf,
abstract and §1 only]`. Consequence for design: safety is a property of the union of everyone's
slice choices (quorum intersection), which no single party controls and which must be monitored.

**Deployed (Stellar, 2026).** Tier 1 "is what emerges when enough of those decisions overlap";
"Nobody at the Stellar Development Foundation can appoint a Tier 1 validator"; three more
organisations (MoneyGram, Figure, Range) were to be added by mid-August 2026; validators "receive
no block rewards, no staking yield, no MEV awards, and no share of transaction fees" `[READ
https://stellar.org/blog/ecosystem/becoming-a-stellar-validator, whole post, 2026]`. A Tier 1
organisation must "Run three geographically dispersed Full Validators, achieve sustained 99.9%+
uptime", and "every existing Tier 1 organization independently decides whether to add you";
reported cost "roughly $160 to $1,800 per month for three nodes" (reviewed 2026-05) `[READ
https://developers.stellar.org/docs/validators/tier-1-orgs, requirements and cost sections]`.
Seven Tier 1 organisations since 2025-04 `[SEARCH Blockworks "State of Stellar Q1 2026"]`.

**Pain.** (a) 2019-05-15: "the Stellar network halted for 67 minutes due to an inability to
reach consensus"; "some new nodes took on too much consensus responsibility too soon"; the fix was
that "key validators ... coordinated a configuration change in which quorumsets were reduced to
only include highly available validators", which "left the Stellar network in a fragile state,
with only 4 parties as the core validators", followed by a second brief stop when two parties'
quorum sets "no longer had sufficient overlap with the other two" `[READ
https://stellar.org/blog/developers/may-15th-network-halt, via search extract]`. (b) Measurement of
2019-01: with 44 active validators, "all of the nodes in Stellar cannot run SCP if only two nodes
fail", both run by the Stellar foundation `[READ arXiv 1904.13302 (Minjeong Kim et al., KAIST), abstract and
§I]`. (c) The response was to make slice configuration semi-automatic by organisation and quality
tier `[SEARCH stellar.org "Decentralization, Double Time"]`, which in effect standardises a
recommended list. `[INFERRED]` Deployed FBA has converged on proof of authority with the list
maintained by mutual inclusion; its distinct benefits are that no one key edits the list and that
a dissenting minority can keep its own cluster.

**Six questions.** (1) Scarce: other nodes' inclusion of you. One third of Tier 1 is 3 of 7
organisations (2026) for liveness `[INFERRED]`; safety needs enough to break quorum intersection, which depends
on thresholds. (2) Join by persuading each incumbent; removal by each dropping you; no one decides.
New nodes copy a published configuration (weak subjectivity by convention). (3) Loss is exclusion
from others' slices; evidence is public uptime and signed statements. (4) No pay; cost is low
(above). (5) 44 validators with a 2-node single point (2019); 7 organisations × 3 nodes (2026).
(6) ed25519 signatures only `[RECALL]`; no pairings, no DKG; post-quantum migration is a signature
swap `[INFERRED]`. FBA's slice declarations are larger messages than a threshold vote and conflict
with pqois's "n ≥ 3f+1 known validators" direction unless slices are restricted to a symmetric
threshold form, at which point it is section 1 `[INFERRED]`.

## 3. Proof of personhood

**How it works.** One validator (or one unit of weight) per living human. Something attests
"this key belongs to a person who holds no other key": presence at a synchronised event, a
biometric, a government document, or a graph of human relationships.

**The research line.** Ford's pseudonym parties: periodic in-person gatherings at which each
attendee receives one anonymous token; Borge et al. (2017) combine them with "linkable ring
signatures and collective signing to create so-called PoP-tokens, which are basically accountable
anonymous credentials", and propose PoPCoin with "a one PoP-token one vote principle" `[READ
https://bford.info/pub/dec/pop.pdf, abstract and §I]`. Ford (2020) sets the goals (inclusive,
equal, secure, private) and concludes that "online ID checking, biometrics, self-sovereign
identity, and social/trust networks all present severe flaws in security, privacy, and
transparency", and that the online alternatives to physical presence "currently fall short"
`[READ arXiv 2011.02412, abstract and contents only]`. Siddarth et al. review the "subjective"
protocols (voting, vouching, interpreting) `[READ arXiv 2008.05300, abstract only]`.

**Deployed, state in 2026.**
- **Idena** (one person one node; synchronous "flip" puzzles every epoch). Public API on
  2026-12-21: epoch 247, **43 online miners, 74 online identities**, and a
  `discriminationStakeThreshold` field `[READ https://api.idena.io/api/Epoch/Last,
  /OnlineMiners/Count, /OnlineIdentities/Count]`. Its FAQ now describes "Identity staking rewards"
  `[SEARCH idena.io/faq]`; the project says flips are an arms race with AI solvers `[SEARCH
  idena.io]`. It had several thousand validated identities in 2021–22 `[RECALL]`. So the purest
  deployed one-person-one-validator chain is at tens of nodes and has added its own token stake
  as a second factor.
- **Humanode** (layer 1 since 2022-11; face biometrics). The team's own December 2026 page: "Each
  validator is one biometrically verified person running one node, with the same weight as every
  other validator. You stake nothing to join"; "70 active validators as of December 2026 ... It
  peaked at about 1,750 in May 2025, while Humanode paid validators large subsidies, and shrank
  after Humanode scaled them back. To halt finality ... Today that means 24 people"; biometric
  matching runs in "Confidential VMs on AMD SEV-SNP, operated by Humanode"; a validator re-scans
  every 7 days `[READ https://blog.humanode.io/humanode-vs-world-worldcoin-a-full-comparison-of-two-proof-of-personhood-networks/,
  comparison table and validator paragraph]`.
- **World** (iris, custom Orb). "more than 18 million human Proofs" by 2026-06 `[SEARCH
  world.org/thesimpleplan, 2026-06-09]`. Not a validator-membership system: "World Chain is
  implemented as a layer-2 network on Ethereum" and uses personhood for block-space priority
  `[READ whitepaper.world.org, updated 2026-03-25, §1.2.5.5, via search extract]`.
- **Encointer** (simultaneous local meetups; "every person can only be in one place at one time")
  `[READ book.encointer.org/protocol.html, via search extract]`; **BrightID** (social graph
  analysed with SybilRank and Aura; "70K+ sponsored users" per a third-party page investigated
  2026-07 `[SEARCH openhaven.net]`); **Proof of Humanity v2** (video plus vouch plus Kleros
  dispute; contracts documented `[SEARCH docs.kleros.io]`); **Human Passport** (formerly Gitcoin
  Passport, "Acquired by Holonym Foundation in December 2024", a score from stacked credentials and
  model-based detection `[READ passport.human.tech, via search extract]`); Polkadot's proof of
  personhood announced 2025 `[SEARCH; 2026 status not checked]`. None of these selects validators.

**Six questions.** (1) Scarce: a human's attention at verification time (Idena, Encointer,
pseudonym parties) or a unique biometric (World, Humanode). The attacker's cost of a third of the
set is the cost of renting or coercing that many people for each verification round, or of
defeating the verifier (AI solving flips; forging enclave attestations, see §9). At Humanode's
2026 size that is 24 people `[READ]`. (2) Join by verifying; expiry is built in (weekly re-scan;
per-epoch ceremony), which also handles key loss; removal is failing to re-verify. Nobody decides,
except the party that runs the verifier (Humanode's VMs, World's Orbs). (3) A misbehaving validator
loses a credential it can re-earn; equivocation evidence can ban a nullifier only if the
credential is linkable across epochs, which fights the privacy goal `[INFERRED]`. (4) Fees split
equally (Humanode `[READ]`); a per-person issuance (Idena, PoPCoin); both chains' validator counts
tracked the subsidy `[READ Humanode]`. (5) Above. (6) Presence and biometrics are not
cryptographic. The credential layer usually is: World and others use pairing-based SNARKs
`[RECALL]`; Ford's tokens use discrete-log linkable ring signatures `[READ pop.pdf §I]`.
Post-quantum linkable ring signatures exist (for example the VOLE-in-the-head construction at
`~/paperbin/2025-0113-chiang-et-al-voleith-linkable-ring.pdf`, not read).

**Strongest version.** Ford's in-person pseudonym parties with post-quantum linkable credentials:
no vendor, no biometric database. Its cost is organisational (simultaneous physical events) and it
has no large deployment. **Inherent pain:** one-person-one-node does not make a person a competent
or available operator; identities can be rented; and the count of willing humans follows the
payment. **Implementation pain:** vendor-run verifiers, AI-solvable puzzles.

## 4. Proof of work, useful work, storage and space

**How it works.** Weight is proportional to a physical resource shown repeatedly: hash
computations, useful computations with a hardness certificate, or committed disk space with a
sequential-delay function between blocks. No identity and no admission step.

**Baseline.** Bitcoin: an attacker needs a majority of hash rate (less for selfish mining
`[RECALL]`). Pools: the largest pool had roughly 30–37% of hash rate in early 2026 and five pools
construct most block templates `[SEARCH spark.money, secondary; not verified against pool data]`.
Work can also be used only as the *admission ticket* to a BFT committee with a known n ≥ 3f+1
(ByzCoin, Pass–Shi hybrid consensus, Solida) `[RECALL]`; that fits pqois's ordering sketch and
needs no stake, but it needs a reward to make anyone mine.

**Merge-mining** lets a second chain reuse another chain's hash work at near-zero marginal cost
to miners. Rootstock reports "83.96% of Bitcoin's total hashrate securing Rootstock" in Q2 2026
`[READ rootstock.io merged-mining report Q2 2026, via search extract]`; it pays miners fees in a
bitcoin-pegged asset, so it has no staking token, but its peg is a federation `[RECALL]`. The
known weakness is that participation is the miners' option: a merge-mined chain with few
participating pools can be dominated by one pool, as Namecoin was `[RECALL]`.

**Useful work.** Ofelimos is a "PoUW-based blockchain protocol whose consensus mechanism
simultaneously realizes a decentralized optimization-problem solver" with a security analysis
`[READ ~/archive/IACR-eprint-mirror/2021/1379.pdf, abstract only]`. Komargodski and
Weinstein give a proof of useful work for arbitrary matrix multiplication with "1+o(1)
multiplicative overhead" `[READ abstract, eprint 2025/685 via search]`. Pass (2026) models the
economics and concludes "the economic cost of a majority attack remains tied to the block reward"
`[READ ~/paperbin/2026-pass-economics-of-proof-of-useful-work-2606.06700.pdf, abstract
only]`. Hull and Sattath (2026) show "switching to PoUW may increase the total electricity
consumption" when demand for the useful work is elastic `[READ
~/paperbin/2026-hull-sattath-useful-work-can-increase-energy-use-2611.13131.pdf,
abstract only]`. Both results say the same thing for pqois: the security budget of any work-based
scheme is the reward paid, useful or not. I did not verify the 2026 deployment state of any
useful-work chain.

**Storage and space.**
- *Filecoin*: weight is proven storage; fast finality (F3, FIP-0086) runs GossiPBFT weighted by
  that power `[READ FIP-0086 summary, via search extract]`. In 2026 a draft FIP proposes a
  **stake-weighted** finality committee because "the storage base is declining and ... FIL needs a
  durable security and holding incentive"; it would cost "about 100M FIL" `[READ
  https://github.com/filecoin-project/FIPs/discussions/1288, opening post, draft created
  2026-07-21]`. Raw storage power "fell 5.7% from 26 September to 26 October 2026" `[READ
  cryptoeconlab.com, secondary analysis]`. Filecoin providers also pledge FIL as collateral
  `[RECALL]`, so it was never stake-free.
- *Chia*: proof of space plus a class-group VDF `[RECALL]`. The team is replacing the plot format
  ("Proof of Space 2.0", Chia 3.0 hard fork, every farmer replots) because farmers had found ways
  to substitute computation for stored space; the new format has "very little room left for
  compression" `[READ https://www.chia.net/blog/pos2-qa-recap-what-farmers-need-to-know/,
  2026-12-18, first half]`.

**Six questions.** (1) Scarce: energy and hardware, or disk. A third or a half of the resource,
rentable in some cases. (2) Join and leave freely; no one decides; history rewrite needs redoing
the work (the one family with an objective long-range defence), except for space, where old plots
are reusable and the VDF supplies the time ordering `[RECALL]`. (3) A misbehaving miner loses the
reward for orphaned work; there is no identity to hold accountable, which conflicts with pqois's
"accountability evidence a third party can check" direction. (4) Pay is issuance plus fees;
without a native coin the only examples are merge-mined chains paying fees in a pegged asset.
(5) Above. (6) Hash-based work is post-quantum up to Grover: Aggarwal et al. find Bitcoin's work
"relatively resistant to substantial speedup by quantum computers in the next 10 years, mainly
because specialized ASIC miners are extremely fast compared to the estimated clock speed of
near-term quantum computers" `[READ arXiv 1710.10377, abstract and §III.1 opening]`. Filecoin's
storage proofs are pairing-based SNARKs `[RECALL]`. VDFs: "without exceptions, all known practical
VDF constructions are broken by quantum algorithms"; a lattice VDF (Papercraft) is implemented
`[READ abstract, eprint 2025/879 via search; sizes not read]`.

**Strongest version.** Work as a committee-admission ticket in front of BFT (not as the fork-choice
rule), hash-based, with fees in an external asset. **Inherent pain:** it must pay for a real
resource continuously and it is anonymous. **Implementation pain:** pool concentration, plot
compression, shrinking storage base.

## 5. Vouching and web-of-trust admission

**How it works.** A new identity is admitted when enough existing members certify it. Members'
certifications are rationed and expire. The security argument is graph-theoretic: an attacker who
controls k real members' certifications ("attack edges") can admit a Sybil region whose size is
bounded by a function of k and the rationing parameters.

**Deployed: Duniter / Ğ1.** A person becomes a member with `sigQty` = 5 active certifications and
must satisfy a distance rule: a path of length ≤ `stepMax` = 5 from at least `xpercent` = 80% of
"referent" members. Each member holds at most `sigStock` (≥ 50) active certifications,
certifications expire (`sigValidity`), a member may issue one per `sigPeriod`, and membership must
be renewed (`msValidity`). The designers give the bound explicitly, "The maximum size of a Sybil
region therefore is: (sigStock-sigQty)*(1-(sigStock/5)^(5-stepAttackers))/(1-(sigStock/5))", and
state the aim: "To slow the growth of 'Sybil regions' to give enough time for the community to
react and isolate the threat" `[READ https://duniter.org/wiki/web-of-trust/deep-dive-wot/, rules
1–7 and the parameter-choice section; about two thirds of the page]`. The currency has "more than
7000 co-creator members" and migrated to a Substrate-based chain on 2026-03-07 `[READ
duniter.org/g1 and https://duniter.org/blog/duniter-v2/]`.

The part that matters for pqois: **Duniter v2's validators ("smiths") are themselves admitted by
vouching, with no stake.** A member of the web of trust is invited (`invite_smith`), accepts
(`accept_invitation`), is certified by existing smiths (`certify_smith`: "Certify an invited
Smith, which can lead the certified to become a Smith"), and then calls `go_online` to "join the
set of validators two sessions later"; `go_offline` leaves the same way `[READ
https://duniter.org/wiki/duniter-v2/doc/runtime-calls/, SmithMembers and AuthorityMembers
pallets]`. I did not read the smith thresholds (certifications needed, maximum smiths, inactivity
expiry), the number of smiths online in 2026, or how offences are punished; those are the facts
to get next (the pallet source is in the Duniter v2 repository). Version 1 used proof of work
with per-member difficulty among web-of-trust members `[RECALL]`. This is the only live chain I
found whose validator set is a vouched subset of a vouched population.

**Circles v2** (Gnosis Chain, deployed 2024-10) uses per-pair trust edges for a personal-currency
flow problem, not for validator admission `[READ docs.analytics.gnosis.io/protocols/circles, via
search extract]`.

**Social-graph Sybil defences and their limits.** SybilGuard and SybilLimit accept a bounded
number of Sybils per attack edge under the assumption that the honest region is fast-mixing;
SybilRank ranks by short random walks from trusted seeds `[RECALL]`. The 2013 survey by Alvisi et
al. states the problem with the assumption: "Social graphs do not seem to be fast mixing after
all, and the probability with which fake identities are accepted as friends is much higher than
anticipated" `[SEARCH snippet of oaklandsok.github.io/papers/alvisi2013.pdf]`, clarifies "the deep
connection between sybil defense and the theory of random walks", and advocates "a new goal for
sybil defense that addresses the more limited, but practically useful" local question (is this
node in my community?) `[READ same PDF, abstract only]`. Cheng and Friedman: "there is no
symmetric sybilproof reputation function"; for asymmetric ones "based on flow" they give
conditions for Sybil-proofness `[READ abstract, ACM 10.1145/1080192.1080202 via search]`. Shapiro's
group has a line on Sybil-resilient community growth by trust-graph connectivity and by "mutual
sureties" (vouchers who are penalised if the vouchee is exposed) `[SEARCH titles: Poupko, Shahaf,
Shapiro, Talmon 2019; Shahaf, Shapiro, Talmon, SocInfo 2020; neither read]`.

**ember's vouch gate** (prior-art §3.3): admit a key if it is a genesis seed, *or* vouched for by N
admitted members, *or* bonded above a minimum; a join is then ratified by ⌊2n/3⌋+1 of the
committee. `[INFERRED]` Reading it against the above:
- The three admission branches are a disjunction, so the gate is as weak as its weakest branch.
  If the bond is in an external asset the third branch is §7; if it is in pqois's own token it is
  ruled out.
- The vouch branch as described has no ration. Duniter's bound comes from `sigStock`, `sigPeriod`,
  `sigValidity` and the distance rule, not from `sigQty` alone. With only "N vouches", N colluding
  members can vouch for any number of keys; what then limits Sybils is the committee's two-thirds
  ratification, and the system is section 1 or 6 (incumbents co-opt) with vouching as a nomination
  step.
- The two-thirds ratification bounds an attacker holding under one third only if honest members
  refuse candidates they cannot distinguish from Sybils. That is a behavioural assumption, and it
  is where XRPL's and Stellar's criteria (track record as a non-voting node, diversity factors)
  and the mutual-surety idea do work that a bare vote does not.
- Vouches and the vote need a configuration identity (prior-art D0) so that a vouch from a member
  later evicted has a defined effect.

**Six questions.** (1) Scarce: certifications from real members, rationed per member and time.
A third of the validator set costs the attacker enough attack edges to grow a Sybil region to
that size under the ration; Duniter's formula with sigStock 50 gives a Sybil region of 45 when
the attackers sit at step 4 and 495 at step 3 `[READ formula; arithmetic mine]`. (2) Join by collecting certifications; rotation by
expiry and renewal; removal by expiry, by losing certifications, or (smiths) by going offline;
"the community" decides, with no named authority. Key loss: re-certification under a new key
(`change_owner_key`, `revoke_identity` exist as calls `[READ runtime-calls]`). Long-range: not
addressed in what I read. (3) Loss of membership and, with sureties, the vouchers' standing; needs
equivocation evidence plus the certification graph at the time. (4) Ğ1 pays a universal dividend
to every member; smith pay not read. (5) 7000+ members, one currency, mostly francophone Europe
`[SEARCH money2069.org for the geography]`; no validator-set incident found, none searched for
beyond the project's own pages. (6) Certifications are signatures (ed25519/sr25519 in Substrate
`[RECALL]`); hash-based or ML-DSA signatures replace them directly; the distance computation is
public graph arithmetic.

**Strongest version.** Duniter's full rule set (ration, expiry, distance to referents, renewal)
applied to a validator sub-web, with voucher liability added. **Inherent pain:** growth is slow
by design and geographically clustered; the bound holds only while members certify people they
know. **Implementation pain:** unrationed vouching.

## 6. Grassroots and constitutional membership

**How it works.** The participant set is part of a constitution that the participants amend by
their own supermajority; many independent instances can exist and later join. Prior-art D1 §2
covers Constitutional Consensus's protocol; this section is only its membership and federation
rules.

- **Amendment rule** (Constitutional Consensus §4, as read in D1 §2.1): P → P′ needs a
  σ-supermajority of the current P "plus the consent of every new member"; σ itself is raised only
  by the higher supermajority; at most one amendment per epoch; the old set signs `coronate`
  blocks and stops. An equivocator leaves only by such an amendment (D1 §2.4). Safety across
  amendments assumes every constitution in the sequence is safe; there is no treatment of old
  populations' keys (D1 §2.3).
- **Grassroots** is a formal property: "A protocol F is grassroots if ∅ ⊂ P ⊂ P′ ⊆ Π implies that
  TS(P) ⊂ TS(P′)/P", i.e. a group embedded in a larger one "can still behave as if it is on its
  own" and gains new behaviours by interacting. Agents are "each equipped with a self-assigned
  single and unique key-pair"; Sybil attacks are set aside with a pointer to the mutual-sureties
  paper `[READ ~/paperbin/2024-shapiro-grassroots-systems-concept-examples-implementation-2301.04391.pdf,
  §1 informal definition, Definition 9, and the model paragraph]`. A global validator set with a
  single genesis is not grassroots in this sense; a pqois that wanted the property would need
  independently started instances that can merge `[INFERRED]`.
- **Federation** (Shapiro and Talmon, v6 2026-05). Small communities govern directly; beyond
  "say, 100 members" they "select a small rotating assembly through sortition"; "Communities join
  parent federations through mutual consent and can leave unilaterally"; parent assemblies are
  "drawn from the populations of their children". The results are fairness theorems for seat
  allocation (Thm. 7.3 "EEP ⇒ EFR"; Thm. 8.8 "GFP is Eventually Fair"), with Constitutional
  Consensus named as the layer that realises the transactions. Sybil resistance is listed as
  future work: "our framework could in principle be extended with mechanisms providing protection
  against such attacks". The text names no randomness source for the sortition (no match for
  VRF, beacon or randomness) `[READ ~/paperbin/2025-shapiro-talmon-grassroots-federation-fair-governance-2505.02208.pdf,
  abstract, §1, theorem statements 7.3, 8.7, 8.8, and the future-work list; proofs not read]`.

**Six questions.** (1) Nothing is scarce by itself: membership is the incumbents' decision and
the model assumes one key per person. An attacker needs a σ-supermajority to rewrite the set, or
needs the honest members to admit its Sybils one amendment at a time. (2) Join: σ-supermajority
plus the joiner's consent. Leave: by amendment. Rate: one amendment per epoch, each costing a
finalised block plus a coronate round (D1 §2.3). Key loss and long-range: not treated. (3) An
equivocator loses its seat at the next amendment. (4) No payment model. (5) No deployment; no
measurements (D1 §2.3). (6) Signatures only; D1 §2.4 notes the papers assume key recovery from
signatures, which post-quantum schemes lack.

**Strongest version.** Constitutional Consensus's amendment and coronate rule with prior-art
D0, D4, D5, D7 added (the report's own §5.6 recommendation), under a Sybil rule taken from §1, §3
or §5. **Inherent gap:** the family supplies the *procedure* for changing membership and
deliberately no *criterion* for who deserves admission.

## 7. Borrowed security: an asset other than the chain's own token

**How it works.** Validators (or their backers) lock value that the chain's rules can destroy or
seize, but the value is some other asset: bitcoin, ether, a restaked token, a stablecoin; or the
chain reuses another chain's validators or miners outright.

| mechanism | what is locked or reused | still "staking"? | 2026 state |
| --- | --- | --- | --- |
| Babylon | BTC locked on Bitcoin, delegated to "Finality Providers" | yes: delegated, yield-bearing, slashable capital | Babylon Genesis is "a multi-staked CometBFT" chain: BABY stakers plus BTC stakers `[READ https://docs.babylonlabs.io/guides/overview/babylon_genesis/, consensus section]`; live since 2025-04-10 `[SEARCH]` |
| EigenLayer (now "EigenCloud" docs) | restaked ETH and ERC-20 "strategies" allocated to operator sets | yes | "AVSs can only slash an Operator's Unique Stake allocated to a single Operator Set"; slashed funds are "burned ... or redistributed" after a 7-day delay; "Native ETH cannot be redistributed" `[READ https://docs.eigencloud.xyz/eigenlayer/concepts/slashing/slashing-concept, via search extract]`. Slashing live on mainnet since 2025-04-17 `[SEARCH; one result says 2026]` |
| Symbiotic | "permissionless ERC-4626 capital pools that accept a single collateral asset"; "resolvers ... can veto invalid slashing attempts" | yes | `[READ resources.symbiotic.fi, via search extract]` |
| Cosmos Interchain Security | the Hub's ATOM-staked validators run the consumer chain | yes (ATOM) | **Being removed.** 2026-02-20 notice of "two upcoming software upgrade proposals": stop new consumer chains, then "remove the ICS module from the Gaia codebase". Reasons: "ICS struggled to find product market fit"; consumer chains "failed to provide sufficient revenue to the Hub to offset the cost of validating them"; "Validators take on additional risk for equivocation on consumer chains with minimal associated benefit"; Neutron left 2025-03 `[READ https://forum.cosmos.network/t/.../16682, first post]` |
| merge-mining | another chain's hash work | no: it is work, no capital locked on this chain | Rootstock about 84% of Bitcoin hash rate (§4) |
| bond in a stablecoin | a deposit in an asset issued on, or bridged to, the chain | economically yes (capital at risk); no issuance to stakers; no reflexive token price | no chain found that uses this as its base; Symbiotic and EigenLayer permit such collateral `[INFERRED from "single collateral asset"]` |
| continuous fee ("rent") | nothing locked; validator pays per second to stay active | no | Avalanche L1 validators since ACP-77 (§1.1) |

Plainly: Babylon, EigenLayer, Symbiotic and Interchain Security are staking in both the economic
sense (locked capital, delegated by passive holders, earning yield, slashable) and the sense the
SEC's 2026 interpretation uses ("staking digital commodities on a PoS Network", §11). They avoid
only the *own-token* part. A reward-free performance bond and a continuous fee are not staking in
the yield sense. Merge-mining is not staking at all.

**Six questions.** (1) Scarce: capital in the external asset. A third of the set costs a third of
the bonded value, which the chain does not control the price of; if the same capital secures many
chains (restaking), one corruption can pay several times `[INFERRED; this is the standard
restaking critique, not checked against a 2026 source]`. (2) Join by depositing; unbonding periods
give the long-range defence that stake gives; Babylon additionally timestamps into Bitcoin
`[RECALL]`. (3) Slashing. Babylon's uses extractable one-time signatures: signing twice reveals the
key `[RECALL]`. The bond must be seizable by this chain's logic: a bridge, a covenant on the other
chain, or an asset whose issuer honours the chain's verdict. An issuer that can freeze the bond is
inside the trust base `[INFERRED]`. (4) Pay must come from fees or from the chain's own issuance;
the Cosmos notice is direct evidence that fee revenue did not cover validators' costs for small
consumer chains. (5) Cosmos: three years, two large consumers, removal. (6) Not post-quantum
anywhere: Babylon's slashing relies on discrete-log one-time signatures and Bitcoin keys;
EigenLayer and Symbiotic on Ethereum (BLS, ECDSA) `[RECALL]`. A post-quantum equivalent of
"double-signing reveals the key" exists for one-time hash-based signatures (two Lamport/WOTS
signatures leak key material) but does not by itself move coins on another chain `[INFERRED]`.

**Strongest version.** A reward-free bond in an external asset, slashable on third-party-checkable
evidence, used as *one* of several admission conditions (ember's gate). **Inherent pain:** needs a
trusted path between the two ledgers; someone must pay the capital's opportunity cost.
**Implementation pain:** low consumer revenue (Cosmos), veto committees over slashing (Symbiotic
resolvers).

## 8. Sortition and subsampling on top of a membership base

**How it works.** From a large eligible population, pick a small committee (or a peer sample)
at random each round, so messages scale with committee size, not population. It adds no Sybil
resistance; it preserves the base's adversary fraction with a tail probability that depends on
committee size.

- **Algorand**: each account privately evaluates a VRF on a public seed and is selected with
  probability proportional to its weight; it reveals the VRF proof with its vote `[RECALL: Gilad
  et al., SOSP 2017, not re-read]`. In 2026 participation is token-weighted and rewarded:
  "Participating accounts must stake a minimum of 30,000 Algo to be eligible for rewards"; total
  staked rose "from 1,516M to 2,021M" between Q1 2025 and Q2 2026 `[READ algorand.co stake page and
  transparency report Q2 2026, via search extract]`.
- **Avalanche**: repeated polling of small random samples of validators, weighted by stake
  `[RECALL]`. Since ACP-77 the weight function of an L1 is whatever its validator-manager contract
  says (§1.1).
- **Random committees with public randomness** (a beacon, then a deterministic draw) need no VRF;
  Tempo's leader choice is of this kind, "a verifiable random function (VRF) over the committee's
  threshold signature" `[READ tempo docs]`.

**What the layer needs from the base.** (a) A *weight function* everyone computes identically
from committed state, and for which splitting one identity into many does not raise total weight:
stake, work and storage have this; named sets and personhood have it trivially (weight 1 each,
identities scarce by admission); vouch graphs have it only after the ration. (b) An *unpredictable
common seed*. (c) Either *private self-selection* (VRF: hides the committee until it speaks, which
resists targeted denial of service) or *public selection* (simpler; committee known in advance).
(d) Committee sizes large enough for the tail bound, which grow as the tolerated adversary
fraction approaches one third `[RECALL: Algorand uses committees in the thousands for final
votes]`.

**Post-quantum cost.**
- Lattice VRFs: LaV "achieves a VRF output size of about 10.3 KB" with unlimited evaluations;
  the earlier LB-VRF is limited to "1-5" evaluations per key `[READ abstract of eprint 2022/141 via
  search]`.
- Hash-based VRFs: a 2026 construction builds "a post-quantum secure, key-updatable VRF ... from
  symmetric cryptographic primitives" on a multi-layer XMSS `[READ
  ~/archive/IACR-eprint-mirror/2026/052.pdf, abstract and first page; sizes not read]`.
  Proofs will be of the order of a hash-based signature (kilobytes) `[INFERRED]`.
- No VRF at all: with n ≥ 3f+1 known validators, a common coin opened from a quorum's shares
  (prior-art §5.8: HashRand, the DAG coins) gives public sortition from hashes alone; pqois's
  COMMIT already carries a release share, so the seed could ride on it `[INFERRED]`. What is lost
  is secrecy of the next committee or leader.
- Federation-scale sortition (§6) for assemblies needs the same seed; the paper leaves it open.

**Pain.** Subsampling hides concentration instead of fixing it: the sampled population is still
the base. Avalanche's and Algorand's incidents are in other lanes' scope; none found that was
caused by sortition itself (not searched specifically).

## 9. Trusted hardware and device attestation

**How it works.** A hardware vendor's attestation key vouches that a node runs given code, or
that a device is a distinct physical unit. One attested device, one unit of weight.

- **Proof of elapsed time** (Intel, Hyperledger Sawtooth): each enclave draws a wait time; the
  shortest wait leads. A 2017 analysis showed the scheme fails once a small, sub-constant fraction
  of enclaves is compromised `[READ title and venue only, Chen et al., SSS 2017; the bound is
  RECALL]`. Sawtooth is no longer actively developed `[RECALL]`.
- **State of enclaves in 2025–26**: TEE.fail shows "bus interposition attacks on DDR5 server
  memory can be constructed cheaply by hobbyists"; with an extracted provisioning key "we are able
  to sign our own attestation keys ... thereby completely breaking SGX and TDX security
  guarantees", and demonstrates extraction of a Secret Network node key `[READ https://tee.fail/,
  via search extract]`. Any membership rule of the form "one attested enclave, one vote" inherits
  this: an attacker with physical access to one machine can mint attested identities.
- **Device and DePIN attestation** (phone or sensor attestations, coverage proofs): the root of
  trust is the device vendor or a location oracle; I did not survey 2026 deployments. Humanode
  runs its biometric matcher in AMD SEV-SNP VMs it operates (§3), so its personhood claim is in
  part a trusted-hardware claim.

**Six questions.** (1) Scarce: vendor-certified devices; a third of the set costs that many
devices, or one physical break. (2) Join by attestation; revocation by the vendor's revocation
list; the vendor decides. (3) Loss of the device's standing. (4) Any. (5) Above. (6) Attestation
chains are ECDSA today `[RECALL]`; post-quantum attestation depends on vendors.

**Strongest version.** Hardware as a second factor that raises the cost of running many nodes
from one operator, never as the base. **Inherent pain:** the vendor is a single point; physical
attacks are cheap.

## 10. Reputation systems proper

**How it works.** Past observed behaviour produces a score that grants weight, leader slots or
admission.

- **Within an admitted set (safe, and deployed).** HammerHead: "In every round, the fastest 2f+1
  parties to vote for a leader's proposal increase their respective scores ... the f validators
  with the lowest score ... lose their schedule slots"; scores are computed from the committed
  DAG so all validators agree; "a drastic 2x latency reduction and up to 40% throughput increase
  when suffering faults (100 validators, 33 faults)" `[READ
  ~/paperbin/2023-tsimos-kichidis-sonnino-kokoriskogias-hammerhead-leader-reputation-2309.12713.pdf,
  abstract, §1, and the score paragraph of §3]`. Reputation here reallocates leader slots among
  identities that are already scarce; it cannot be Sybil-attacked because it admits no one.
- **As an admission criterion (used informally).** XRPL's default-list review and Stellar's Tier 1
  both require a public operating record before admission (§1, §2). The scorer is a foundation or
  each incumbent.
- **As the Sybil defence itself (limited by theorem).** Cheng and Friedman: no symmetric
  reputation function is Sybil-proof; flow-based asymmetric ones can be (§5). Anduin (Circle
  Research, 2026-11) is a current instance: provider ratings from payment-graph "paths linked to
  a buyer's existing trusted network", including "a max-flow rating"; on 66M agent transactions
  "rating manipulation costs 20% of those buyers' total spend and is around 23× harder to
  manipulate than" collaborative filtering `[READ
  ~/paperbin/2026-anduin-sybil-resistant-agentic-reputation-2611.05586.pdf, abstract
  only]`. `[INFERRED]` The theorem lines up with practice: the reputation schemes that resist
  Sybils are personalised and anchored in a trusted seed (a UNL, a quorum slice, a buyer's own
  payment history), and a personalised score is not a single global validator set. Turning it
  into one needs an agreed seed set, which is a genesis list (§1).

**Six questions.** (1) Scarce: time served and observed good behaviour; an attacker buys it by
running honest nodes for long enough (a sleeper attack) or by buying reputable operators.
(2) Rotation is the point (HammerHead swaps f slots per schedule); removal by low score.
(3) Loss of slots or of standing. Needs agreed, on-chain evidence of performance, not only of
equivocation. (4) Any. (5) HammerHead numbers above (laboratory). (6) No cryptography of its own.

**Strongest version.** Reputation computed from the ordered log, used for leader scheduling and
as a published criterion for admission votes. **Inherent limit:** it orders the admitted; it
does not admit.

## 11. Legal position of token-staked operators and of the alternatives

Not legal advice. This reports what the documents say, dated, and marks what I could not check.
United States unless stated.

### 11.1 Token staking

- **2023-02-09, SEC v. Kraken (settled).** The SEC "charged ... Kraken, with failing to register
  the offer and sale of their crypto asset staking-as-a-service program, whereby investors
  transfer crypto assets to Kraken for staking in exchange for advertised annual investment
  returns of as much as 21 percent"; $30 million `[READ
  https://www.sec.gov/newsroom/press-releases/2023-25, first paragraph]`. The target was a
  custodial intermediary's programme, not validators.
- **2025-05-29, staff statement.** "It is the Division's view that 'Protocol Staking Activities'
  ... in connection with Protocol Staking do not involve the offer and sale of securities"
  `[READ https://www.sec.gov/newsroom/speeches-statements/statement-certain-protocol-staking-activities-052925,
  the "Division's View" paragraph]`. **2025-08-05**, a second staff statement on liquid staking,
  with a supporting statement by Commissioner Peirce and a dissent by Commissioner Crenshaw noting
  that activity which "deviates from the numerous factual assumptions" is outside it `[SEARCH
  sec.gov titles and snippets; the statement itself fetched, not read]`.
- **2026-03-17, Commission interpretation** (Release Nos. 33-11412, 34-105020; 91 Fed. Reg. 13714,
  2026-03-23). This is the Commission, not staff. It defines "digital commodity" ("a crypto asset
  that is intrinsically linked to and derives its value from the programmatic operation of a
  crypto system that is 'functional' ... rather than from the expectation of profits from the
  essential managerial efforts of others") with a list of examples, and states: "Protocol Staking
  Activities, in the manner and under the circumstances described in this release, do not involve
  the offer and sale of a security". Covered: solo staking, self-custodial staking with a third
  party, custodial arrangements, and service providers including "Liquid Staking Providers"; a
  parallel section covers protocol mining. It says of itself that it "does not supersede or
  replace the Howey test" `[READ https://www.sec.gov/files/rules/interp/2026/33-11412.pdf, table
  of contents, §II.A definition, §V.B.2–3; perhaps a tenth of the release]`. The words
  "permissioned" and "proof of authority" do not occur in it `[READ, text search]`. `[INFERRED]`
  An interpretation binds no court and a later Commission can change it.
- **Legislation, as of 2026-12-21.** The Digital Asset Market Clarity Act (H.R. 3633) passed the
  House in 2025 `[RECALL for the date, 2025-07-17]`, was reported by Senate Banking with a
  substitute on 2026-06-01, and on **2026-09-15 "Cloture on the motion to proceed to the measure
  not invoked in Senate by Yea-Nay Vote. 49 - 50"**; a motion to reconsider was entered the same
  day and is the latest action listed `[READ https://www.congress.gov/bill/119th-congress/house-bill/3633/all-info,
  all-actions table, fetched 2026-12-21]`. It is not law. A stand-alone Blockchain Regulatory
  Certainty Act of 2026 (S. 3611: non-controlling developers and service providers are not money
  transmitters) was introduced 2026-01-12 and referred to committee `[SEARCH congress.gov
  snippet]`. The stablecoin statute that did pass (GENIUS Act, Public Law 119-27, 2025) defines
  "digital asset service provider" so that it "does not include ... developing, operating, or
  engaging in the business of validating transactions or operating a distributed ledger" `[READ
  govinfo PLAW-119publ27, §2(7)(B)(iv)]`; that exclusion is for that Act's purposes.
- **EU.** "MiCA does not contain provisions specific to staking. It does not therefore prohibit
  staking, and staking as such is not subject to specific requirements or licensing"; staking
  *services* by intermediaries are treated with custody (European Commission answer of
  2024-06-20) `[READ https://www.esma.europa.eu/publications-data/questions-answers/2067]`. A
  later answer says a service provider may not stake clients' assets for its own account `[SEARCH
  ESMA_QA_2607]`. On 2026-09-30 ESMA's response to the Commission's MiCA review proposed "Targeted
  requirements for staking, lending, and borrowing services", and noted that "1 July 2026 marked
  the end of the MiCA transitional period" `[READ ESMA75-113276571-1721, executive summary]`. I
  did not check how MiCA treats validators as such.
- **Tax.** Rev. Rul. 2023-14: "the fair market value of the validation rewards received is
  included in the taxpayer's gross income in the taxable year in which the taxpayer gains dominion
  and control" `[READ https://www.irs.gov/pub/irs-drop/rr-23-14.pdf, holding]`. A 2026 Tax Court
  memorandum (T.C. Memo. 2026-46) applies the same test to rewards credited on a platform:
  "he could convert the tokens to cash at any time" `[SEARCH snippet of the opinion on irs.gov]`.
  Whether newly created tokens are income at creation was litigated in *Jarrett* and not decided
  on the merits `[RECALL]`. I did not check 2026 legislative proposals on staking tax.
- **Sanctions.** OFAC's 2021 guidance names "technology companies, exchangers, administrators,
  miners, wallet providers, and users" as the industry it expects to run "a tailored, risk-based
  sanctions compliance program" `[READ OFAC "Sanctions Compliance Guidance for the Virtual
  Currency Industry", introduction and §III opening]`. After the 2022-08-08 Tornado Cash
  designation, most Ethereum blocks were for a time built through relays that filtered sanctioned
  addresses `[RECALL]`; a tracker reports the censoring-relay share at 19.1% on 2026-10-10
  `[SEARCH shattered.io citing mevwatch.info; secondary]`. The Fifth Circuit held in *Van Loon*
  (2024-11) that immutable contracts were not sanctionable property `[RECALL; SEARCH]`, and on
  2025-03-21 Treasury "exercised our discretion to remove the economic sanctions against Tornado
  Cash" `[READ https://home.treasury.gov/news/press-releases/sb0057, via search extract]`. One
  developer was convicted in 2025 of conspiring to operate an unlicensed money-transmitting
  business `[RECALL; 2026 developments not checked]`. I found no OFAC enforcement action against a
  validator, and did not search exhaustively.
- **Partnership liability.** *Samuels v. Lido DAO* (N.D. Cal., 2024; month 2024-11 is `[RECALL]`): "Samuels has adequately
  alleged that Lido DAO is not immune from suit. Specifically, he has alleged that Lido is a
  general partnership within the meaning of California law"; and he "has adequately alleged that
  all the investors except Robot Ventures are general partners and therefore liable for Lido's
  conduct", which the court says includes "Lido's failure to register its crypto tokens as
  securities" `[READ
  the opinion's introduction, via caselaw.findlaw.com]`. This is a pleading-stage ruling. An
  appeal on arbitration was noticed 2025-09-05 `[READ joint status report, CourtListener snippet]`
  and reportedly argued 2026-11-18, undecided `[SEARCH, secondary]`. *CFTC v. Ooki DAO* (N.D. Cal.,
  default judgment 2023-06-08): judgment "against defendant Ooki DAO ... in the amount of
  $643,542" with a permanent injunction `[READ judgment text, via search extract]`; the court
  treated the DAO as an unincorporated association that could be sued and served through its
  forum `[RECALL]`.

### 11.2 What the alternatives are exposed to instead

- **Named, contract-bound validators** (§1). (a) They are identifiable persons in known
  jurisdictions, so sanctions, court orders and regulators can reach each one directly; XRPL's own
  2026 page tells institutions "Your own KYC, AML and sanctions duties still apply" `[READ]`.
  (b) Their duties come from an operating agreement, association membership or service-level
  contract (Arc's "Uptime SLAs" `[READ]`; Hedera's LLC and Libra's Swiss association `[RECALL]`),
  which gives ordinary contract liability and a defined entity to sue. (c) If they are paid in a
  coin the network mints, the securities question returns without any staking: Digital Asset's
  2026-10-30 letter asks the staff to confirm "that the Staff will not recommend enforcement
  action ... when Canton Coin is minted programmatically by Super Validators, Validators and
  application providers", arguing that "No sponsor or promoter calculates the rewards" `[READ]`.
  I did not find the staff's response. (d) A closed group that controls admission to shared
  infrastructure can raise competition-law questions `[INFERRED; no source read]`.
- **A vouched or self-amending set with no legal wrapper** (§5, §6). `[INFERRED, uncertain]` A
  group that votes on its own membership and jointly runs a fee-earning service resembles the
  facts pleaded in *Samuels* and *Ooki* more than a set of independent solo stakers does. Whether
  it is a partnership would turn on profit-sharing and joint control; no decision on a validator
  set was found. The wrappers used in practice are a foundation or association (Canton, Libra), an
  LLC of members (Hedera), or a statutory nonprofit association such as Wyoming's `[SEARCH]`.
- **Fee-paid validators and money transmission.** The GENIUS Act exclusion quoted above and the
  pending S. 3611 point one way; FinCEN's 2019 guidance on network-access providers is the
  existing federal text `[RECALL; not fetched]`. Uncertain where validators of a payments chain
  also hold a threshold key that gates transactions (pqois's release shares): that is closer to
  control than passive validation `[INFERRED]`.
- **Personhood.** Biometric and identity data bring data-protection law; World has been ordered
  to stop or change collection in several countries `[RECALL; not checked for 2026]`.
- **External bonds and restaking.** Within the 2026 interpretation only if the bonded asset is a
  "digital commodity" staked "on a PoS Network"; a reward-free bond in a stablecoin is not
  described there `[INFERRED from READ scope text]`.
- **Miners.** Covered by the interpretation's protocol-mining section `[READ table of contents;
  section body not read]`.

## 12. Options table

| approach | systems (2026) | cost | what it buys | pain observed | PQ status |
| --- | --- | --- | --- | --- | --- |
| Named set, authority or foundation admits | Tempo (4+), Arc (~12), XRPL default list (35+), Hedera council | Nothing per identity; an admissions process; one pen-holder | Fast BFT with known n; legal accountability; no token | Key-custody concentration (Ronin 5 of 9, RECALL); XRPL 64-minute stop 2025-02; set stays small | Signatures swap directly; deployed systems use ed25519/BLS/DKG |
| Named set, incumbents vote | Canton (13 nodes, ~60 weight-holders); Constitutional Consensus (paper) | Two-thirds vote per change; one epoch per amendment | No single pen-holder; rule is on-chain | Weight-holders outnumber machines; minted-coin rewards raise securities question | As above; handoff certificate is the one transferable PQ object (prior-art §5.6) |
| Quorum slices | Stellar (7 Tier 1 orgs × 3 nodes) | $160–1,800/month per org; slice monitoring | No admitting authority; minority can persist | 67-minute halt 2019-05; 2-node single point 2019-01; converged on a standard list | Signatures only |
| Personhood | Idena (43 miners online), Humanode (70 validators); World (18M people, not validators) | Recurring ceremony or biometric; a verifier someone runs | Equal weight per person | Counts follow subsidies; AI and rental; vendor enclave | Presence is non-cryptographic; credentials are pairing or discrete-log today |
| Work (incl. merge-mined, useful) | Bitcoin; Rootstock (84% merge-mined); proposals | Continuous resource spend paid by a reward | Open entry, objective history | Pool concentration; needs a coin or pegged fees; anonymous | Hashes: Grover only. Best of all families |
| Space / storage | Chia, Filecoin | Disk plus VDF or SNARK proofs; Filecoin also collateral | Lower energy | Chia replot for compression; Filecoin storage base falling and a draft move to stake | VDFs and Filecoin SNARKs are not PQ; lattice VDF exists |
| Rationed vouching | Duniter Ğ1 (7000+ members; vouched "smith" validators) | Slow growth; graph computation at admission | No authority, no capital | Geographic clustering; bound depends on members' diligence | Signatures only |
| External-asset bond or restaking | Babylon, EigenLayer, Symbiotic; Cosmos ICS (being removed) | Capital cost; trusted path between ledgers | Slashable capital without own token | ICS failed commercially; slashing veto committees | Not PQ anywhere deployed |
| Continuous fee | Avalanche L1 validators | Ongoing payment in external asset | Sybil cost without lock-up or yield | Not a deterrent for misbehaviour, only a rate limit (INFERRED) | n/a |
| Sortition (layer) | Algorand, Avalanche sampling | A VRF or beacon; committee-size tail bounds | Sub-linear messages per decision | Inherits base's concentration | Lattice VRF ~10 KB; hash VRF; or hash-based common coin |
| Trusted hardware (layer) | PoET (dormant); Humanode's enclave | Vendor trust | Cheap one-device-one-vote | TEE.fail 2025: forged attestations | Vendor-dependent |
| Reputation (layer) | HammerHead/Sui leader schedule; XRPL and Stellar admission records | On-chain performance evidence | Better leaders; an admission criterion | Cannot admit by itself (Cheng–Friedman) | n/a |

## 13. Open variables for pqois

Each is a choice this piece leaves open. No winner is picked.

1. **Who holds the pen.** (a) One administrator or foundation list (Tempo, XRPL). (b) The
   incumbents' supermajority, as a constitutional amendment (Canton, Constitutional Consensus).
   (c) Each node's own trust choices (Stellar). *Decides:* whether pqois keeps "n ≥ 3f+1 known
   validators" (c conflicts with it unless slices are symmetric); how small the launch set is
   (with 4 to 7 validators, (a) and (b) are the same people); the legal reading of (b) without a
   wrapper (§11.2); whether a dissenting minority must be able to continue on its own.
2. **What makes an identity scarce** (the admission criterion that the pen-holder applies).
   (a) A named organisation with a public record as a non-voting node plus diversity factors
   (XRPL's criteria). (b) Rationed vouching with expiry, distance and possibly voucher liability
   (Duniter's smith sub-web). (c) A reward-free bond in an external asset, or a continuous fee.
   Also live but weaker on today's evidence: personhood, a work ticket. *Decides:* who pqois's
   validators are meant to be (institutions, or individuals who know each other); a simulation of
   the Sybil-region bound for ember's gate with and without a ration on a realistic trust graph;
   Duniter v2's smith parameters and a year of its operating data; whether validator anonymity is
   wanted at all (it conflicts with third-party-checkable accountability).
3. **The disjunction in ember's gate.** Keep "seed OR N vouches OR bond" (as weak as the weakest
   branch), or make it a conjunction for some classes (vouches AND a small bond), or collapse it to
   "nomination by vouch, admission by two-thirds". *Decides:* the same simulation, and which
   branch pqois can make accountable (a vouch has a signer to blame; a bond has capital; a seed
   has neither after genesis).
4. **What misbehaviour costs.** (a) Removal only. (b) Removal plus forfeiture of an external
   bond. (c) Removal plus contract liability of a named party. *Decides:* which offences pqois can
   prove to a third party (prior-art §3.11: today one, signed equivocation; early or withheld
   release of a share is the open one, see L19); whether any external asset is seizable without a
   trusted bridge or issuer.
5. **How validators are paid.** (a) Nothing; validators are parties that need the chain (XRPL,
   Stellar). (b) Fees in the asset users transact in, split equally or by measured performance
   (Humanode, Arc, HammerHead-style scores). (c) Validators pay to take part (dues or a
   continuous fee) and earn fees. A minted coin weighted by activity (Canton) is a fourth option
   that avoids staking but not the securities question. *Decides:* per-validator running cost with
   post-quantum vote sizes (Stellar's is $160–1,800 a month for three nodes; pqois's bandwidth is
   the unknown); whether pqois has a native asset at all; Humanode's evidence that validator count
   tracks subsidy.
6. **History-rewrite defence with nothing to slash.** (a) A chain of handoff certificates
   (coronate sets) plus a weak-subjectivity window in which clients must refresh. (b)
   Forward-secure, key-evolving hash-based vote keys, so a past set's keys cannot sign its past
   epochs again. (c) Anchoring configuration digests in an external ledger. *Decides:* the cost of
   stateful hash-based signatures in the vote path (prior-art F); whether operators can be relied
   on to erase old key state; which external anchor pqois would accept in its trust base.
7. **Set size and sampling.** (a) A small committee where everyone votes (tens). (b) A larger
   eligible population with a public draw from a hash-based common coin carried on COMMIT shares.
   (c) Private self-selection by a post-quantum VRF. *Decides:* the size of the eligible population
   that variable 2 can actually produce (every stake-free system surveyed has under 100 active
   validators, Canton 13 nodes); VRF proof size (about 10 KB lattice, kilobytes hash-based)
   against a coin that costs nothing extra; whether hiding the next leader matters for pqois's
   denial-of-service model.
8. **One global instance, or instances that federate.** (a) One genesis, one set. (b) Grassroots:
   independently started instances that can merge, with assemblies chosen by sortition
   (Shapiro–Talmon). *Decides:* whether the layer-0 and "scale-free" ambitions in the common brief
   are meant literally; (b) needs a Sybil rule that works locally and a beacon for sortition, both
   open in the papers.
9. **Legal form of the validator group.** (a) None. (b) An association, foundation or LLC with an
   operating agreement. (c) Bilateral service contracts with one entity. *Decides:* the Ninth
   Circuit's and any later rulings in *Samuels*; the SEC staff's answer to the Canton request;
   whether market-structure legislation passes. This is for counsel; the survey only locates the
   documents.

Conflicts with pqois working directions: token staking (Hedera's weighting, BNB, VeChain, Plasma,
Idena's second factor, Filecoin's draft) is ruled out; Tempo's threshold-BLS-and-DKG shape and
Babylon's extractable signatures use pairings or discrete logs; quorum slices and anonymous
work-based entry conflict with "n ≥ 3f+1 known validators" and with accountability evidence.

## 14. What I did not read

- **Papers read only in part.** Losa–Gafni–Mazières and García-Pérez–Gotsman: abstract and §1
  (no theorems). Shapiro–Talmon federation: abstract, §1, theorem statements, future work (no
  protocol rules R1/A1, no proofs). Grassroots Systems: definition and model only. Ford 2020,
  Siddarth et al., Alvisi et al., Cheng–Friedman, Pass, Hull–Sattath, Ofelimos,
  Komargodski–Weinstein, the 2026 hash-based VRF, Papercraft, Anduin: abstracts. HammerHead:
  abstract, §1, one paragraph of §3. Aggarwal et al.: abstract and the opening of §III.1.
- **Not read at all, cited from memory or titles.** SybilGuard, SybilLimit, SybilRank; Poupko et
  al. and Shahaf–Shapiro–Talmon (mutual sureties), which are the closest formal treatment of
  ember's vouch gate and should be read next; Chase–MacBrough and Amores-Sesar–Cachin–Mićić on
  XRPL's overlap requirements; Gilad et al. (Algorand); Chen et al. on proof of elapsed time;
  ByzCoin, Pass–Shi, Solida; the Libra white papers (the file `~/paperbin/libra-2019.pdf`
  is the unrelated zero-knowledge paper by Xie et al.); Choi–Manoj–Bonneau on beacons (in
  paperbin); the Stellar whitepaper.
- **Deployed-system facts left at `[RECALL]` or `[SEARCH]`.** Arc's mainnet date and validator
  list (secondary sites; docs.arc.io read only through a search extract); Tempo's fee asset;
  Hedera's 2026 council size and its stake weighting; VeChain's activation date; XRPL's 2025 halt
  (news report; no formal post-mortem found); Ronin; Bitcoin pool shares; Stellar's Tier 1 count;
  BrightID, Proof of Humanity, Encointer, Polkadot personhood and World's regulatory history in
  2026; EigenLayer's slashing date (two search results disagree: 2025-04-17 and 2026-04-17) and
  any actual slashing events; Babylon's and Symbiotic's amounts; Algorand's committee sizes.
- **Duniter v2 smiths**: thresholds, online count, offences, pay. Only the call list was read.
- **Thin parts of the piece.** Trusted hardware and device attestation (no 2026 DePIN survey);
  useful-work deployments in 2026 (none verified); merge-mining incidents; proof-of-authority
  client rules (Clique, QBFT) from memory; incidents caused by sortition (none searched).
- **Legal.** The 2025 liquid-staking statement, the body of the 2026 interpretation's mining
  section, the full *Samuels* opinion beyond its introduction, the Ooki order (the judgment
  snippet only), *Van Loon*, FinCEN's 2019 guidance, MiCA's treatment of validators, any 2026
  tax legislation, the SEC staff's response to the Canton request, and non-US/EU jurisdictions
  were not read. congress.gov was read on 2026-12-21; anything after the 2026-09-15 entries would
  not have been listed if the page lags.
- No ePrint paper was missing from the mirror, so nothing was appended to WANTED.md.

## 15. Files

Written:
- `~/dev/pqois/docs/landscape/01-sybil-membership.md` (this file).

Scratch (`<scratch>`, about 15 MB):
- helper scripts `s.sh`, `f.sh`, `x.sh`, `g.sh`, `g.py`, `h2t.py`;
- `search/*.txt`: 65 saved search results (about 66 Kagi queries in all);
- `dl/`: fetched pages and PDFs with `.txt` extractions, including `sec-interp-2026.txt`,
  `sec-staking-2025.txt`, `sec-liquid-2025.txt`, `sec-kraken-2023.txt`, `canton-sec-noaction.txt`,
  `clarity-allinfo.txt`, `genius.txt`, `esma-2067.txt`, `esma-mica-review.txt`, `rr2314.txt`,
  `ofac-vc-guidance.txt`, `samuels.txt`, `ooki-order.txt`, `cosmos-remove-ics.json`, `acp77.txt`,
  `fil-1288.txt`, `duniter-wot.txt`, `duniter-calls.txt`, `duniter-v2.txt`, `humanode.txt`,
  `stellar-tier1.txt`, `stellar-company.txt`, `xrpl-validators-2026.txt`, `xrpl-faq.txt`,
  `vip253.txt`, `hedera-decent.txt`, `chia-pos2.txt`, the Tempo, Arc and Plasma doc pages, and
  first pages of ePrint 2026/052 and 2021/1379 from the local mirror.

Added to `~/paperbin/` (each `.pdf` with its `.txt`):
- `2019-kim-kwon-kim-is-stellar-as-secure-as-you-think-1904.13302`
- `2020-ford-identity-personhood-digital-democracy-pseudonym-parties-2011.02412`
- `2020-siddarth-ivliev-siri-berman-who-watches-the-watchmen-proof-of-personhood-2008.05300`
- `2017-borge-kokoriskogias-jovanovic-gasser-gailly-ford-proof-of-personhood-popcoin`
- `2013-alvisi-clement-epasto-lattanzi-panconesi-sok-sybil-defense-social-networks-sp13`
- `2017-aggarwal-brennen-lee-santha-tomamichel-quantum-attacks-on-bitcoin-1710.10377`
