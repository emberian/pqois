# L23 sub-lane A: breadstuffs execution, admission, networking, bridges, staking

Repository read: `~/dev/breadstuffs` at HEAD `93f2893d8` (2026-11-21), 10,605 commits
[RAN `git log --oneline | wc -l`]. All paths below are relative to that repository unless they start
with `/`. Read-only; nothing built or run except `git log`, `git show`, `rg`, `sed`, `wc`.

Tags: `[READ path:line]` = I opened those lines. `[READ, doc claim]` = a document says it and I did
not check the code. `[RAN]` = command output. `[INFERRED]` = my conclusion from the reads.

Provenance warning. Almost every document in this repository was written by agent lanes. The
ones I lean on are dated and cite `file:line`; where I could, I checked them against code. Two
documents were stale against the code in ways that matter here, and I say so where it comes up
(`docs/reference/node.md` on in-place commit; `CLAUDE.md` on `effects_hash`). ember's own voice
appears in commit subjects ("sweep-up commit (sorry claudes)") and in decisions recorded inside
agent documents ("yeah rekeying is ALWAYS always approved :)", `HANDOFF-2026-08-11-codex.md:205`).

A second audit corpus exists outside the repository and is the best single source of known
problems: `~/dev/claudesplosion/` (2026-09-29, 23 read-only lanes over breadstuffs,
then six over minidregg; `99-SYNTHESIS.md` separates "confirmed at source" from "lane-reported").
The lanes relevant here are `11-turn-cell-core.md`, `12-node-consensus.md`,
`13-bridges-lightclients.md`. Its README says "These are leads, not verdicts" (`00-README.md:13`).

---

## 0. Maturity at a glance

[RAN: per directory `git log --oneline -- <dir> | wc -l`, first and last commit date, Rust line
count, and count of `#[test]`/`#[tokio::test]` attributes. Attribute counts are not pass rates.]

| dir | commits | first | last | Rust lines | test attrs |
|---|---|---|---|---|---|
| cell | 333 | 05-19 | 09-30 | 62,416 | 897 |
| turn | 682 | 05-19 | 11-06 | 119,865 | 1,146 |
| coord | 73 | 05-19 | 09-29 | 10,507 | 139 |
| intent | 133 | 05-20 | 09-29 | 27,679 | 448 |
| token / macaroon | 45 / 24 | 05-19 | 09-30 | 8,740 / 4,435 | 163 / 58 |
| captp | 61 | 05-23 | 07-31 | 17,688 | 289 |
| net | 43 | 05-19 | 08-09 | 9,011 | 105 |
| wire | 91 | 05-19 | 08-05 | 10,810 | 102 |
| node | 694 | 05-20 | 10-01 | 153,440 | 888 |
| exec-lean / dregg-lean-ffi | 93 / 222 | 06-22 / 05-30 | 09-30 / 11-06 | 25,421 / 34,954 | 179 / 232 |
| bridge | 384 | 05-19 | 08-11 | 48,345 | 482 |
| chain (Rust only) | 117 | 05-20 | 09-25 | 2,080 | 22 |
| eth-lightclient / cosmos-lightclient | 17 / 6 | 07-11 | 07-29 | 11,157 / 3,115 | 182 / 45 |
| solana-lock / cosmos-lock | 4 / 1 | 07-11 / 07-13 | 07-13 | 3,737 / 1,035 | 54 / 12 |
| solana-settlement / cosmos-settlement | 7 / 6 | 07-13 | 08-08 | 2,509 / 1,510 | 24 / 12 |

The first commits in these directories are dated 2026-05-19. Most stop by 2026-10-01; `turn`
and `dregg-lean-ffi` have commits to 11-06 [RAN, table above]. A handoff written 2026-08-11 says
"the whole breadstuffs project is two months old" [READ `HANDOFF-2026-08-11-codex.md:220`], which
undercounts against the commit dates by about three weeks. "Ember selected Mini as the New
World construction home, with Bread as reference" on 2026-09-19 [READ `HORIZONLOG.md:47-49`].

What ran for real:
- A LAN federation of four verified nodes on two machines (the build host Linux, a Mac), July 2026, on
  which a client-signed Transfer finalized on all four nodes [READ, doc claim
  `GOAL-FEDERATION.md:412-421`]. I did not verify this; the same document records its own earlier
  false positives ("a pgrep SELF-MATCH", `:316-319`).
- A public "first devnet" serving games (`arcade.dregg.net`) [READ
  `~/dev/dregg-devnet-archives/README.md:1-45`].
- One testnet settlement on Base Sepolia (section 8).
- There is no mainnet anything. "REALITY GATE: nothing is on mainnet" [READ
  `docs/INTERCHAIN-AUDIT-2026-07-25.md:17`].

---

## 1. Object model: cells

What a cell is.
- `Cell` = id, Ed25519 `public_key`, `token_id`, `state` (nonce, signed `i64` balance, 16 field
  slots plus committed overflow maps), `permissions` (eight per-action `AuthRequired`), a
  capability list (`CapabilitySet`), a `CellProgram` (post-transition predicate), `mode`
  (`Hosted` or `Sovereign`), lifecycle [READ, doc claim `docs/reference/cells.md:34-52`, which
  cites `cell/src/cell.rs:249-299`].
- `id = H("dregg-cell-id-v1", public_key ‖ token_id)` [READ, doc claim `cells.md:55-64`]. The node
  enforces `turn.agent == derive_raw(signer, blake3("default"))` [READ
  `node/src/signed_turn_validation.rs:269-273`].
- So a cell is an account-style object with one owning key, and sharing happens through
  capabilities and permissions, not through an owned/shared type. A cell becomes "shared" by
  setting a permission to `AuthRequired::None` plus a program, or by handing out capabilities.
  The clearest statement of the consequence is `docs/FINDING-federation-wide-settlement.md:13-29`:
  an operator-signed Transfer can only move value from an operator-owned cell, and a cell that
  every replica must hold identically cannot be operator-owned [READ].
- Value is a balance inside the account cell. `Effect::Transfer { from, to }` puts both cells in
  the write set [READ `turn/src/conflict.rs:205-208`]. Notes (`NoteSpend`/`NoteCreate`,
  nullifier set) are the separate consume-once form [READ, doc claim
  `docs/reference/turns.md:118-129`, `cells.md:260-275`].
- `Sovereign` mode: "the federation stores only a 32-byte state commitment and the agent provides
  full state in each turn" [READ, doc claim `cells.md:66-71`]. A sovereign witness is checked for:
  stored commitment equals the witness's old commitment, an Ed25519 signature over a
  federation-bound message, `sequence == last + 1`, and (since about September) the effects hash
  [READ, lane claim `~/dev/claudesplosion/11-turn-cell-core.md:8-21, 35`]. This is the
  nearest thing in breadstuffs to a per-object version number.

What a turn is.
- `Turn` = agent, nonce, call forest (tree of actions, each with authorization, preconditions and
  effects), fee, `valid_until`, `previous_receipt_hash`, `depends_on`, proof bundles [READ, doc
  claim `turns.md:18-25`]. 34 effect kinds [READ, doc claim `turns.md:93-96`]; 11 authorization
  kinds including `HybridSignature` (Ed25519 and ML-DSA-65) [READ, doc claim `turns.md:47-88`].
- Each agent has its own receipt chain. Admission and finalization both require
  `turn.previous_receipt_hash == agent's current head` [READ
  `node/src/signed_turn_validation.rs:719-722`]. The executor also requires
  `agent.state.nonce() == turn.nonce` [READ, doc claim `turns.md:201-204`].
- Consequence [INFERRED from the two checks plus the unconditional staging rollback in section 2]:
  one agent can have only one turn in flight. The next turn must name a receipt hash that exists
  only after the previous turn has been ordered and executed. README confirms the user-visible
  shape: "Each mutating step waits for its turn to be APPLIED before narrating the next" [READ
  `README.md:122-124`].

Known problems in this layer, named by the authors.
- "The system's *meaning* is a few tens of thousands of lines. Everything else is hand-instantiated
  derivation output, welds between parallel abstractions, and twins" [READ
  `~/dev/minidregg/ATLAS.md:25-26`].
- The kernel is provably three verbs (`create`, `gwrite`, `move`) and that result was "Never
  executed" [READ `ATLAS.md:45-47`; the theorem exists, `metatheory/Dregg2/Substrate/VerbCompression.lean:1007`].
- `effects_hash` was in the signing message and compared against nothing ("A sovereign owner signs
  `H(Transfer 10)`, the executor applies `Transfer 20`, and it commits") [READ `CLAUDE.md:28-35`].
  Closed later: `TurnError::EffectsHashMismatch` is now constructed at
  `turn/src/executor/execute.rs:1700` [READ, lane claim `99-SYNTHESIS.md:284-286`]. `CLAUDE.md`
  still describes the old state.
- A zero federation id selects a signing message with no federation in it, kept for old tests
  [READ, lane claim `11-turn-cell-core.md:70-80`].
- Phase 1 of `execute` (fee debit and nonce tick) is never rolled back by the executor; each
  caller must undo it on refusal. Twelve MCP handler sites did not, leaving "RAM `(9 500 000, 1)`
  against a durable image reading `(10 000 000, 0)`" [READ `HORIZONLOG.md:3217-3245`].

---

## 2. Execution relative to ordering, and the admission path

Answer: since 2026-07-21 the node is order-then-execute, with a speculative execution at
admission that is always rolled back.

The path, in code.
1. `POST /turns/submit` decodes a `SignedTurn` and calls `submit_signed_turn` after a per-IP rate
   limit (60 per 60 s) [READ `node/src/api.rs:5716-5733`; limit value READ, doc claim
   `docs/reference/node.md:170-172`].
2. `stage_signed_turn_admission` [READ `node/src/signed_turn_validation.rs:700-742`]:
   `begin_restore_point`; claim the signer's actor cell if this is its first turn; verify the
   Ed25519 signature, the agent-id binding and (when `require_pq`) the ML-DSA half
   [`:259-290`]; check the agent's receipt-chain head [`:719-722`]; provision Transfer destination
   stubs; run the executor through `execute_via_producer`; capture touched pre-images; roll back
   **unconditionally**.
3. On `Committed` (which here means admitted) the handler queues an asynchronous proof, publishes
   the turn on the `dregg/turns/v1` gossip topic, and calls `blocklace.submit_turn` [READ
   `api.rs:5868-5890`].
4. `submit_turn_payload` [READ `node/src/blocklace_sync.rs:1687-1790`]: with more than one
   participant the payload is staged in `pending_payloads` and carried by this node's next round
   block; with one participant a block is produced immediately.
5. A single finality-executor task wakes on new blocks, waits 150 ms, recomputes the finalized
   order, and executes pending finalized blocks one at a time [READ `blocklace_sync.rs:7638-7700`].
6. `execute_finalized_turn` re-decodes, re-validates the whole signed-turn perimeter, and executes
   on an isolated candidate ledger; a finalized payload that fails any check gets a durable
   `FinalizedPayloadRejectionRecord` with a deterministic reason code and writes nothing else
   [READ `blocklace_sync.rs:9392-9420, 9485-9520`; record type
   `signed_turn_validation.rs:746-757`].

So validity is checked twice: at admission (signature, agent binding, PQ half, receipt head,
nonce, fee balance, full speculative execution) and again after ordering. The comment in the
handler is explicit: "Consensus FINALIZATION is the sole authoritative application at EVERY
committee size: the rollback is unconditional ... an `accepted:true` that never finalizes moved
nothing" [READ `api.rs:5770-5778`].

It was not always so, and not every ingress follows the rule.
- `docs/reference/node.md:226-234` still describes `/turns/submit` committing in place and then
  gossiping. That is the pre-07-21 execute-then-order design. The code comment says a reader who
  trusted the old text "came to POST an envelope and then assert on `state.ledger`: red for nine
  days" [READ `api.rs:5778-5783`].
- The Postgres queue drainer committed in place and submitted nothing to consensus until
  2026-07-30: "It was the only ingress that mutated authoritative state outside consensus" [READ
  `node/src/submit_queue_drainer.rs:46-52`].
- `POST /turns/submit-encrypted` still executes and commits in place on the receiving node and
  does not submit to the blocklace: the success arm appends the receipt, commits the restore
  point, queues a proof and returns [READ `api.rs:6269-6370`, commit of the restore point at `:6322`]. I found no guard that refuses it on
  a multi-node federation [INFERRED from reading that arm; I did not read the whole handler tail].
- The "organ" services (trustlines, court, channels) run their turns through `run_signed_turn`,
  which executes and appends a receipt on the node's own ledger [READ
  `node/src/trustline_service.rs:447-490` plus a grep of the body: `append_receipt` present, no
  blocklace call].
- The two-phase-commit "co-turn" path commits on the coordinator's live ledger when votes reach
  the threshold, and discards the commit message: `match active.coordinator.commit(&mut s.ledger,
  height) { Ok(_commit_msg) => { info!("... atomic forest committed across participants") }`
  [READ `blocklace_sync.rs:5976-5990`].
- A fallback at admission the authors flagged: when the Lean producer is unavailable the Rust
  result is committed with only a `warn!` [READ, lane claim `99-SYNTHESIS.md:163-168`, confirmed
  shape at `node/src/executor_setup.rs:608-617`].

There is no mempool in the usual sense.
- A block payload is one turn: `enum Payload { Turn(Vec<u8>), TurnBundle(..),
  ConsensusTimedTurnV1(..), Ack, Checkpoint{..}, MembershipVote{..}, Data(..) }` [READ
  `blocklace/src/finality.rs:46-70`]. No batching.
- The node joins the `dregg/turns/v1` topic to publish, but the only `gossip.subscribe` call in
  `node/src` is for the blocklace topic [READ `blocklace_sync.rs:5097-5105`; RAN `rg -n
  "\.subscribe\(&" node/src` → that line and one test], and `PeerMessage::PublishTurn` is matched
  only inside `net/src/gossip.rs` tests [RAN `rg -n PublishTurn`]. So a turn reaches the DAG only
  in a block authored by the node it
  was submitted to [INFERRED]. That node can censor it; nobody else can include it.
- Fees: the whole fee is debited in phase 1; split 50% proposer, 30% treasury, remainder to a
  "fee well" [READ `turn/src/executor/finalize.rs:860-950`]. The node only wires the fee well
  [READ `node/src/executor_setup.rs:421-427` (the call is `:426`)]; `set_proposer_cell`/`set_treasury_cell` have no
  caller outside tests [RAN `rg`]. So on the node every fee-paying turn writes one global cell.
  A fee-exempt "coordination" class exists for own-cell event-only turns under a 10,000-computron
  ceiling [READ `node/src/executor_setup.rs:248-263`, `turn/src/executor/costs.rs:33-57`].
- Time: a block producer chooses the consensus time of its turn within a 300 s forward bound:
  "CTM1 permits a producer to choose any value in the interval, including the maximum on every
  turn" [READ `blocklace/src/finality.rs:76-82`].

What went wrong with execute-after-ordering. These are the findings that most affect pqois.

(a) The finalized order was not append-only. The implemented ordering function differed from
Cordial Miners: "CM's τ orders the anchor's own causal past ... Our τ orders the union of the
causal pasts of whichever ratifiers this node currently happens to hold — a set that grows every
time a late block arrives" [READ `docs/reference/CONSENSUS-FROM-SOURCE-2026-08-08.md:38-41`]. A
late honest block could be spliced into the middle of the already-executed prefix. The live
devnet logged "tau finalized order PREFIX SHIFTED (reorg-by-catchup) ×27" [READ, doc claim
`GOAL-FEDERATION.md:352-354`]. Fixed in `d182d10fc` on 2026-08-08 [READ
`CONSENSUS-FROM-SOURCE-2026-08-08.md:3-12`]. (The consensus lane owns the detail.)

(b) The execution cursor hid the problem instead of refusing. It tracks executed blocks by
identity and executes "the finalized blocks not yet executed, in the CURRENT tau order" [READ
`node/src/execution_cursor.rs:19-33`]. Result: "two honest nodes apply the same finalized set in
different sequences — a lagged node applies a catch-up block at the END, a prompt node applies it
MID-PREFIX"; the module's own summary is that the identity cursor "preserves LIVENESS
(exactly-once) and abandons the ORDER AGREEMENT" [READ
`CONSENSUS-FROM-SOURCE-2026-08-08.md:300-309`]. With per-agent receipt chains the two nodes then
give opposite verdicts on the same turn.

(c) A state fork between honest nodes ran for 27 hours unnoticed. "The 2026-08 fork was three
honest nodes against one honest node whose EXECUTOR computed a different root" [READ
`node/src/finalization_votes.rs:976-981`]. The authors' analysis: "our fork was undetectable, not
unattributable. No component compared the two roots" and "Consensus accountability attributes
disagreement about *what was said*. Our fork was a disagreement about *what was computed*" [READ
`docs/reference/READING-ACCOUNTABILITY-2026-08-08.md:32-34, 162-164`]. Their instruction: "Move
the state root inside `valid(b)` so a divergent executor produces an *invalid block*" [`:595-597`].
What was built afterwards is detection only: a post-execution finalization vote signs
`(block_id, merkle_root, receipt_stream_root)`, and conflicting verified votes raise
`verified_root_splits`, which makes `/status` unhealthy since 2026-09-30 [READ
`node/src/api.rs:200-210`, `docs/reference/node.md:141-153`].

(d) The verified decider in the loop was too slow. The Lean finality gate recomputed the whole
order per poll: "28 blocks→54ms, 31→663ms, 32→870ms, 34→6770ms, 35→9169ms" [READ, doc claim
`GOAL-FEDERATION.md:247-252`]; root cause list-backed caches, O(n³), fixed with
`@[implemented_by]` hash maps [`:264-272`]. Separately, the blocking Lean FFI on an async worker
starved the QUIC runtime so that "every dial times out" [`:61-65`].

(e) Health reporting lied. On a single-validator node `/status healthy` could not go false when
no turn ever finalized [READ, lane claim `12-node-consensus.md:58-73`]; a later fix added the
turn-lag and root-split conjuncts [READ `node/src/api.rs:3101-3119` via grep].

(f) The checkpoint pipeline is unwired: "`PersistentStore::store_checkpoint` has zero callers
repo-wide, nothing ever constructs a `Payload::Checkpoint`" [READ `blocklace_sync.rs:7729-7737`].

---

## 3. What the Lean executor covered versus Rust

- The Lean kernel executor is `execFullForestG`; exported entries include
  `dregg_exec_full_forest_auth` and `dregg_exec_handler_turn` [READ
  `metatheory/Dregg2/Exec/FFI.lean:2451, 3040` via grep]. 523 `@[export]` lines across
  `metatheory/` [RAN], of which 132 are in `Exec/FFIDirect.lean`.
- Theorems about it, as stated [READ `metatheory/Dregg2/Exec/FullForestAuth.lean:994-1082`]:
  - `execFullForestG_conserves_exact`: if `execFullForestG s f = some s'` then
    `recTotalAsset s'.kernel b = recTotalAsset s.kernel b` for every asset `b`. No other hypothesis.
  - `execFullForestG_no_amplify`: every delegation edge satisfies
    `capAuthConferred (attenuate e.1 e.2) ⊆ capAuthConferred e.2`.
  - `execFullForestG_unauthorized_fails`: `gateOK na s = false` implies the forest returns `none`.
  These are statements about the Lean model's state type, over integers; ATLAS records that
  modelling ℤ instead of the deployed field "hid four verdict-A soundness gaps" [READ
  `ATLAS.md:195-198`].
- In the node, `execute_via_producer` makes the Lean result authoritative only for turns whose
  every effect is in the "root-agreeing" set; other turns run on the Rust executor with a logged
  fallback [READ `node/src/executor_setup.rs:520-633`]. `/status` reports the count as 18 [READ,
  doc claim `STATUS.md:92-93`]. The mappable list has 22 kinds; kinds outside it (for example
  `CreateCell`, `SetProgram`, `Promise`, `Notify`, `ExerciseViaCapability`, `BridgeMint`,
  `CreateCellFromFactory`, `PipelinedSend`) always fall back to Rust [READ
  `exec-lean/src/lean_shadow.rs:440-560`]. The exact note-spend route is fenced onto Rust
  [`executor_setup.rs:551-557`].
- Exported distributed deciders: blocklace finalization order (`dregg_blocklace_finalize`,
  `dregg_tau_order`), finalization quorum, strand admission, round advance, CapTP handoff/drop/
  pipeline, 2PC decide, causal order, shared budget [READ
  `metatheory/Dregg2/Distributed/FinalityGate.lean:172-176, 353-357, 544-548`,
  `Exec/DistributedExports.lean:141-144, 276-278, 367-370, 455-458, 580-583, 668-671`].
- What Lean did not cover: admission (signature envelope, PQ identity anchoring, receipt
  continuity), persistence, the execution cursor, gossip, the fee split, and every side
  accumulator ("The verified Lean producer does not yet project the exact FNS3, commitment, or
  revocation side accumulators" [READ `executor_setup.rs:545-550`]).

---

## 4. The coordination dial, the fast path, Stingray, tiers

This is the cold question's centre. Everything that would let an operation skip total ordering
existed either as Lean statements or as code off the live path. The one piece of live-path code,
the owned-cell fast path, was deleted as unusable.

4.1 Lean statements (abstract, Mathlib, no executor consults them).
- `IConfluent I := ∀ x y, I x → I y → I (x ⊔ y)` over a join-semilattice state;
  `Tier1Eligible I := IConfluent I`; `cardLeOne_not_iconfluent` is the worked non-example [READ
  `metatheory/Dregg2/Confluence.lean:30-80`].
- A four-tier ladder `causal < ackThreshold < bft < constitutional` with a linear order [READ
  `metatheory/Dregg2/Finality.lean:30-50`]; a turn "commits at the join (max)" of the tiers of
  the cells it touches, and tier 1 is admissible iff the invariant is I-confluent [READ
  `metatheory/Dregg2/Exec/CellFinality.lean:1-25`].
- No Rust counterpart: `rg "FinalityTier|Tier::Causal|TierMap|finality_tier|AckThreshold"` over
  the Rust tree finds only comments in `dregg-merge` [RAN]. ATLAS classifies this family as
  "parallel proofs no live code runs (JointTurn/Coordination/Polis: 0 sorry, kernel-clean,
  disconnected)" [READ `ATLAS.md:203-206`].
- The cell-program constraints carry the classification only as comments: "single-cell serial
  execution makes it safe today (n=1 collapses the bound), n>1 forces ordering on the cell. NOT
  i-confluent" [READ `cell/src/program/types.rs:846-851`].

4.2 Rust off the live path.
- `dregg-query::classify` grades *read queries* as `Monotone` or `FinalizedDependent` (CALM)
  [READ `dregg-query/src/classify.rs:1-90`].
- `dregg-merge` (1,229 lines) is an off-chain CvRDT merge runtime with a gate that refuses a
  bounded counter; its only consumer is `dregg-umem` [READ `dregg-merge/src/lib.rs:1-78`; RAN
  `rg -l dregg_merge`].
- `coord` advertises three layers: causal chaining, 2PC, Stingray bounded counters [READ
  `coord/src/lib.rs:1-67`]. In the node: no `CausalLedger`/`CausalDag` use [RAN]; private legs are
  `#[cfg(test)]` [READ `coord/src/lib.rs:100-101`]; the shared-budget observation path had no
  caller: "None of these three methods has a caller outside this file. The whole
  blocklace-observation path is unwired, which is why the mis-key survived the cutover" [READ
  commit `81658dd50` message, 2026-07-26]. That commit also found every observed debit "was
  charged to nobody".
- Stingray on the node is one thing: when a trustline has seeded a per-node in-memory
  `budget_coordinators` entry, the finalized-turn executor gets a `BudgetGate` whose slice is that
  node's remaining share [READ `node/src/blocklace_sync.rs:10270-10285`]. It is a fee-versus-slice
  check inside ordered execution; it does not let anything skip ordering. The trustline module
  header says the machinery "was stillborn at exactly one joint: `init_budget_coordinator` had
  ZERO callers" before that weld, and that remote silos are out of scope ("n = 1 collapses it")
  [READ `node/src/trustline_service.rs:3-9, 51-52`].
- What the Lean Stingray model proves is a bound on overspend, and the bound can exceed the
  balance. `overspend_bounded_by_f_ceiling`: given at most `f` corrupted agents each spending at
  most `ceiling balance f`, their total is at most `f * ceiling balance f`. The file's own witness
  is `f = 2`, balance 10,000, ceiling 6,000, adversarial spend 12,000 [READ
  `metatheory/Dregg2/Coord/SharedBudgetDynamics.lean:159-180`]. I did not compare this with the
  Stingray paper (arXiv 2501.06531), which is not in paperbin or in `breadstuffs/pdfs/`.
- 2PC "co-turns" are live as HTTP routes and gossip messages, with signed votes and a
  height-based deadline [READ commit `4fdb4c9f1` message], but the commit applies only on the
  coordinator (section 2).

4.3 The owned-cell fast path: live-path code, never usable, deleted.
- `turn/src/fast_path.rs` (1,441 lines) described itself as "Owned-cell fast path: LUTRIS-style
  consensusless agreement for single-owner turns. A turn qualifies for the fast path if and only
  if all cells in its write set are owned solely by the signer", finality by a certificate of
  2f+1 validator `TurnSign`s, with a `CellLockTable` [RAN `git show
  a9f75d8a4^:turn/src/fast_path.rs | sed -n 1,30p`]. `turn/src/execution_path.rs` classified a
  turn as `FastPath` iff `depends_on` is empty and every write-set cell has the agent's public
  key [RAN `git show a9f75d8a4^:turn/src/execution_path.rs`].
- Deleted 2026-09-30 in `a9f75d8a4`, "Delete the owned-cell fast path: it signed with a public key
  as its seed" [READ commit message]. The reasons given:
  - the lock handler passed the node's public key as the signing seed, so anyone could derive the
    signing key;
  - the resulting verifying key was not on the roster, so "every honestly issued `TurnSign` was
    refused `UnknownValidator` ... The feature could not certify anything";
  - "Had a certificate ever assembled, `execute_certified_turn` would have run the turn straight
    against the node's ledger, outside blocklace ordering";
  - "Nothing else consulted `NodeState.cell_lock_table`; the consensus path never took those
    locks, though the module header called the table 'the single coordination point between fast
    path and consensus path'";
  - no shipped client called the four routes.
- Earlier findings on the same module: the May audit found the "signatures" were BLAKE3 hashes
  keyed on public identities [READ `audits/AUDIT-turn-executor.md:31`]; claudesplosion found the
  documented nonce check was never made, absent cells took no lock, the budget refund did not
  exist, and four of thirteen error variants (nonce, budget, lock expiry, dependencies) had no
  raiser [READ `11-turn-cell-core.md:132-142, 261-263`].
- A structural point the deletion commit does not make [INFERRED]: with balances stored in
  account cells, a payment to anyone else writes the recipient's cell, so it is never fast-path
  eligible under the "all write-set cells owned by the signer" rule. And every fee-paying turn
  writes the global fee well. The account model and the fee model both defeat the owned-object
  split before any protocol bug does.

---

## 5. Precedents for sealing, tickets and threshold release

Three things in breadstuffs look like pieces of the pqois sealing plan. None is a
consensus-level encrypted mempool.

- `EncryptedTurn` [READ `turn/src/encrypted.rs:1-52`]: the body is encrypted to the *receiving
  executor's* static X25519 key; public parts are the agent id, a submitter-declared conflict set
  (256-bit Bloom filter over touched cells, "submitter-declared and unverified"), and a signed
  `claimed_nonce` and `min_fee`. Admission checks the signature and the nonce and fee claims
  against the agent cell; after decryption the turn is re-checked against the claims. The header
  states "there is no validity STARK in the tree". The nonce/fee checks were themselves added
  only on 2026-09-30 after claudesplosion found them "signed and compared against nothing" [READ
  `99-SYNTHESIS.md:275-280`; RAN `git log --grep=99-SYNTHESIS` shows `be60da819`]. The node
  decrypts at ingress and commits locally (section 2).
- The trustless intent engine [READ `intent/src/trustless.rs:1-36`]: seven layers, "Encrypted
  intent broadcast via gossip → consensus-determined batch boundary → threshold decryption
  ceremony → open solver competition → STARK proof → challenge window → atomic compound turn".
  It is present in `NodeState` with HTTP routes [RAN `rg` `node/src/state.rs:623`,
  `api.rs:7540-7601`]. The threshold scheme under it is a placeholder: Shamir over GF(256) of a
  symmetric epoch key from a trusted dealer, and "the 'public key' is actually the epoch ID plus
  the raw symmetric key (which the submitter needs to encrypt)" [READ
  `federation/src/threshold_decrypt.rs:8-21, 34-45`]. So any submitter can decrypt every other
  submitter's intent in that epoch. claudesplosion adds that batch membership, duplicate intent
  use and height have error variants with no raiser [READ `11-turn-cell-core.md:144-158`]. A
  `dregg/decryption-shares/v1` topic is joined and never subscribed [RAN, section 2].
- Private dependent turns [READ `node/src/private_dependent_turns.rs:1-10`]: a client pre-arms a
  signed turn, the node seals it under a node-local key, and releases it into ordinary ingress
  when a named promise resolves, with claim-before-submit for at-most-once. Single custodian.

The useful lesson for ticketed lanes is the admission shape: the encrypted envelope carries a
signed, cheap-to-check claim (agent, nonce, minimum fee) that is checked before ordering and
re-checked after opening. The parts that were never built are the ones pqois needs: binding the
claim to the content before decryption, and a verified conflict declaration.

---

## 6. Networking

What exists.
- `net/` (9,011 lines, 105 test attributes): QUIC via `quinn` 0.11; self-signed ECDSA-P256
  certificates with `rustls` on the `ring` provider [READ `net/src/node.rs:164-174, 336`,
  `net/Cargo.toml:11-13`]; application-level identity by Ed25519-signed gossip envelopes [READ
  `net/src/gossip.rs:15-22, 1165-1170`].
- Gossip is Plumtree-style: eager set of 3, IHave/Graft with a 500 ms timer, Prune, anti-entropy
  every 30 s capped at 1,024 hashes and 256 KiB, seen-set of 100,000 with 300 s TTL [READ
  `net/src/gossip.rs:1-25, 50-98`]. Dandelion++ stem with probability 0.9 at ten or more peers,
  an anchor hop below five [`:264-300`].
- Backpressure learned from a real failure: per-connection cap of 32 in-flight outbound streams
  because the uncapped version produced "a self-sustaining stream storm" that dropped "exactly
  the blocks/votes needed to finalize" [READ `gossip.rs:103-116`; fix commit `bd31e2d05`,
  2026-06-29].
- `peer_score.rs`: reputation, graylisting, at most a fixed number of eager peers per /16, capped
  exponential request backoff; cites Heilman et al. [READ `net/src/peer_score.rs:1-45`]. A redteam
  test file `redteam/tests/net_eclipse_attacks.rs` uses it [RAN `rg -l dregg_net::`].
- Self-forming mesh from one bootstrap by periodic self-advertisement; a rate-limited join-request
  channel [READ `gossip.rs:88-93, 185-199`].
- `wire/` (10,810 lines) is a separate TCP, length-prefixed postcard protocol for cross-silo token
  presentation and CapTP; it is not used by the node [READ `wire/src/lib.rs:1-50`; RAN `rg -l
  dregg_wire::` shows only `teasting/` and `captp/`]. Two framing bugs are recorded: a truncated
  frame reads as a clean close, and the length cast precedes the size check [READ, lane claim
  `11-turn-cell-core.md:160-170`].
- The blocklace layer does its own push, pull and frontier exchange on one topic on top of this
  [READ function list `blocklace_sync.rs:6178-6602`].

Maturity: ran on the two-machine LAN federation. Known incidents: the stream storm above; "the
block was delivered and never dequeued — E1 was a scheduling failure inside the receiver" (commit
`e17c7313d`, 07-30); "HEAD has been calling a gossip API that did not exist" (commit `b13fb9186`,
08-08); a peer frame cap of 16 MiB applied before authentication [READ, lane claim
`12-node-consensus.md:148-152`]; the epoch-compatibility handshake has no caller on any connect
path [READ, lane claim `11-turn-cell-core.md:58-64`].

Fit with pqois: the structure (Plumtree, stem, peer scoring, stream budgets) is reusable. The
cryptography is classical throughout (ECDSA-P256 TLS, X25519 key exchange via `ring`, Ed25519
envelopes) and would have to be replaced. The mismatch with the pqois sketch is larger than the
cryptography: there is no transaction dissemination to other proposers at all.

---

## 7. CapTP, custody receipts, fraud proofs

- `captp/` (17,688 lines, 289 test attributes, last commit 07-31): promise pipelining, sturdy
  refs, a swiss table, distributed GC, three-party handoff, store-and-forward relay, an OCapN
  netlayer [READ, doc claim `docs/reference/captp.md:9-13`]. Lean models with a differential
  corpus replayed by `captp/tests/pipeline_registry_differential.rs` [READ, doc claim
  `captp.md:147-155`; the test files exist, RAN `ls captp/tests`].
- Consumers are `wire/src/server.rs`, `dregg-sdk-net`, redteam tests, and apps; not the consensus
  path [RAN `rg -l dregg_captp::`]. The May audit's verdict: "The *data structures* ... are in
  place and individually well-tested. The *wiring* between them ... is largely a stub" [READ
  `audits/AUDIT-distributed-semantics.md:5`]. I did not check how much of that was closed later.
- A recorded failure of the "verified gate" pattern: the handoff decision was changed to fail
  closed when the Lean gate is absent, the module documentation still promised a Rust fallback,
  and "a gate nobody registered refused honest handoffs"; the wire reply charged the refusal to
  the honest presenter as amplification [READ commit `1a2093acf` message, 2026-07-27].
- The part that maps onto pqois's "accountability with an external judge":
  - `captp/src/custody.rs`: a relay signs a `CustodyReceipt` ("this box, held for this owner, WILL
    be delivered to `new_root` or refunded, by height `accept_by`"); "a dropped message is
    convictable, an honest relay is safe"; the adjudicator "reads the CELL, not the disputant",
    using a sticky content-addressed delivery-witness bit so that a later reorg or overshoot does
    not convict an honest relay [READ `captp/src/custody.rs:1-45`]. Lean twin
    `Dregg2.Exec.Custody` with `accepted_and_dropped_is_convictable` and
    `honest_relay_not_slashable` [READ, doc claim, same lines].
  - `captp/src/fraud_proof.rs`: verdict is "a PURE FUNCTION of two owner-held inputs: the
    operator's own signature and the owner's own cell"; a premature proof acquits, a forged
    promise convicts nobody [READ `captp/src/fraud_proof.rs:1-45`].
  - Wired to a slash turn through `node/src/relay_slash_submit.rs`, tested on a solo node [READ
    `:1-45`].
  The signatures are Ed25519 only.

---

## 8. Bridges and light clients: what the far side checks

"Bridge" in `docs/DESIGN-bridge-synthesis-mvp2.md` means a Lean spec-to-program equivalence, not
a chain bridge [READ `:1-20`]; it is irrelevant to this lane.

Deployed: one thing. `DreggSettlement` plus a Groth16 verifier on Base Sepolia (chain 84532),
one settle transaction, "Fixture turn; dev-ceremony trusted setup ... dev single-party Groth16
ceremony (toxic-waste-known), not production MPC. Proof-gen ≈ 5-7 min/proof on M2 Max" [READ
`chain/DEPLOYMENTS.md:1-21`]. Also a Mina devnet account holding a registered wrap verification
key, with the warning "a registered key is account state, not a verdict on a proof" [READ
`HANDOFF-2026-08-11-codex.md:15-27`].

| direction | what the verifier on the other side checks | deployed? | source |
|---|---|---|---|
| dregg → EVM (state root) | Groth16 (BN254 pairing) over 25 BabyBear lanes `genesis‖final‖numTurns‖chainDigest`; the Groth16 wraps a BN254-native "shrink" of the STARK apex; VK from a single-party ceremony | Base Sepolia, one fixture proof | [READ `chain/DEPLOYMENTS.md`; lane claim `13-bridges-lightclients.md:13`] |
| dregg → Solana / Cosmos (state root) | same Groth16 statement and same VK (alt_bn128 syscalls; arkworks) | local tests only | [READ, lane claim `13:19, 21`; doc claim `CHAIN-INVENTORY-GROUNDED.md:14-16`] |
| EVM vault withdraw / escrow release | an SP1 proof through the SP1 gateway, plus `isProvenRoot`; no in-repo guest program commits the bound vault and chain id | not deployed | [READ, lane claim `13:11-12, 81-84`] |
| Solana lock unlock / escrow release | M-of-N Ed25519 oracle signatures only; no proof; one signature authorizes both unlock and escrow release; oracle set fixed by first caller | not deployed | [READ, lane claim `13:17-18, 40-56`] |
| Cosmos lock release | M-of-N Ed25519 oracle signatures and `IsProvenRoot` | not deployed | [READ, lane claim `13:20`; `INTERCHAIN-AUDIT:58-60`] |
| foreign chain → EVM peer registry (Hyperlane ISM) | Groth16 over `[chainId, height, rootHi, rootLo]`; the committee root the light-client proof used is not a public input, and height is unconstrained for ETH and Tendermint | not deployed; interop adapters "attest NOTHING today" | [READ, lane claim `13:15-16, 27-38`; `INTERCHAIN-AUDIT:24-27`] |
| Ethereum → dregg (holdings, deposits) | Altair sync committee: BLS12-381, at least 2/3 of 512, SSZ finality and execution branches, EIP-1186 proofs, weak-subjectivity store; decision rendered by a Lean export over Rust-computed projections | off-chain library; tested on captured mainnet data | [READ, doc claim `CHAIN-INVENTORY:17-19`; lane claim `13:22, 112`] |
| Cosmos → dregg | `tendermint-light-client-verifier` plus a Lean gate; ICS-23 membership | library, tests | [READ, lane claim `13:23`] |
| Solana → dregg | Tower-BFT: Ed25519 votes, 2/3 stake, bank-hash, account inclusion; but "mainnet evidence feed DESIGNED not built → every Solana lock stays consensus_verified=false"; the devnet path is an M-of-N oracle mirror | oracle mirror on devnet | [READ `INTERCHAIN-AUDIT:80-81`; `CHAIN-INVENTORY:40-44`] |
| Midnight → dregg | re-executing observer trusts the RPC's GRANDPA finalized head; inclusion Merkle is over a BLAKE3 placeholder | no | [READ `INTERCHAIN-AUDIT:61-66`] |
| Mina ↔ dregg | dregg → Mina: 40 of 40 wrap public-input words agree and a key is registered, no Pickles proof exists; Mina → dregg: "built, largely not yet run in production" | key on Mina devnet | [READ `HANDOFF-2026-08-11-codex.md:11-45`] |
| Stripe → dregg | HMAC webhook (trusted oracle); zkTLS path named, prover absent | no | [READ `bridge/src/lib.rs:95-108`] |
| dregg's own light client | one recursive STARK over the whole turn chain against a pinned recursion-VK fingerprint; plus a committee-signed per-turn anchor (`TurnAnchorV1`) | library | [READ `lightclient/src/lib.rs:1-45`; doc claim `node.md:99-153`] |

The interchain audit's summary: the read-only light clients are sound, the custody and mint half
is "TRUSTED (bridge-hack-shaped) in the classic places" [READ
`docs/INTERCHAIN-AUDIT-2026-07-25.md:21-27`]. Its one critical finding (the Ethereum relayer
hard-coded `consensus_verified: true` over RPC data) is marked closed [`:6-10`].

Three "trust ceiling" items the authors name for everything that wraps a STARK: the FRI
extraction floor is undischarged; the gnark STARK verifier (about 12M R1CS) is hand-written and
only differentially tested; the Groth16 key is forgeable by whoever ran the ceremony [READ
`docs/reference/CHAIN-INVENTORY-GROUNDED.md:27-35`].

Fit with pqois: every on-chain verifier here is a BN254 pairing check or a classical signature
quorum. None is post-quantum. The outbound design (STARK → BN254 shrink → Groth16) is the
standard way to make a hash-based proof cheap on an EVM chain, and it gives up post-quantum
soundness at the last step.

---

## 9. Staking, slashing, fees, treasury

- Admission of validators is "HYBRID stake-OR-vouch": a signed `Bond` at or above `min_bond`, or
  vouches from rooted members [READ `federation/src/admission.rs:1-10, 104-110, 178-189`].
- Equivocation evidence is a wire value (`blocklace/src/evidence.rs`, 478 lines) and
  `federation/src/court.rs` (547 lines) slashes registry bonds and burns an order-insensitive
  evidence digest [READ `node/src/equivocation_court_service.rs:4-9`].
- The node-side court gives the bond a value carrier: `POST /court/bond` escrows stake in a bond
  cell by an ordinary Transfer; `POST /court/evidence` with a verifying exhibit drives one turn
  moving the whole bond to the fee well or an unspendable sink, "witness-first — the exhibit IS
  the authority, no vote"; lace-detected forks feed the same path [READ
  `equivocation_court_service.rs:11-37`].
- Its own stated residues: the bond cell is a plain operator-owned cell with no program pinning
  "only the slash turn may move this balance"; the court ledger is in memory; the bond registry
  and the consensus membership are two separate admission carriers [`:45-55`]. These turns run on
  the local ledger (section 2). After a restart "the constitution has re-admitted them to
  `participants` and re-raised the threshold" while the lace still excludes the equivocator [READ
  `READING-ACCOUNTABILITY-2026-08-08.md:576-582`].
- What can be prosecuted: "We can prove exactly one accusation: that a named key signed two
  conflicting blocks for one slot. That proof is unconditional, constant-size, self-contained and
  checkable by a third party who holds no lace and trusts no quorum" [READ
  `READING-ACCOUNTABILITY-2026-08-08.md:25-28`].
- Fees: section 2. No validator reward reaches a proposer on the node. Epoch minting
  (`turn/src/economics.rs`, halving schedule to a treasury cell) has no node caller [READ
  `turn/src/economics.rs:1-23`; RAN `rg EpochMinter|maybe_mint`].
- Treasury: the built pieces are off-chain accounting for a Discord bot and a "multichain
  treasury view" that proves holdings on other chains by light client; "Cross-chain value
  MOVEMENT ... nothing exists" [READ `docs/DEVNET-UPGRADE-AND-TREASURY-DIRECTIONS.md:50-69` (the quoted clause is `:67`)].
- Upgrades: "the whole upgrade story is GIT-LOCKSTEP + FAIL-CLOSED ... RE-GENESIS = WIPE+restart
  is the primary mechanism" [READ `docs/DEVNET-UPGRADE-AND-TREASURY-DIRECTIONS.md:11-22`].

---

## 10. What the authors said never to repeat

From `ATLAS.md` section 6 (design laws "each purchased with a documented wound") [READ
`~/dev/minidregg/ATLAS.md:183-245`], the ones that bear on a chain design:
- Law 5, one executable tower: abstract towers that quantify over their own vocabulary are
  proofs no live code runs. (The tier ladder and I-confluence are the example in this lane.)
- Law 6, wire-first: "~38 orphaned built-and-tested capabilities; a fee-DoS because
  `verify_stark()` was never called". Land a capability and its wire in the same commit.
- Law 3, model the deployed field from line one.
- Law 12, bind the policy term, not the decision bit: "Today's circuit proves 'the executor said
  admit,' not 'the policy held'".
- Law 16, one lane can hold it: "~19 concurrent goal lanes sharing one tree" produced committed
  merge conflicts and laundered baselines.
- Law 17, never slower over time: per-operation cost at most O(log n) in history; "Whole-state
  recomputation per turn made a GET cost 1.3 s".
- The central diagnosis: breadstuffs "built and proved every piece of the derivation machine,
  demonstrated each at n=1, and wired almost none of them into the load path" [`:30-33`].

From `CLAUDE.md` [READ `:8-60`]: do not defer a correct fix because it breaks a format; do not
ship a containment below your own bar while naming the real fix as a later phase; do not keep a
no-op for compatibility.

From `docs/reference/RESTART-SEMANTICS.md` (headings only read): a missing guard after restart
must REFUSE, REBUILD, or PROCEED with an argument, never silently allow [READ headings `:30-64`].

From claudesplosion's cross-lane patterns [READ `99-SYNTHESIS.md:805-817`]: "The check exists;
its input is chosen by the party being checked"; "A gate whose failure mode is a pass"; "The
docblock states the fix; the statement does not contain it".

From `HANDOFF-2026-08-11-codex.md:104-150`: read exit codes directly; a stale object file made a
proved theorem read as unverified for a day; one heavy job per machine.

---

## 11. What pqois should reuse, learn, avoid

| item | verdict | why (evidence) |
|---|---|---|
| Admission as a rolled-back staging run sharing one function with finalization (`stage_signed_turn_admission` + `install_pre_execution_state`) | reuse the shape | It exists because "two ingresses became STRICTER than consensus" when the checks were open-coded [`signed_turn_validation.rs:671-677`]. |
| Deterministic rejection record for an ordered but invalid payload | reuse | Ordered-then-invalid must be a consensus fact, with a stable reason code [`blocklace_sync.rs:9404-9420`]. |
| Phase-1 fee and nonce that survive a failed turn | learn | Right for anti-spam, but every caller had to undo it by hand on admission refusal; 12 sites got it wrong [`HORIZONLOG.md:3217-3245`]. Make it one mechanism. |
| Per-agent receipt chain as the replay guard | avoid as the sequencing rule | It forces one in-flight transaction per account and makes admission depend on execution output (section 1). Use a plain per-object version or nonce. |
| Account-cell balances with a global fee well | avoid for the owned path | Payments and fees both write cells the signer does not own (section 4.3). Owned objects need value carried in the object and fees paid from it. |
| Owned-cell fast path (`fast_path.rs`) | learn from the deletion; do not lift | Never certified anything; signing key was public; lock table not shared with consensus [commit `a9f75d8a4`]. |
| I-confluence / tier ladder in Lean | learn | Correct statements, zero runtime. If pqois wants a dial, the classifier must be code the admission path calls. |
| Stingray budgets in `coord` | do not lift | Unwired observation path, debits "charged to nobody", and the proved bound permits spend above balance (section 4.2). Re-derive from the paper. |
| 2PC co-turns | avoid | A second commit path outside the total order; coordinator-only apply (section 2). |
| One turn per block, no transaction dissemination | avoid | Contradicts multi-proposer lanes; a single validator can censor a turn. |
| Identity-set execution cursor | avoid | It "abandons the ORDER AGREEMENT". pqois execution must consume a strictly append-only committed sequence and refuse otherwise. |
| State-root agreement | learn | 27 hours of honest-node divergence. Put the post-execution root where a quorum signs it and where a mismatch is loud, from day one. |
| Lean decider on the hot path | learn | Works only with incremental, hash-map-backed runtime twins, off the async workers (section 2d). |
| Gossip (Plumtree + stem + peer score + stream budgets) | reuse structure, replace crypto | Battle-tested on a small LAN; classical TLS and Ed25519 (section 6). |
| Custody receipt + fraud proof with "adjudicator reads the cell" | reuse the pattern | A working external-judge accountability design with both-polarity teeth (section 7). Signatures need replacing. |
| Equivocation evidence as a constant-size wire value | reuse | The one accusation the system can prove to a third party (section 9). |
| Bond as an ordinary cell, slash as a move | learn | Conservation comes free; but the bond cell needs a program so only the slash can move it, and the registry must be durable. |
| `EncryptedTurn` envelope with signed nonce and fee claims | learn | The claim-check-before-ordering shape is right; content binding and conflict sets were never verified (section 5). |
| Threshold decryption in `federation/threshold_decrypt.rs` | do not lift | Symmetric epoch key handed to submitters. |
| Groth16 wrap for outbound settlement | avoid if post-quantum soundness is a goal | BN254 pairings; single-party key (section 8). |
| Light clients for ETH / Cosmos | reuse as libraries if pqois wants inbound proofs | Reported sound by two audits; composition (trust anchor pinning) is where the holes were. |

---

## 12. Answer to the cold question

"If pqois wants owned objects that need no ordering and shared objects that go through ordered
lanes, with execution after ordering, which parts of breadstuffs' cell/turn/coordination model
and node admission path already implement that split, how tested are they, and what went wrong
with them?"

Nothing in breadstuffs implements the split on a path that ever worked.

- Execution after ordering: implemented and real since 2026-07-21 for the main ingress
  (`/turns/submit` → staging run → one-turn block → serial finality executor →
  `execute_finalized_turn`). It has unit and in-process multi-node tests (for example
  `node/tests/three_node_ordering_rule.rs`, the `finalized_*` tests in `blocklace_sync.rs`) and
  ran on a four-node LAN federation. What went wrong: the finalized order was not append-only
  until 2026-08-08; the cursor turned that into different execution sequences on honest nodes; a
  honest-node state fork lasted 27 hours because no one compared roots; the verified decider was
  O(history) per poll; and several other ingresses (encrypted turns, organ services, 2PC commit,
  until July the Postgres drainer) still wrote state outside the order.
- Owned objects without ordering: one implementation, `turn/src/fast_path.rs`, on live HTTP
  routes from May to September. Tested only by tests that supplied their own keys. It could not
  certify a single turn, would have bypassed ordering with no shared lock if it had, and was
  deleted on 2026-09-30. The account-and-fee-well data model made ordinary payments ineligible
  anyway.
- The classifier that would decide owned versus shared (I-confluence, tiers): Lean statements
  only, plus comments on cell-program constraints and a read-query classifier.
- Bounded-counter budgets and causal chaining: library code with unit tests and Lean
  differentials; the node uses one fee-versus-slice check and nothing else.

What breadstuffs does give pqois is the ordered half's admission and rejection discipline, a
worked accountability pattern (custody receipts), and a precise list of the ways
execute-after-ordering fails when the order is not final and the root is not agreed.

---

## 13. Where this contradicts the pqois sketch

1. "Owned objects need no total order" assumes an object-carried value model. breadstuffs' cells
   are accounts; adopting them would put every payment and every fee on the shared path.
2. "Multiple-concurrent-proposer DAG" assumes transactions reach more than one proposer.
   breadstuffs has one turn per block and no transaction gossip that anyone receives.
3. "Asynchronous execution after ordering" plus "accountability with an external judge": the
   breadstuffs experience is that execution divergence is outside what consensus accountability
   can attribute. The sketch needs an explicit post-execution root agreement step, or the root
   inside block validity, which constrains how asynchronous execution can be.
4. "Ticketed lanes for user-level sealing": admission must be able to price and rate-limit a
   sealed transaction without opening it. breadstuffs' attempt needed signed nonce and fee claims
   in the clear and still left the conflict set unverified. A per-account in-flight limit (the
   receipt-chain rule) is one crude ticket; pqois should choose its ticket deliberately.
5. "Chain-owned threshold keys": breadstuffs keeps keys, bonds, rosters and vote tallies in
   memory or per node in several places, and a restart silently changed membership. Chain-owned
   key state needs the durability rule (`RESTART-SEMANTICS.md`) before it needs the cryptography.
6. A fully hash-based chain cannot use the breadstuffs outbound bridge design without
   reintroducing pairings at the edge.

---

## 14. What I did not read

- `turn/src/executor/{apply,authorize,execute_tree,atomic}.rs` bodies; I relied on
  `docs/reference/turns.md` and claudesplosion lane 11 for the executor's internal checks.
- `cell/src/*` bodies (relied on `docs/reference/cells.md`).
- `token/` and `macaroon/` beyond their size and dates. The brief lists them; they are
  bearer-credential libraries (macaroons, biscuits) and I found nothing that bears on ordering.
- `intent/` beyond `lib.rs` and the `trustless.rs` header.
- `captp/` beyond `custody.rs`, `fraud_proof.rs` headers and the reference document.
- `bridge/src/*` bodies; `chain/contracts/*`; `chain/gnark/*`; `lightclient/` beyond the header;
  `poa-solana-gate/`, `portal/`, `dregg-interchain-gov/`. Bridge trust statements are from two
  audits (07-25 and 09-29) and `chain/DEPLOYMENTS.md`, not from my own reading of contracts.
- `metatheory/Dregg2/Exec/` (122 files, 60,624 lines) beyond four theorem statements;
  `Substrate/`; `Hyperedge.lean` beyond its header and declaration list; `JointTurn.lean`;
  `Coordination.lean`; `Coord/TwoPhaseCommit.lean`, `Coord/CausalOrder.lean`.
- `CORE-AUDIT.md`: it audits starbridge-v2 and deos-view (the desktop layer), not this lane's
  subsystems; I read only its first 2 KB.
- `HORIZONLOG.md`: grepped only (tier, fast path, submit-encrypted, fork).
- `docs/reference/DISCLAIMER-LEDGER-2026-08-09.md` and `PREALPHA-FINAL-CUT-2026-08-07.md`: headings
  only; both are about the game product surface.
- `docs/reference/FEDERATION-DESIGN-GAPS-2026-08-08.md`: headings only (membership; the consensus
  lane's).
- `audits/*.md` (May 2026): headers and the coord and turn-executor audits in part. They predate
  most of the code.
- `GOAL-MULTICHAIN-SETTLEMENT.md` after line 170.
- I ran no tests and built nothing, so every statement about behaviour is from text.
- I stopped reading the admission path once the order of operations and the five off-order
  ingresses were established; I did not enumerate every route in `api.rs` (16,510 lines).

## 15. Files added to paperbin / WANTED

None added. Nothing appended to WANTED.md.

Local paper resource the L23 lane may not know: `~/dev/breadstuffs/pdfs/` holds 42
consensus papers with a `MANIFEST.json`, including `sui-lutris-broadcast-and-consensus-2310.18042.pdf`,
`mysticeti-uncertified-dags-2310.14821.pdf`, `grassroots-flash-lewispye-naor-shapiro-2309.13191.pdf`,
`accountability-bft-2105.04909.pdf`, `bft-protocol-forensics-2010.06785.pdf`,
`polygraph-accountable-byzantine-agreement-disc2020.pdf`,
`zot-cryptoconcurrency-almost-consensusless-asset-transfer-with-share.pdf`,
`zot-permissionless-and-asynchronous-asset-transfer.pdf`. The four I checked by arXiv id are not
in `~/paperbin` [RAN `ls ~/paperbin | grep -c <id>` → 0 for 2310.18042,
2310.14821, 2309.13191, 2105.04909]. Stingray (arXiv 2501.06531), which `coord/` cites, is in
neither place.

Other documents worth the L23 lane's time, in breadstuffs' own words about itself:
`docs/reference/READING-ACCOUNTABILITY-2026-08-08.md` (accountability against the literature),
`docs/reference/CONSENSUS-FROM-SOURCE-2026-08-08.md` (Cordial Miners conformance),
`docs/reference/FEDERATION-DESIGN-GAPS-2026-08-08.md` (reconfiguration),
`docs/reference/DYNAMIC-COMMITTEE-LITERATURE-2026-08-08.md` (not opened),
`~/dev/claudesplosion/99-SYNTHESIS.md`.

Evidence excerpts saved beside these notes (all produced by `git show`, nothing edited), in
`<scratch>`:
`fast-path-deletion-commit-a9f75d8a4.txt`, `fast_path.rs.header-before-deletion.txt`,
`execution_path.rs.before-deletion.txt`, `coord-shared-budget-unwired-commit-81658dd50.txt`.
