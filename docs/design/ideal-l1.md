# What a general proving machine wants underneath it

The SemVM, pqois, and what is left of an "L1" when any ledger rule is a book with a theorem.

2026-12-22, second version. Analysis lane. Nothing in this file is built or proved by this lane, and no program was run. The first version of this file asked what one demonstration ledger (SolanaSquared, a ledger of Solana accounts settled in a vault on Solana) needs from the chain under it. ember's answer to that version:

> "your questions about pqois/SolanaSquared seemed confused. also we're not necessarily *keeping* SolanaSquared the way it is, lmao, it's just a solana-specific demo to keep solana people engaged in the workstream. the SemVM itself, seems way fully general? :)"

So this version starts from the general object. Section 1 says what the SemVM is, from its code and its Lean. Section 2 derives what such a machine leaves for a layer beneath it to do. Section 3 compares that remainder with pqois as its own files describe it. Section 4 places our release, clearing, shuffle and atomic-commit work. Section 8 says what changed from the first version and why.

**Tags.** `[READ x]`: I read it there in this lane. `[READ via X]`: a file I read says so and I did not open the source. `[MEASURED via X]`: a measurement that X reports; I did not repeat it. `[INFERRED]`: my reasoning, checked by nobody.

**Names.** *The workshop* is the repository `dregg-winter-workshop`; `ws:` prefixes a path in it, and every workshop file quoted here was last changed between 2026-12-17 and 2026-12-22 (the date is given where it matters, because that tree moves daily). `pqtr:` prefixes a path in the pqtr repository. Unprefixed paths are in this repository. PT is `participant-trust.md`, core is `core-v3.md`, v2 is `architecture-v2.md`, AC is `atomic-commit.md`, ER is `../../papers/atomic-commit/ERASURE.md`, H3a and H3b are `pqtr: docs/horizon/03-pqois-consensus.md` and `03-pqois-layer.md`, WL is `ws: panzk/docs/WORKLOADS.md`, DL is `ws: panzk/docs/DRIFT_LEDGER.md` (both 2026-12-22), HYP is `ws: docs/notes/hyperparameters.md` (2026-12-21).

---

## 0. Answers in brief

**The answer.** A proof from the SemVM is an existence statement: there is a run of this book, from the state this root commits, to the state that root commits. It can be about any rule that can be written as a book, including a foreign program lifted out of its bytecode and a foreign chain read through its own finality rule, and the Lean says exactly what an accepted proof means. What no proof can say is a negative about the world (there is no *other* run that somebody else was shown; the data is not being withheld; nothing arrived before the deadline) and what no proof can do is keep a secret from its own prover. Those are the whole job of a layer beneath a general proving machine, and none of them needs the layer to execute anything, to have a virtual machine, to check a user's signature, to understand the rule it is sealing, or to belong to an ecosystem. Subtract what is proved from what a chain does and the remainder is: admit one digest per tag, keep the bytes it names, admit failure at a deadline, release a key on your own admission. That is, almost word for word, the *authority* of pqois's participant-trust design, which was derived from the other side (what must parties who chose different trust have in common?) and which left exactly one row open: validity, as "the receiver's choice among re-execution, witnesses, watchers, bisection and a recursive proof". The SemVM fills that row and pqois supplies the rest. They are one design seen from two sides, and the design is not a chain. The ideal "L1" under the SemVM is a seal, and there are as many of them as participants care to name.

**The design in ten lines.**

1. The unit is a *cell*: a book (regions emitted from Lean, with a theorem that says what an accepted run means), a committed state, and a policy that names who seals it, who keeps its data, whose clock it runs on, and who may open what is sealed to it. A wallet, a venue, an instance of the demonstration ledger, a lifted foreign program and a whole foreign chain read through its own finality rule are all cells.
2. A cell's *head* is a root, one proof that the root is the fold of the book's total step over the sealed inputs since a root the reader already holds, and a receipt: one-time signatures of the cell's witnesses on (cell, sequence, digest). The proof says what the history did. The receipt says there is no other history.
3. Witnesses do four things: admit one digest per tag; keep the bytes the digest names, where the policy asks them to; admit failure at a deadline; release a key on their own admission. They run no program and check no user signature, and the safety of a reader does not depend on their checking a proof.
4. For those four jobs every member is counted: n ≥ 3f + 2c + 1 inside one set, or a formula over sets that the participant wrote. Nothing that somebody else sampled seals, times, hands over or keeps data.
5. Inside a cell, proposing, ordering, proving and promising can be one seat, because a failure there costs liveness, order or the secrecy of one batch; a request sealed at the witnesses directly must be consumed by a later turn, or that turn has no proof.
6. Cells nest. A child is an account of its parent's book under a key that names the child's configuration, with a port; conservation at every depth is a theorem; a step across two children of one parent is one balanced action. A cell with no parent is a root, and there are as many roots as assets have homes.
7. Roots that share no ancestor meet in an atomic commit through arbiters both accept. Receipts carry proofs, so an arbiter sees digests and a participant knows what a locked object is worth.
8. Rules change by proof: an account's key is replaced only on a kernel-checked certificate that the new circuit stays within the floor the account was made with. A floor on each port bounds what a broken proof system can take per interval.
9. Sealed inputs open on the seal that orders them, by keys that exist for one ticket, under a formula the sender wrote. Secrets that outlive a batch (a dark book, a permutation, a custody key) are held only by holders somebody chose; a proof can show that each holder's step was correct and never that nobody looked.
10. A validator signs one message per height with a one-time hash key at a position of a committed tree, erased before the signature leaves, and erases an epoch before its hand-off. When everything above a cell is gone its holder still has the root, the proof and the data, and carries them to whichever authority it names next.

**What is ember's to decide, and why it cannot be derived** (section 5): which analysis of the proof system the whole structure may rest on; whether "an honest machine erased its key" is an acceptable hypothesis; and whether we ourselves found a wide authority or only publish the formats. Each is a judgement about adversaries or about what ember wants to operate, and no argument from the object settles it.

---

## 1. The object

### 1.1 A book is a set of regions, and a proof is about their lanes and the links between them

The SemVM (`ws: panzk/crates/panzk-zkvm/src/sem_vm.rs`, 10,443 lines, changed 2026-12-22; I read its module documentation and the definitions of its public types, about 900 lines) describes itself as "dynamic multi-region 64-bit word execution ... with zero CPU fetch/decode/register Twist tax". The sentence that matters is in its first paragraph: "Rust holds no copy of the compiler: the circuit is the program."

A **book** is a static list of **regions**. A region is a straight-line circuit over 64-bit words, compiled in Lean from a source program, with a fixed record of eight words (enabled, region, two arguments, fuel in, return word, fuel out, status) and any number of *carried* words beside it. Between the stages of solving its rows a region performs **effects**, each through a port [READ `SemEffect`]: a call to another region, which reads the callee's whole record; a read or an allocation in an immutable arena of pair cells; a one-block hash; a 64 by 64 multiplication; a row of arithmetic in GF(2^320) (a *hosted field block*); a static read of another lane by position or by key; a read of a public table; a read and a write of a mutable memory (a Twist port). A **lane** is one activation of a region. A run of the book is a set of lanes, and what the prover commits is one table holding all of them.

The proof then shows two kinds of thing. Every lane satisfies its region's circuit; all lanes of one region are proved together, and a region that did not run costs nothing. And every port is answered by what it names: a call port's words are some lane's record (a lookup through a committed one-hot pointer, or the next lane for an adjacent call), an arena port reads one heap, a hash port is an instance of the sponge. Fuel goes strictly down across every call, which is what makes the calls a well-founded derivation and not a circle [READ module doc; Lean `SemVmFuelDescent`, by name].

This is why ember's note says the SemVM "was used as a CPU; it is a linker" [READ the note in full, 2026-12-21]. An interpreter in a circuit evaluates every alternative an instruction could be and selects one, on every row: 788 committed words an instruction in the sBPF interpreter book, of which under 5% is arithmetic. A region is the opposite: it is one specific piece of straight-line work, whose decode has disappeared at compile time, and the machine's own contribution is to check that pieces hand off to each other correctly. The interpreter book is, in that note's words, the "cold tier, for the half percent that does not lift".

### 1.2 What a proof states

The public statement [READ `SemVmStatement`] names an entry region, two argument words, a fuel limit, a pre-state root, the return word, the fuel left, an outcome (`Ok`, `OutOfFuel`, `Trap`), a settled root, and under a *state entry* a list of public arguments and outputs. The settled root is the post-state root on `Ok` and the pre-state root otherwise, so a failed run is an atomic revert by construction. The statement is bound to the digest of the book's Lean-emitted bytes.

The code's own comment on that struct begins "`∃ immutable_heap, BookSem ...`", and it is worth taking literally, because the rest of this note hangs on it. A proof says that *there exists* a heap consistent with every read, and a run of the book over it, with this public record. What the existence is *of* depends on the entry [READ `StateRootMode`; DL, V2-8]:

- Under the plain entries the book never sees the pre-state root. A proof is about a computation on advice and says nothing of any prior state. This is right for a verifier book or a book that computes a root from its inputs.
- Under a **state entry** the root region is handed the pre-state root and must open it. Lean `SemVmState` (2026-12-17; I read the header and section 2 in full) then gives the notion every ledger needs. A `TurnSys` is a state type with a commitment relation and a *total* step ("a refused request is a step that leaves the state and says why in its output"). An accepted `Turn` from `pre` to `post` says: some state opens `pre`, and from *every* state that opens `pre` the step's successor opens `post` with exactly the public output, unless two different states open one root. `turns_sound`: a chain of turns whose roots meet is the fold of the step over the requests, from any state that opens the first root.
- Under a **root-bound entry** the pre-state root is a hash record in the arena and a book that rehashes what it reads is that book's function of the hash DAG under the root, or the trace contains a named collision (`root_bound_trace_sound`).

So a "ledger" in the general sense is a `TurnSys`, a book whose root region meets the turn contract, and a root. Nothing in that definition mentions accounts, Solana, fees or a committee.

### 1.3 What the Lean makes true of an accepted proof

`ws: panzk/lean/PanZk/Zkvm/SemVmRefine.lean` (3,139 lines, 2026-12-22; I read the header, the evaluator's types and the statements of `book_sound` and `book_sound_ports`, not the proofs) gives a source program a meaning (`evalSrc`: a pure function of a lane's inputs and of the replies to the queries it makes) and proves that the compiled circuit has no other (`compile_refines`). `book_sound` then says: if every lane satisfies its region's circuit and field system, every enabled call port's words are some lane's record, every enabled arena port reads the heap and every enabled hash port is a sponge instance, then every enabled lane's record is in the big-step semantics `BookSem` of the book's source programs. "Those three are the only hypotheses", and each is what one of the proof's coprocessors establishes. The file is also explicit about teeth: for each hypothesis there is a concrete trace that satisfies the others and lies outside the semantics.

Above this sits a weakest-precondition layer (`SemBookWP`) in which a book's regions get contracts, and `state_entry_contract` joins a book's contract to the entry. Below it sit the proof system's own Lean (the binary-field opening, the links, the sponge), with the gaps listed in 1.8.

### 1.4 Keys that carry theorems

This is the part of the workshop that I think changes the question most, and the first version of this note did not see it.

A circuit's verifier key says *which* circuit. It does not say what the circuit is for. `ws: panzk/lean/PanZk/ZkLean/VkRefinement.lean` (2026-12-21) closes that gap for a small language: `VkAdmits (Claim.mk prog vk)` is the statement that the circuit `vk` is *sound and complete* for the program `prog` (soundness alone admits a circuit nobody can satisfy; completeness alone admits one that accepts wrong outputs; the file exhibits both). `VaultFloor.lean` (2026-12-22) does the same for a relation instead of a function: a *floor* is a relation on public values, and `VaultAdmits` says every update the circuit accepts is within the floor (`VaultSafe`) and from every state some accepted update makes progress (`VaultLive`).

These statements are ordinary Lean theorems. What makes them part of the machine is that **Lean's kernel is itself a book** [READ headers of `ZkLean/SemVmBook.lean`, `ZkLeanWholeBook.lean`, `ZkLeanKernelRefine.lean`, all 2026-12-22]. `zkLeanSemBook` is a 24-region book whose rule regions are proved to be rules of the typing judgment; `zkLeanSemBook_regions_sound` says an accepting run on a certificate gives a closed term of the goal over the committed environment, or exhibits one of three named hash events. A `.zolean` certificate is such a proof: the receiver holds an environment root and builds the goal's hash from the statement itself, and the derivation stays private. WL reports a kernel proof term of 25,085 facts checked this way in a 1.06 MB proof that verifies in 29 ms [MEASURED via WL, 2026-12-17].

Put together: an account can be *under a verifier key*, and the key can be *replaced by a proof about the new circuit*. `NextSizeUpgrade.lean` (2026-12-22) states it without any reference to a particular ledger: "whatever keys a run goes through, of whatever sizes, every batch it settles is within the floor and so is the key it ends with. The old key proves nothing about the new circuit. The kernel statement does." (`next_size_upgrade_sound`). The receiver "trusts one fixed kernel for good, by an argument outside it" (the set model of `KernelSound` and `KernelConsistency`, which proves, for a fixed small environment and with no hypothesis, that no derivation typing only sorts below three concludes `False`).

In the vocabulary of pqois: an issuer's *rule policy* can be a floor, and a change of rules needs no trust in the issuer, the holder or any committee. It needs a certificate.

### 1.5 Foreign programs, and foreign ledgers

`ws: solana-lift` (changed 2026-12-22) is the compiler ember's note refers to. It cuts a recorded run of an sBPF program at syscalls and loop heads into straight-line *segment instances*, lowers each to a word circuit, and proves that a chain of instances whose hand-offs are linked is the runtime's own execution: `bpfExecute_of_liftPlan` in `Path/Plan.lean` [READ header], on top of `Refine.lean` (2026-12-17), which relates the lifter's machine to `Svm`, "the executable specification of the whole Solana runtime, conformance-tested against Firedancer's vectors". The measurements are the note's and its lane report's, dated 2026-12-17 to 12-21 [MEASURED via the note]: on one mainnet slot 99.49% of 7.2 million instructions lift, a real 508-instruction run is 172 committed words (a third of a word an instruction, against 788), and lanes of lifted paths take 0.19 to 0.40 microseconds an instruction on one core. A segment template is a region, an activation is a lane, a hand-off is a call with the link words carried. `ws: rvlift` does the same for RISC-V. I found no lifter of EVM bytecode in the workshop (section 7).

The same directory goes one level up, and this is what makes "ecosystem" stop being a property of a base layer. `Consensus/Finality.lean` (2026-12-21) and `Consensus/ChainReceipt.lean` (2026-12-18) [READ headers] state that a folded chain of Solana slots with *one* finality certificate at its tip removes and adds, at every bank, exactly the account images the runtime's execution changed, unless a named collision is exhibited, under that chain's own safety premise (Tower's or Alpenglow's fault bound, taken as a hypothesis and named as one). So a foreign chain is not something a base layer has to be built on or bridged to. It is a book: its programs are lifted, its state transition is a statement, and its consensus enters as one checked certificate and one stated assumption that the reader either accepts or does not.

**Correction, 2026-12-23: the Ethereum side exists too, and is larger.** The first version of this section said no lifter of EVM bytecode was found in the workshop. That was a failure of the search (it was made for the machine's name, and the lifter lives in another crate). `ws: dreggference/lean/Dreggference/Evm/` is 542 Lean files, about 189,000 lines [COUNTED 2026-12-23; headers read, no proofs]: a symbolic lifter from deployed bytecode (`Sym*`; `SymSound.lift_cont`: for every call context whose code is those bytes, `Jaune.Frame.run` from the lifted program counter has the outcome of the lifted tree); segment templates, one per basic block, lifted once from a symbolic entry with no execution and proved to agree with the frame's run singly and chained (`SegLift`, `SegSound`: the same segment-and-hand-off shape as `solana-lift`); the deployed WETH9 and the vault lifted from their bytes with nothing written by hand (`Weth9Lift`, `VaultLift`); transactions, blocks and the state trie (`Tx*`, `Block*`, `Trie*`), including a recorded mainnet block re-executed by Jaune (`BlockReplay`); a compiler proved against Jaune's semantics with exact settled-result equality (`CompileSound`); and one cross-ecosystem statement, `Weth9Solana`: WETH9's transfer on Solana refines its transfer on Ethereum. In Aurora (`/dwwn`), `Aurora/Mounts/JauneEvmMount` is the Cancun machine as a mount with its refinement proofs (about 5,600 lines), and `Aurora/Target/Evm*` schedules and replays code on it. So the claim of this section holds for Ethereum on the same evidence as for Solana, and with a refinement between the two already stated: a foreign chain's programs are lifted, and "ecosystem" is not a property of the layer beneath.

### 1.6 Recursion

A book can verify a SemVM proof. `ws: .../fixed_point_recursion.rs` (2026-12-21) and Lean `FixedPointSemVmVerifier` move the verifier's transcript, plan validation and statement reconstruction into a book, "producing one hiding proof whose public statement has constant fixed arity independent of recursion depth". The demonstration ledger uses it in two ways that are both general [READ `ws: .../FractalSolanaSquared.lean` header]: a chain of batches folds into one proof (`fractal_settlement_sound`: the root keeps its 15-word arity at every depth and the leaf transitions compose), and a ledger can be an *account of another ledger*, whose parent checks the child's proof "not by running the child's" programs.

What recursion gives, stated for the general object: a head of constant size for a history of any length; nesting without re-execution; and one more thing, which matters in section 2. A check that somebody would otherwise have to perform natively (of a signature, a certificate, a child's proof, a `.zolean` certificate) can be moved *inside* a proof, so that whoever holds the outer proof need not be able to perform it.

### 1.7 Sizes and times

All [MEASURED via WL] unless marked; one machine, dates as given there.

| What | Proof | Prove | Verify |
|---|---:|---:|---:|
| A small state turn (escrow settle), hiding, 2026-12-17 | 101 to 105 kB | 32 ms | about 7 ms |
| 720 such calls in one proof | 248 kB (344 B a call) | 2.2 s | |
| A 20-level Merkle append | 129 to 134 kB | 46 ms | about 8 ms |
| A batch of the demonstration ledger [MEASURED via the first version, from `ws: .../SOLANA_SQUARED_QUALIFICATION.md`] | 274 to 380 kB | 12 to 24 s on one core for 21 to 100 actions; 0.6 to 1.3 s with a graphics card | 7 to 12 ms |
| A Lean kernel proof term, 715 and 25,085 facts | 764 kB, 1.06 MB | 3.1 s, 46 s | 46 ms, 29 ms |

Three facts in WL shape everything after. A small hiding proof has a floor of about 67 to 75 kB whatever it computes ("A proof's size class is set by its mask slots, not by what it computes"). Within a size class a further step is nearly free in bytes, "so many small turns proved together cost one opening". And verification is milliseconds on one core. The scarce thing is therefore bytes per *proof*, not computation per *action*, and the cheap direction is always to put more under one proof.

### 1.8 What it does not bind, or does not yet prove

Each of these is the workshop's own statement, not my finding.

- **The heap is existential.** "The circuit does not make allocation fresh ... a statement is about *some* heap consistent with every read." Under the plain entries a proof says nothing about the pre-state root; a book that reads state must run under a state or root-bound entry and authenticate what it reads. As of 2026-12-22 one book is root-bound, and the hiding receiver's theorems are not yet stated for that entry [READ DL, V2-8].
- **The proximity hypothesis of the opening** is not proved for the query phase that runs (DL, P-1), and the Lean model of the opening agrees with the Rust on generated cases, not by proof (P-2).
- **Zero knowledge** is modelled for an older design; what ships has no simulator in Lean (DL, Z-1, Z-2). An ordinary hiding proof also "reveals which regions ran and size classes of activations, arena, hashes and multiplications" unless the oblivious envelope is used (WL).
- **The recursive verifier book**: "an accepting run means `verify` accepts" is "not a theorem"; several of its regions are tested against the model, not proved (DL, R-1).
- **The security targets** are classical and quantum random-oracle statements; the classical conversion is a conditional theorem and the quantum one "a cited formula only" (HYP §7).
- **The kernel's consistency** is proved below three universes, and the file says what it does not cover: "other inductive types, in particular those of `VkRefinement` and `VaultFloor`".
- **The interpreter book** has no theorem that its step region is the instruction semantics, and the prover for a *plan* of lifted segments linked inside one proof was, on 2026-12-21, "never built" (ember's note); lanes were working on it on 12-22 and I did not establish where it stands.
- **Compiled Rust.** The theorems are about Lean objects; the receivers are compiled Rust held to them by emitted artifacts, shared constants and tests.

And three things it cannot do in principle, which section 2 is built on. It cannot say that a proof is the only one anybody was shown. It cannot make data it commits to obtainable. And whoever proves knows the witness.

### 1.9 What is general and what is the demonstration

General: books, regions, lanes, links; the statement and its entries; turns; `book_sound`; verifier-key accounts, floors, kernel certificates and upgrades by proof; lifting with its refinement theorems; recursion and nesting. The ledger kernel that `ws: .../solana_squared.rs` implements is also general under its name: accounts under keys, an action as a set of legs that balance in every asset, a child as an account with a port, and `fractal_conservation_all_depths` ("a child that halts or claims anything over any number of steps never releases more than was escrowed for it"). A Solana address is one kind of key in it.

Specific to the demonstration: the vault program on Solana and everything about its cost in compute units and transactions; certificates in Ed25519 because that is what Solana reads; the particular committee code, its sizes and its bond; the 64-member word, the 256 exits, the unary numerals. The first version of this note treated those as constraints. They are properties of one host.

---

## 2. What is left for a layer beneath it

### 2.1 Three kinds of statement

Take the object at its word. An accepted proof establishes a **positive**: there exists a run. Everything a ledger's users need falls into one of three kinds, and only the first is of that form. [INFERRED throughout this section; the pieces are in PT §2 and `limits.md`, which reach the same rows without a proof system in hand.]

*Positives.* This transition is valid. These signatures exist and verify. This certificate has a quorum of this roster. This child's proof was checked. This certificate shows the new circuit is within the floor. This list of committed requests was all consumed. At least this much sequential work was done after that value was known. Each is "there exists a witness such that", and each can be a claim in a proof. Nobody's word is needed, and no set of validators adds anything.

*Negatives.* There is no other successor of this state that somebody else was shown. Nothing was admitted for this tag before the deadline. This roster signed nothing else after it handed over. No proof can state these, because they quantify over what the rest of the world did. They can only be attested by the parties who *would have had to take part* in the positive they deny, and the attestation is sound exactly when any two sets that could attest conflicting things share a member who will not. That is quorum intersection, and it is why these jobs need every member counted: the argument is a count. `committees.md` §2.5 has the sharpest form of it: a sampled body "attests presences and cannot certify an absence".

*Promises and secrets.* I will give these bytes to whoever asks. I will release this key when I see that decision and not before. I have destroyed the key I signed with. I have not read what was sealed to me. These are not facts at all when they are made. A proof cannot help with the first three beyond making a broken promise leave evidence, and it cannot help with the last even that far: a proof's prover holds its witness, so a secret that no single party may know has to be split among several, and "nobody looked" leaves no trace when it is false.

The division of labour follows. A proof system takes the positives, all of them. A base layer is whatever attests negatives, keeps promises and holds secrets. It has no other work.

### 2.2 A proved ledger is a single-writer object to whatever is beneath it

This is the consequence I had not seen put this way, and it decides how light the base can be.

Without proofs, a ledger with many users is a many-writer object: every user's request changes shared state, so somebody must order all of them and everybody who relies on the state must believe the ordering *and* the execution. With proofs, look at the ledger from below. The step is total (1.2). So the state is a function of the sequence of inputs, and for each sequence number the only question that is not a positive is: *which* input batch (or which resulting root) is number k? That is one value per (ledger, k). Whoever produces it is, from below, one writer.

Uniqueness of one value per tag from one designated writer is consistent broadcast, which is strictly less than consensus. It needs no leader election, no view change and no agreement among the witnesses about anything but "I admit this digest for this tag and no other". If the writer shows different digests to different witnesses, neither gets a quorum and the tag is stuck: a loss of liveness, with no conflicting state ever certified. PT §4.3 says the same of a cell ("One successor per (object, sequence) is consistent broadcast") and names the price ("wedging"). `thresholds-and-overlap.md` §0 item 8 has the cost: "attesting that a digest is the unique one for its tag costs 32 bytes to share; checking the digest's content does not share", and "a folded vote attests uniqueness and nothing about validity". With validity proved that last clause stops being a danger and becomes the design: one body of witnesses can seal every ledger that names it, with one signature a height over a root of (tag, digest) pairs, and its cost per ledger is tens of bytes plus whatever data it agreed to keep.

Consensus proper, with proposals and views, is then needed in three places only:

1. to replace a writer that is stuck or silent (an absence: "nothing was sealed for k by the deadline");
2. to decide any other deadline (a lease lapsed, an exit window passed, a lane failed);
3. to make a joint decision across ledgers that share no parent (2.3, last row).

core already has this split without saying why it is the right one. Its agreement protocol is internal and unsigned; its one signed message, RATIFY, is "the finality receipt, the accountability evidence, the carrier of the validator's release share", and its release-safety statement is about RATIFY alone: "At most one chain can ever open while b ≤ 2k − n − 1, whatever the agreement protocol did" (core §0 items 3 and 8). Read from the SemVM's side, RATIFY *is* the base layer, and the agreement protocol behind it is the exception path.

Two forms of the seal, by what the cell wants hidden:

- *A shared cell seals inputs.* Its witnesses admit the digest of the input batch and keep the bytes. The state follows by the total step, anyone holding the bytes can prove it, and the proof can arrive after the seal. An input that is garbage is a step that changes nothing. This is the form sealed orders need, since the batch must be fixed before anyone can know what is in it.
- *A private cell seals turns.* Its holder proves its own turn and the witnesses admit a digest of the step record; they "keep 72–96 bytes per step and never see state" (PT §0 item 4). A holder who seals a digest with no proof behind it has bricked its own cell and nobody else's.

In neither form does a reader's safety depend on the witnesses having checked a proof. A witness that checks one before it seals (milliseconds) is protecting the cell's liveness against a writer who would burn sequence numbers, which is worth doing and is a different thing.

### 2.3 The jobs, one at a time

| Job | Kind | What a failed holder of it can do | Needs a set of validators? | Every member counted? | One seat or a sample? | What a proof takes over |
|---|---|---|---|---|---|---|
| **Validity** of a step, of a lifted program's run, of nesting, of an upgrade | positive | nothing, if readers check proofs | no | | | all of it |
| **Users' signatures**, in any scheme | positive | nothing | no | | | all of it; they never reach the base |
| **Which of several valid histories is the one** (the seal) | negative | show two readers two histories; pay twice at a port | yes: the cell's witnesses | yes. t of m survives 2t − m − 1 double-sealers; a set somebody else sampled is that somebody's trust, not the reader's | no | checking the receipt can be a claim in a proof, so an outsider or a foreign program verifies one proof and no list. The signing itself cannot |
| **Ordering inside a batch; proposing; proving** | none of the three: it is work | stop, censor, order in its own favour | no | | yes. One seat is enough | that a sealed *cut* of forced requests was consumed in full (a positive); the seat is then bounded by the witnesses' latency |
| **Keeping data** | promise | freeze every account under the root | yes: custodians the cell names, or the holder alone for a private cell | yes for a small set's word that it holds the bytes | a sample *of the data* by a reader against a commitment is a check and not a delegation | that the commitment is well formed and is the same object the proof opens (`zoda_header_is_da_and_pcs`). Never that a holder will answer |
| **Time, lower bound** ("at least this long since x") | positive | | no | | | a chain of sequential hashes (the workshop's `clock` module); unfair across hardware by 2 to 18 times (`timed-release.md` §0), so a supplement and not a default |
| **Time, upper bound; absence; deadlines** | negative | slash or expire something honest; refuse to expire something dead | yes: a *standing* authority | yes | no: "a later sample cannot establish that an earlier one decided nothing" (PT §1.2) | nothing |
| **Hand-off of a roster** | negative about the past, promise about the future | everything its seals guard, for ever | the roster itself | yes, with the retired keys erased (ER §2) | no | folding the chain of hand-offs for a late reader |
| **Release of sealed inputs** | secret, promise | read a batch early, leaving no evidence; refuse to open | holders the *sender* names | yes for the threshold. A subset is acceptable only for a secret that ends with the batch, and only knowingly | see left | that a released share is the right one for the sealed decision; that the batch executed exactly the opened inputs; that an envelope is well formed |
| **Secrets that outlive a batch** (a dark book, a permutation, a custody key) | secret | take the money; read what was never to be opened | holders somebody chose | yes | no | each holder's step, by that holder. Not the secrecy |
| **A step across ledgers under one parent** | positive | | no | | | one balanced action of the parent's book with two legs, each a child's proof |
| **A step across roots that share no parent** | a joint negative ("the other outcome was not decided anywhere") | block; with a corrupt arbiter and a corrupt participant, disagree | yes: one arbiter, or a chain, that every party accepts | yes | no | what each locked object is worth, and every certificate check |
| **Reading a foreign chain** | positive, under that chain's own assumption | | only the foreign chain's own | theirs | | all of it (1.5): no bridge committee exists in this row |

Some remarks on the rows.

*Censorship is bounded by turning an absence into a positive.* "My request was left out" is a negative and cannot be proved. "Here is the cut the witnesses signed at height h, and this turn consumed every request in it" is a positive. So forced inclusion is: a request may be sealed at the witnesses directly; the book takes a cut as a public input and its turn contract requires the whole cut to be consumed (or refused, which is a step); a turn that skips one has no proof. The single seat is then a convenience that batches and proves, and its power to exclude ends at the next cut. The witnesses are still trusted for the cut being complete, which is the trust they already carry.

*The sealed-order row repeats ember's observation exactly.* "A bad subsample can at worst impact liveness/fairness/censorship" is true of proposing, ordering, proving and promising, with no condition. It is true of holding the keys of a batch with one condition worth saying aloud: early reading leaves no evidence, so a bad subset is not caught and replaced, it reads every batch of its tenure. That cannot be priced or slashed. The repair that does not make the role heavy is the sender's own: construction A lets a sender add holders of its choosing to the formula.

*What a participant still trusts when validity is proved* is short enough to list: its cell's witnesses for the seal, and through them for deadlines; whoever holds its data; whoever holds anything sealed; the foreign chain's own validators, for assets whose home is there; and under all of it one proof system, one hash, one kernel and the compiled code that checks them. Nobody for what any history did.

### 2.4 What a base no longer does

- **Execute.** No transaction of any ledger is run by a witness. A base that executes application logic is a base that "can see and compute on content, and every later scoping step has to take that away" (`architectures.md` §5, which left this "a variable"; the SemVM settles it).
- **Have a virtual machine.** The machine is the book format, and it lives with provers and readers. The base is not told which proof system a cell uses; a cell's key names it.
- **Belong to an ecosystem.** A lifted Solana program, a lifted RISC-V guest and a book written in the Lean DSL are sealed by the same four operations.
- **Check or even carry users' signatures.** `variables.md` X8d calls signature bytes the dominant cost of a post-quantum chain. Here they are a prover's cost.
- **Run a global fee auction.** `limits.md` §6 calls allocation of a place in one global order "a rent on a bottleneck". There is no global order. A witness charges for what it does: a seal, bytes kept for a time, a lane, a release.
- **Hold a challenge window, watchers or a fraud-proof game.** PT §4.4's rows V2 to V4 exist because validity was somebody's word. They remain available as extra clauses of an acceptance policy and are no longer what safety rests on.
- **Bridge.** Reading is a proof (1.5). Moving value is a port at the asset's home (3.4) or an atomic commit.

### 2.5 The trust that is left in the proof layer, and the one defence that does not depend on it

When safety rests on a proof system the residual risk is concentrated: a soundness error in the system, in a verifier, in the unproved step from a description to a circuit, or in a kernel rule. `aggregation.md` §8.2 says of such a break that it is "silent and total for every consumer at once", and 1.8 lists the places where today's assurance is a test or a cited formula. Three defences, in decreasing independence from the thing that failed [INFERRED; the first survives from the first version of this note]:

1. **A floor on every port.** A port lets out at most so much per interval of its payer's clock, raised only with a delay. This is enforced by the parent's book and the parent's witnesses' clock, with nothing from the child. `integration.md` §5.4 has the bound (loss at most the standing allowance plus rate times time to notice), and `VaultFloor` is the mechanism, including the half people forget: `VaultLive`, that an honest child is never stuck behind its floor.
2. **More than one proof system in a key.** A key that requires two systems' proofs fails only when both do. The workshop already has a second family in use for payments (HYP §5), and the Aurora repository is a separate stack with a kernel of its own; ember's note compares the two and takes from Aurora a proved planner and a vocabulary of link rules. The base is indifferent, since it is never told the system.
3. **The old ladder as an extra clause.** A reader who holds the data can re-execute; a cell can name watchers. These cost what they always did and now buy defence in depth only.

---

## 3. pqois

### 3.1 What pqois is, by its own files

The README still says "A post-quantum L1: consensus, votes that carry release shares, an encrypted mempool, and the rest." The design files left that sentence behind on 2026-12-21. PT §0, which I take as the statement of the premise:

> "What is shared is a set of formats. No set of parties is shared. Every guarantee is a statement by some *authority*, and an authority is whatever keeps one rule: for each tag it admits at most one outcome, once, signs that with a one-time key, and (if asked) releases a key on it."

An authority makes three kinds of statement (an attestation, a release, a cut), and offers two interfaces: a *seal* that admits one digest per tag, which any authority can offer, and a *lane* that also admits failure at a deadline, which only a standing one can. Three parties hold three choices about any object: the issuer its rules, the holder its witnesses, each receiver what it accepts. "Three things are deliberately absent: a validator set, a token, and a global clock or height" (PT §2). v2 and core add what an authority looks like inside when it is a group (a roster with every member counted, RATIFY, hand-offs), AC adds the joint decision between authorities, and `timed-release.md` concludes that the only time-release that is post-quantum and fair to ordinary hardware is "release by chosen authorities on a clock".

Compare that with the remainder of section 2. The four operations of line 3 in section 0 are PT's seal, cut-and-custody, lane and release. The table of 2.3 is PT §2's table with one column moved. I did not arrange this: section 2 was derived from the statement of a SemVM proof, and PT from asking what parties with different trust must have in common. They meet because both are answers to "what cannot be had without somebody's word".

### 3.2 What the SemVM changes about the premise

**It fills the one row pqois left to choice.** PT §2: "Validity: 'the computation must be done at least once. Every further copy is a trust choice'". PT §4.4 lists five answers and says of the fifth, a recursive proof, that "proofs belong at the border", because carrying history was cheaper than a 158 kB proof until the history passed some tens of steps, and that it "would not make it the only path to validity for anything". With the SemVM the proof is about 100 kB for one turn and a few hundred bytes a turn in a batch, proved in tens of milliseconds, with a Lean statement of what it means. The border moves to every step. Six of `variables.md`'s open variables then take a value by derivation and not by taste: X1 (state held by owners under seals), X2 (per-object witnesses), X3 (execution by the parties, commitments ordered), X4 (a validity proof), X6 (a recursive proof per object), X7 (a recursive proof of the history). X5, data, stays a choice per cell.

**It gives the issuer's rule policy teeth.** PT's rule policy "names the program (by hash)". A hash says which program, not what it does, and says nothing of the program after next. With 1.4 a rule policy can be a floor: a Lean relation, with a safety half and a liveness half, that every key the object ever has must be certified against. "Law can make an authority mandatory for a class of objects" (PT §9) has a counterpart: a participant can now make a *property* mandatory for an object, for good, without naming anyone to enforce it.

**It strengthens containment.** PT §5.2: a conservation rule at the asset's home, under which "a corrupt domain can inflate inside itself and can export at most what was deposited in it". With proofs a domain cannot inflate inside itself either: conservation inside every cell is its book's theorem, and across nesting it is `fractal_conservation_all_depths`. What a corrupt set of witnesses can still do is exactly the negatives: seal two valid histories (and so spend one balance toward two readers who each rely on that set), or withhold. The home's port still bounds what leaves.

**It sharpens "evidence in place of stake" into two different statements.** Stake was asked to do three jobs: vouch for validity, deter equivocation, and deter the rest. With validity proved there is no fraud to prove and the first job is gone, along with the bond, the window and the judge that went with it. Equivocation leaves transferable evidence by construction, because a one-time key used twice convicts itself; evidence does that job. And the remaining faults, withholding data and reading early, leave *no* evidence, so neither stake nor evidence deters them. For those the only instrument is choice: who is named, how many, in which failure domains. I would put the premise this way now: **proof in place of trust for what happened; evidence in place of stake for what was signed; choice in place of both for what is held.**

**It changes what a light client is.** `limits.md` §10 and v2 §0 give up "a light client that trusts nothing it did not choose". A head (line 2 of section 0) is checked with one proof and one receipt. The reader trusts the witnesses it chose to accept for uniqueness, and nothing and nobody for the content. That is the thing v2 said it gave up.

**It removes the reason anybody would have to found a chain.** `venue-hosting.md` ranked "a minimal custom chain" last because it "needs the most operators of any option". A cell needs witnesses, not a chain, and "3 of 4" people who run a signer that keeps a tree of one-time keys is a complete base for a cell whose receivers accept those four.

### 3.3 What pqois gives the SemVM

Everything in the second and third kinds of statement, none of which the workshop has in general form:

- **Uniqueness that is chosen and counted.** The demonstration takes its uniqueness from one host chain. A proof system has no notion of it at all.
- **A meaning for "dead" and "late"**: lanes that admit failure, at a standing authority, in that authority's own time.
- **Rosters that change and stay changed**: hand-offs checked from a descriptor, and closed epochs, so that a retired set cannot speak for its past (ER §2; H3b Lemma 1: with at most κ + q − n − 1 members corrupt when the hand-off certificate exists, no other certificate of that epoch can ever be produced).
- **Release as a policy the sender writes** over authorities that never coordinate, coupled to the decision that orders the input.
- **A joint decision between roots**: atomic commit with its exact trade between safe and live arbiters, and accountability without re-executing any ledger.
- **A policy language** in which one formula says who witnesses, who may open, what is accepted and where a dispute goes; and with it the place for AIs (budgeted sub-cells, leases, failure domains counted and not keys) and for legacy institutions (one more authority someone may name).
- **No token**, anywhere on the path.

### 3.4 The one design

A sketch at the level of records and rules. Every part marked *exists* is cited above; the join is new and unbuilt.

**A cell** is PT §4.1's cell with its program replaced by a book and its validity evidence fixed.

- *Genesis record*: the book's digest; the rule policy, which is a floor (a kernel statement every later key must be certified against), the admissible kinds of witness, the conservation home if the cell holds value, the availability rule, the exit clause, the dispute path; the first witness policy; the first root. The cell's identifier is the hash of this record.
- *Turn*: a `Turn` of the book's `TurnSys` (1.2). Shared cells seal input batches and private cells seal step records (2.2).
- *Receipt*: one-time signatures over (cell, sequence, digest) from witnesses satisfying the policy then in force. In a standing group this is a RATIFY message, which covers every cell the group sealed at that height under one root.
- *Head*: root, recursive proof from a root the reader holds, receipt. A reader walks the witness policies back to one it accepts, checks one proof, and is done.
- *Change of rules*: a turn that carries a `.zolean` certificate for the new key against the floor (`next_size_upgrade_sound` is the statement that this composes over any number of changes).
- *Change of witnesses*: a hand-off turn sealed under the old policy naming the new one; the old epoch's keys are erased before that seal leaves.

**Nesting.** A cell's book may hold accounts under verifier keys. An account whose key names another cell's configuration is that cell's *port*: the parent "refuses a port that would go below zero whatever the child's proof says". Under one parent, a movement between two children is one action. The parent is then the children's conservation home, their clock, and the natural holder of their data and their forced requests. A child whose parent does all four needs no witnesses of its own, only a seat that proves. This is the lightest cell there is, and it is how one authority serves many ledgers.

**Roots.** A cell with no parent is a root. Its witnesses are whoever its issuer and holders named: four people, a venue's thirty operators, a hundred-member set, or an existing chain, which is an authority like any other and is the home of whatever asset already lives on it. An asset whose home is a foreign chain enters as a port held by a program there, which checks proofs; the demonstration is one such port. Nothing is privileged about any root, and v2's range (flat votes to about a hundred members, a collector and one proof beyond) applies to each.

**Between roots.** AC's protocol, with two changes proofs allow. A receipt for a locked object carries the object's head, so the counterparty knows what it is worth without seeing its history (`integration.md` §0 said no foreign party could ever check "that a cell's history is valid"; a head is that check). And every certificate an arbiter or a participant must verify across hand-offs can be folded into one proof by whoever presents it.

**The validators' own hot path** is unchanged from H3a and H3b and is built in part: one-time hash votes at positions of a committed tree with durable erasure before send (`pqtr: crates/pqtr-sched`; 209 µs to check a vote at w = 16 [MEASURED via the first version of this note, from the crate's README]), RATIFY in `pqtr-bft`, closed epochs in Isabelle. What this note adds to it is only the observation of 2.2: for cells with a designated writer, RATIFY is the common path and agreement is the exception.

### 3.5 Should it be?

Yes, with the cautions PT already wrote for itself, each of which proofs make a little sharper.

*The widest authority becomes mandatory in practice.* Proofs lower the cost of being a small authority's client (a reader needs no faith in the small authority's execution, only in its seal), which works against concentration. They also make one authority able to seal any number of cells for tens of bytes each, which works for it. Which wins is not a technical fact.

*One proof system is a commons.* PT §9 lists "the formats themselves" as a place where totality could return. The proof system is now the largest format, and a break in it is the one failure that crosses every boundary a participant drew. 2.5 is the answer, and the first item of it (floors on ports) should be in the cell format from the start and not added later.

*Anonymity still rewards large shared witnesses.* Sealing a private cell's turns reveals a stream of digests and their timing to its witnesses. Hiding proofs remove the content and leave the metadata.

*A holder who loses its data loses the object.* Proofs do not change this row at all; custody receipts and backup formulas (PT §4.8) do.

---

## 4. Where our own protocols sit

The rule from 2.1: a protocol among validators survives as a protocol exactly where it guards a negative, a promise or a secret. Whatever it *checks* can become a claim in somebody's proof, and whatever ledger it settles on is a book.

| Work | What stays a protocol among holders, and why | What becomes a book or a claim |
|---|---|---|
| **Release on a decision** (`pqtr: papers/consensus-release`) | When a validator may let its share go. This is a promise about conduct, and the theorem is about the order of a signature and a disclosure. | That a released share is the right one for the sealed batch; that the turn executed exactly the opened inputs and that a left-out input stayed sealed (`excluded_order_stays_sealed` is this statement for the demonstration's committee). |
| **Keys with no joint setup, one per ticket** (`silent-release`); **joint key generation** (`threshold-mlkem`, `tske`); **the lattice identity-based scheme** | Holding the key material. Generation is where a secret is born and nothing can stand in for the holders. | Good form: a dealer's proof that its dealing is well formed in place of complaint rounds; a sender's proof that an envelope decrypts to something the book accepts, which removes the forced dispute of `pqtr: docs/horizon/01-mempool.md`. Neither is sized for this proof system. |
| **Sealed orders** (the workshop's blind sequencing, on `pqtr-sched`) | The holders' keys. The lock is not a separate protocol: it is the seal of 2.2, in its input form. | Everything after the opening. |
| **Clearing at a price** (`clearing-price`) | The search over shares. The book is never opened, so its shares are a lasting secret and belong to holders the traders chose. | *Settlement*, entirely: deposits, fills, refunds and the vault are a cell with a conservation theorem and a liveness floor. And, as a direction and not a result, the *correctness of the price*: an equilibrium is locally checkable, since each trader's fill being its demand at the public price is a private positive, and market clearing is conservation. If each trader (or its agent) proves its own fill in a hiding proof, the committee is trusted for privacy and no longer for the price. The obstacle is known: a trader who will not prove must be voided, which changes the aggregate, so this trades a correctness assumption for a griefing problem. |
| **The shuffle** | The permutation, which nobody may know. | Each party's layer, if a form of the network exists in which a party knows its own part; in the shared-switch form of the paper nobody does, and correctness stays with the protocol's own checks. What the shuffle is *for* changes little: hiding proofs hide content, and only a shuffle hides who submitted. |
| **Atomic commit** (`../../papers/atomic-commit`) | The joint decision and the arbiters' part in it. It is the purest negative in the stack: "the other outcome was certified nowhere". | Every certificate check, and the worth of each locked object. Under a common parent the protocol is not needed at all. |
| **One-time votes, closed epochs** (H3a, H3b, ER) | All of it: this is how a negative is signed and how a promise about the past is kept. | A certificate of such votes as a claim in a proof, for outsiders. Unmeasured (section 6). |

Two things this table says about the work already done.

First, the three critical findings of the cold audit against `pqtr: docs/clearing-settlement.md` (a refund path that never rechecked what a bind step was supposed to have checked; a deposit anyone could claim a slot for; a result that marks a batch resolved with nothing in it) are all of one kind [READ the audit, section 2 A]. None is about a secret. Each is a ledger rule that was written in prose and enforced by nobody: the first is a failure of conservation, the second of authorization, the third of liveness, which is to say of `VaultSafe`, of a leg's key, and of `VaultLive`. A settlement design that is a book has to state its conservation and its liveness as theorems before it has a key at all. That is the strongest practical argument I know for this picture: our own worst bugs this week were in the part a proof would have covered, and the parts that must stay protocols (the comparisons under shares, the release rule) are the parts that were machine-checked.

Second, the papers each re-introduce "n = 3f + 1 validators of a chain". In this picture there is one object they all attach to, the authority with its seal, lane, cut and release, and each paper is one thing an authority can hold or promise. That is a better common frame than a chain, and it is the one PT already drew.

**What to build next**, in the order the argument suggests. Every item is our own protocol; proof items are marked ⊢.

1. **The head.** A cell library in which a head is a SemVM state proof and a receipt from `pqtr-sched`'s `Resolver`: PT §8's first build with its validity evidence fixed. ⊢ the theorem that joins the two halves, which neither repository has: from `turns_sound` and quorum intersection, *a head a reader accepts is the fold of the book's step over the sealed inputs from the root it held, and no other head for that sequence number can be accepted by a reader of the same policy, unless a named hash event occurred or more than 2t − m − 1 witnesses sealed twice, in which case their signatures convict them.* Its parts exist in Lean and in Isabelle; the statement is the design in one sentence.
2. **The exception path.** ⊢ the agreement protocol with one-time votes over abstract thresholds (core §2.4), with its job restated: it replaces a stuck writer and decides deadlines, and RATIFY alone carries safety. This is the largest proof on the list.
3. **Forced requests as a consumed cut**, in the turn contract of a shared cell. ⊢ that a request in a signed cut is in the state by the next sealed turn or that turn has no proof.
4. **Dark settlement as a book**, with conservation and liveness floors, and the one-good clamp inside the search. This repairs the audit's findings in the place they belong.
5. **Certificates as claims**: a quorum of one-time hash signatures verified inside a proof, so that hand-off chains fold. Measure before designing around it.
6. **Atomic commit, first implementation**, with heads in its receipts. ⊢ the convicted-arbiter rule under closed epochs (ER §6).
7. **Floors on ports** in the cell format, with `VaultLive` for the port.
8. **The lifted-plan prover**, in the workshop: it is what makes "foreign programs are lifted" a measured sentence and not only a proved one. This belongs to the workshop's session and goes to it as a note.

---

## 5. What is ember's to decide, and why none of it can be derived

**The analysis the proof layer rests on.** Every guarantee in this note that is a positive is as good as one soundness statement. The workshop's targets differ by a factor of 1.5 to 2 in queries, and the choice between them is a statement about which adversary is real (a classical one with 2^64 hash queries; a quantum one; one that the "conventional" accounting has in mind). ember took this decision once on 2026-12-17 for a setting in which bytes on a host chain were the cost. In the picture above bytes are cheaper and a break is total, so the same question has different weights. No argument from the object says which adversary to believe in.

**Whether erasure is an acceptable hypothesis.** Closed epochs, and with them every statement that a history cannot be rewritten by a retired set, rest on honest machines destroying keys, which "nobody can check from outside" (ER §2). The alternatives are a trusting period or accepting that a roster's power never ends. H3a judges that for a system with no stake erasure "has to be in some form". That is a judgement about machines and operators, not a theorem.

**Whether we found an authority or only publish formats.** The derivation says no particular authority is needed: a cell names its own. It also says a wide one is useful, as a common arbiter for strangers, a time anchor and a home for assets that want one (PT §7.1). Whether we run one is about what ember wants to operate and about how much weight to give the caution that the widest authority tends to become mandatory. The design is the same either way, which is why it cannot be read off the design.

Not on this list: anything about the demonstration's vault, committee, costs or bond. Those are choices of one host and one audience, and nothing above depends on them.

---

## 6. Claims here that most need scrutiny

1. **"Consistent broadcast is enough for a proved ledger; agreement is the exception path"** (2.2). It rests on the step being total and on a designated writer. I argued it from `Turn` and from core's own statement about RATIFY; nobody has written the protocol in which a group's members seal without first agreeing, and the wedge and its repair are where such a protocol would be subtle. For sealed inputs it also needs every holder to obtain the certificate before releasing, which a transferable certificate allows and which I did not work through against core's rules R1 to R3.
2. **"A reader's safety does not depend on witnesses checking proofs"** (2.2). True for a reader who checks the head. A payer that releases value on a child's word must check, in its book or natively, and a parent whose book did not would be a parent with a bug, not a counterexample. I state it because it is the reason the base needs no machine, and it should be attacked.
3. **"Section 2's remainder is PT's authority"** (3.1). I read PT §0 to §2, §4, §5, §7.1 and §9 and not §3, §6 or §8. A requirement in the parts I did not read that needs witnesses to do a fifth thing would weaken the identification.
4. **The equilibrium-certificate direction for clearing** (section 4). It is an observation about what is locally checkable, joined to nothing: no leakage analysis of what per-trader proofs and public conservation reveal to an adversary that places its own orders, and no answer to the voided trader.
5. **Certificates of hash votes inside the proof system.** The first version multiplied two measurements of different hashes to get 0.8 s for a 31-member certificate. I have dropped the number and kept the idea as unmeasured.
6. **"A foreign chain is a book."** The Lean statements are about Solana's runtime and its finality under stated premises. I read their headers. I did not check how much of the chain receipt is emitted and proved end to end, and I found nothing comparable for any other chain.
7. **Metadata.** A base that seals every cell's digests sees who steps when. Nothing here improves on PT §5.3.

## 7. What I read, and what I did not

**The workshop** (at its commit of 2026-12-22 22:15). After a search of the whole tree for the machine's name, grouped by crate: the module documentation and public type definitions of `sem_vm.rs`; the headers of `fixed_point_recursion.rs` and `solana_squared.rs`. Lean: `SemVmRefine` (header, section 1, the statements of `book_sound` and `book_sound_ports`); `SemVmState` (header and section 2 in full); `SemVmRootBound` (header and section 1); the headers of `VkRefinement`, `VaultFloor`, `UpgradeFloor`, `NextSizeUpgrade`, `KernelConsistency`, `KernelSound`, `ZkLean/SemVmBook`, `ZkLeanKernelRefine`, `ZkLeanWholeBook`, `FractalSolanaSquared`; in `solana-lift`, the headers of `Refine`, `Path/Plan`, `Consensus/Finality`, `Consensus/ChainReceipt`. Documents: WL and DL in full; HYP's ranked findings, §6 and §7; ember's interrogation note in full and the first 40 lines of the lane report it cites. Theorem names quoted from the demonstration (`fractal_conservation_all_depths`, `zoda_header_is_da_and_pcs`, `excluded_order_stays_sealed`, `corrupt_committee_cannot_settle_unverified_claim`) were checked to exist; their statements were read only where a header gives them. Not read: any Lean proof; `SemVmRegionsEmit`; the proof system's crates; `docs/foundations/recursive-proof-budget.md` (2026-12-17, older than the recursion code); the node and the Solana program, which this version does not reason from. **Not established:** whether any lifter of EVM bytecode exists (I found EVM only as a target that verifies proofs, under `dreggference`, and did not open the Aurora repository's EVM modules); the state of the lifted-plan prover after 2026-12-21; how much of the Solana chain receipt runs end to end.

**This repository.** PT as listed in 6.3. `architectures.md`: header, §4, §5. `open-problems.md`: header, B.1, D, (d). `variables.md`: X1 to X9. `timed-release.md`: §0, §6. `integration.md`: §0, §1. `committees.md`: §0, §2.5. `thresholds-and-overlap.md`: §0. core: §0 and the first table. ER: to the end of §2. The atomic-commit paper: its abstract. For v2, AC, `aggregation.md`, `limits.md`, `venue-hosting.md` and TERMINATION I rely on what the first version of this note read and quoted, and did not reopen them. The brief for this version asked for the design directory in full; it is some 850 kB and I read the parts listed, chosen for bearing on the question. `committees.md` and `thresholds-and-overlap.md` in particular were read for their conclusions only.

**pqtr.** README (the first 60 lines); `docs/horizon/README.md` in full; H3b §0; the abstracts of the clearing and shuffle papers. The cold audit of 2026-12-22 in full. H3a and the other horizon notes: only through the horizon README and the first version of this note.

## 8. What changed from the first version, and why

**The question.** The first version asked what SolanaSquared needs from the chain under it and derived an "ideal chain" as a better host for that ledger. This version asks what any ledger defined by a book needs from anything, and finds that the answer is not a chain.

**Removed.** The table of what the vault costs on Solana in compute units and transactions; the sizes of Ed25519 certificates; the list of the vault's trust assumptions; the note on the operator bond; the section on moving SolanaSquared or settling it on two chains; and three of the four "decisions that are ember's", which were about where the demonstration's funds live, what stands behind its sequencer's promises and who holds its sealed orders by default. All of it reasoned from one host's limits. Where a number from that material is still used (the size and verification time of a batch proof), it is used as a measurement of the proof system.

**Kept, with its sources.** That validity needs no committee and uniqueness and data do; that a single seat suffices inside a ledger; the two cautions on sealed orders; floors on ports as the defence that does not depend on the proof system; one-time votes and closed epochs for the validators' own path; one action under a common ancestor and atomic commit otherwise; a light client that checks a proof. The first version reached each of these from the vault. Here each follows from the form of the statement a proof makes, which is a better reason and covers more.

**Reframed.** The first version said the two projects were "the two halves of one design" and then designed a chain ("a root") out of them. The halves are right and the chain was the residue of the question. What is under a general proving machine is pqois's authority, of which a chain's validator set is one kind.

**New.** The three kinds of statement (2.1). A proved ledger as a single-writer object, and RATIFY as the common path (2.2). Censorship bounded by a consumed cut. Keys that carry theorems, and rule policies as floors (1.4, 3.2). A foreign chain as a book (1.5). The restatement of the premise as proof, evidence and choice (3.2). The reading of this week's settlement bugs as rule bugs (section 4). The files the first version said it had not opened are now read in the parts listed in section 7, and the one of them that mattered most, `participant-trust.md`, turned out to contain the object this note was looking for.
