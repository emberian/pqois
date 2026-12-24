/-
# The genesis signature of `pqois-kernel`

A verifier is a register program over 256-bit words with bounded loops. It reads tapes: its key, the
state before and after, what comes in and goes out, the step it is about, signatures, challenges and the
prover's messages. It may call a hash and external verifiers. Those two are an `Oracle`, over which every
statement below is quantified: a certificate holds whatever they are.

A cell's identity is a `Spec`: its ports and how its holder leaves. Its implementation of the moment is
an `Impl`. `Admits O spec impl` is what the chain asks to see proved before it runs `impl`, and
`Migrates O old new m` before `m` rewrites a state. `ParetoOptimizes O ports old new r` is what it asks for
where nobody signs for the change. A committed state is rewritten by whoever can open it, who shows the chain two
roots and a proof: `MigratesBy` and `Settles` are what is asked of the verifier of that proof. What a proof assumes beyond this file is a hypothesis
of its statement, which the chain writes itself.

The file is checked by Lean, exported by `leanexport`, and checked again by the crate's kernel when it loads.
-/
set_option autoImplicit false

namespace Pq

/-! ## Words -/

abbrev W := BitVec 256

def w (n : Nat) : W := BitVec.ofNat 256 n

/-- Entry `i` of a list. Lean's own `l[i]?` comes with a function that panics, and so with strings. -/
def entry {α : Type} : List α → Nat → Option α
  | [], _ => none
  | a :: _, 0 => some a
  | _ :: l, i + 1 => entry l i

/-- Word `i` of a list, zero past its end. -/
def get (l : List W) (i : Nat) : W := (entry l i).getD 0#256

/-- A hash, and external verifier `k`'s answer to a statement and a proof. -/
structure Oracle where
  hash : W → W → W
  ext : W → W → W → W

/-- The hash of a list under a first word `r`. With `r` secret it is a commitment to the list. -/
def absorb (O : Oracle) (r : W) (l : List W) : W := l.foldl O.hash (O.hash r (w l.length))

/-! ## The machine -/

/-- `ctx` holds the cell, its sequence number, the digest of the bundle, the two roots, and the digest of
the step, in this order. `auth` holds signatures. `chal` holds the challenges, oldest first. -/
inductive Tape where
  | vk | pre | post | inn | out | ctx | auth | chal

/-- Arithmetic modulo `2^64`, or modulo `2^256`. -/
inductive Size where
  | word | full

inductive Op where
  | add | sub | mul | and | or | xor | shl | shr | lt | eq

/-- `msg j i`: word `i` of the prover's message of round `j`. -/
inductive Tm where
  | lit (n : Nat)
  | reg (r : Nat)
  | rd (t : Tape) (i : Tm)
  | msg (j i : Tm)
  | hash (a b : Tm)
  | ext (k : Nat) (a b : Tm)
  | op (o : Op) (z : Size) (a b : Tm)

/-- `check e` rejects when `e` is zero. `loop n r b` runs `b` with register `r` at `0, …, n - 1`. -/
inductive Stm where
  | skip
  | set (r : Nat) (e : Tm)
  | check (e : Tm)
  | seq (a b : Stm)
  | cond (c : Tm) (a b : Stm)
  | loop (n r : Nat) (b : Stm)

def Size.modulus : Size → Nat
  | .word => 2 ^ 64
  | .full => 2 ^ 256

/-- The operation before it is reduced modulo `m`. A shift by 256 or more leaves nothing, and says so without
making a number that long. -/
def Op.run (m a b : Nat) : Op → Nat
  | .add => a + b
  | .sub => a + (m - b)
  | .mul => a * b
  | .and => a &&& b
  | .or => a ||| b
  | .xor => a ^^^ b
  | .shl => if b < 256 then a <<< b else 0
  | .shr => a >>> b
  | .lt => if a < b then 1 else 0
  | .eq => if a = b then 1 else 0

def Op.on (o : Op) (z : Size) (a b : W) : W :=
  w (o.run z.modulus (a.toNat % z.modulus) (b.toNat % z.modulus) % z.modulus)

structure Env where
  tape : Tape → List W
  msgs : List (List W)

abbrev Regs := Nat → W

def put (ρ : Regs) (r : Nat) (v : W) : Regs := fun k => if k = r then v else ρ k

def val (O : Oracle) (e : Env) (ρ : Regs) : Tm → W
  | .lit n => w n
  | .reg r => ρ r
  | .rd t i => get (e.tape t) (val O e ρ i).toNat
  | .msg j i => get ((entry e.msgs (val O e ρ j).toNat).getD []) (val O e ρ i).toNat
  | .hash a b => O.hash (val O e ρ a) (val O e ρ b)
  | .ext k a b => O.ext (w k) (val O e ρ a) (val O e ρ b)
  | .op o z a b => o.on z (val O e ρ a) (val O e ρ b)

/-- `f 0`, then `f 1`, …, then `f (n - 1)`, unless one of them rejects. -/
def iter (f : Nat → Regs → Option Regs) : Nat → Regs → Option Regs
  | 0, ρ => some ρ
  | n + 1, ρ => (iter f n ρ).bind (f n)

def exec (O : Oracle) (e : Env) : Stm → Regs → Option Regs
  | .skip, ρ => some ρ
  | .set r t, ρ => some (put ρ r (val O e ρ t))
  | .check t, ρ => if val O e ρ t = 0#256 then none else some ρ
  | .seq a b, ρ => (exec O e a ρ).bind (exec O e b)
  | .cond c a b, ρ => if val O e ρ c = 0#256 then exec O e b ρ else exec O e a ρ
  | .loop n r b, ρ => iter (fun i ρ => exec O e b (put ρ r (w i))) n ρ

def Accepts (O : Oracle) (e : Env) (s : Stm) : Prop :=
  ∃ ρ, exec O e s (fun _ => 0#256) = some ρ

/-! ## Identities and implementations -/

/-- `asset`: what comes in and what goes out is the change of the balance.
`action`: its key changes only in a step the key's holder signed.
`guard`: an `action` whose signature every step needs in which an asset leaves. -/
inductive Kind where
  | asset | action | guard

/-- `keyed`: the holder of every key takes everything out. `free`: anyone sends everything home. -/
inductive Exit where
  | keyed | free

/-- What a cell is, whatever runs it. -/
structure Spec where
  ports : List Kind
  exit : Exit

/-- `opened`: a step shows the state's words. `committed`: it shows a commitment to them. -/
inductive Store where
  | opened | committed

/-- What runs a cell now. `view` reads a state as one word for each port, and `inv` is not zero on the
states the implementation keeps. Both read the state from the tape `pre`. -/
structure Impl where
  vk : List Nat
  store : Store
  width : Nat
  rounds : Nat
  bound : Nat
  check : Stm
  view : List Tm
  inv : Tm

def own (s : List W) : Env where
  tape
    | .pre => s
    | _ => []
  msgs := []

def look (O : Oracle) (v : List Tm) (s : List W) : List W := v.map (val O (own s) fun _ => 0#256)

def holds (O : Oracle) (f : Tm) (s : List W) : Prop := val O (own s) (fun _ => 0#256) f ≠ 0#256

/-! ## Steps -/

/-- What is public of a step. `pre` and `post` are what the implementation's store shows of the states. -/
structure Step where
  cell : W
  seq : W
  bundle : W
  pre : List W
  post : List W
  inn : List W
  out : List W
  auth : List W

/-- `shown` is what a step shows of the state `s`. For a committed store this opens the root. -/
def Shows (O : Oracle) (im : Impl) (shown s : List W) : Prop :=
  s.length = im.width ∧ match im.store with
    | .opened => shown = s
    | .committed => ∃ r, shown = [absorb O r s]

def Store.root (O : Oracle) : Store → List W → W
  | .opened, l => absorb O 0#256 l
  | .committed, l => get l 0

/-- What a signature on a step is about: which step of which cell, in which bundle, from where to where,
and what it moves. The bundle's digest binds who else takes part, so who is paid. -/
def digest (O : Oracle) (m : Store) (t : Step) : W :=
  absorb O 0#256 ([t.cell, t.seq, t.bundle, m.root O t.pre, m.root O t.post] ++ t.inn ++ t.out)

def ctx (O : Oracle) (m : Store) (t : Step) : List W :=
  [t.cell, t.seq, t.bundle, m.root O t.pre, m.root O t.post, digest O m t]

/-! ## Signatures

A key is the root of a tree over `2^32` one-time keys, one for each sequence number of the cell. The
witnesses seal one step for each number, so a holder who signs no two steps of one number uses each
one-time key once, also when a sealed step is refused. A one-time signature is 67 words, each part of the
way along a chain of 15 hashes: 64 for the digits of the digest and 3 for their checksum. -/

def nib (x i : Nat) : Nat := x >>> (4 * i) &&& 15

def csum (d : W) : Nat → Nat
  | 0 => 0
  | i + 1 => csum d i + (15 - nib d.toNat i)

def digit (d : W) (i : Nat) : Nat := if i < 64 then nib d.toNat i else nib (csum d 64) (i - 64)

def tweak (seq : W) (i j : Nat) : W := w (seq.toNat * 65536 + (i * 256 + j))

/-- The hashes from `d` up to the end of chain `i`. -/
def climb (O : Oracle) (seq : W) (i d : Nat) (x : W) : Nat → W
  | 0 => x
  | j + 1 => if j < d then climb O seq i d x j else O.hash (climb O seq i d x j) (tweak seq i j)

/-- The one-time key that a signature at words `o, …, o + 66` of `sig` opens for the digest `d`. -/
def leaf (O : Oracle) (seq d : W) (sig : List W) (o : Nat) : Nat → W
  | 0 => 0#256
  | i + 1 => O.hash (leaf O seq d sig o i) (climb O seq i (digit d i) (get sig (o + i)) 15)

/-- From a leaf to the root, by the 32 words after the signature. -/
def path (O : Oracle) (seq : W) (sig : List W) (o : Nat) (x : W) : Nat → W
  | 0 => x
  | i + 1 =>
    if seq.toNat >>> i &&& 1 = 0 then O.hash (path O seq sig o x i) (get sig (o + 67 + i))
    else O.hash (get sig (o + 67 + i)) (path O seq sig o x i)

/-- The key that the signature at `sig[o..]` opens for digest `d` at sequence number `seq`. -/
def keyOf (O : Oracle) (seq d : W) (sig : List W) (o : Nat) : W :=
  path O seq sig o (leaf O seq d sig o 67) 32

def Kind.signs : Kind → Bool
  | .asset => false
  | _ => true

/-- Signatures among the first `n` ports. Each is 99 words of the tape `auth`. -/
def slots (ports : List Kind) (n : Nat) : Nat := (ports.take n).countP Kind.signs

/-! ## The floor -/

/-- No asset leaves. -/
def NoneOut (ports : List Kind) (out : List W) : Prop :=
  ∀ i : Nat, entry ports i = some Kind.asset → get out i = 0#256

/-- `b` and `b'` are what the port reads before and after, `d` the digest of the step. -/
def FloorAt (O : Oracle) (ports : List Kind) (t : Step) (d : W) (i : Nat) (b b' : W) : Kind → Prop
  | .asset => b.toNat + (get t.inn i).toNat = b'.toNat + (get t.out i).toNat
  | .action => b' = b ∨ keyOf O t.seq d t.auth (99 * slots ports i) = b
  | .guard => (NoneOut ports t.out ∧ b' = b) ∨ keyOf O t.seq d t.auth (99 * slots ports i) = b

/-- **The floor**: what every step of a cell with these ports satisfies, read through `view`. -/
def Floor (O : Oracle) (ports : List Kind) (view : List Tm) (t : Step) (d : W) (s s' : List W) : Prop :=
  ∀ (i : Nat) (k : Kind), entry ports i = some k →
    FloorAt O ports t d i (get (look O view s) i) (get (look O view s') i) k

/-- What an accepted step keeps. There are states that the step shows, and from the first, if it has the
invariant, to the second, the floor and the invariant hold. For a committed store these are openings of
the two roots. -/
def Kept (O : Oracle) (ports : List Kind) (im : Impl) (t : Step) : Prop :=
  ∃ s s', Shows O im t.pre s ∧ Shows O im t.post s' ∧
    (holds O im.inv s → Floor O ports im.view t (digest O im.store t) s s' ∧ holds O im.inv s')

/-! ## Soundness of a verifier, as a game -/

/-- `acc ms cs`: the verifier accepts messages `ms` under challenges `cs`, both oldest first.

**Round-by-round soundness of the interactive verifier.** With no round left: if some last message is
accepted, `P`. With a round left: whatever the prover says, among any `b + 1` different challenges there
is one after which soundness still holds. So at most `b` challenges of a round are bad, and over
challenges of 256 bits the error of a round is at most `b / 2^256`. -/
def Sound (acc : List (List W) → List W → Prop) (b : Nat) (P : Prop) :
    Nat → List (List W) → List W → Prop
  | 0, ms, cs => ∀ m, acc (ms ++ [m]) cs → P
  | n + 1, ms, cs => ∀ m (f : Nat → W), (∀ i j, i < j → j ≤ b → f i ≠ f j) →
      ∃ i, i ≤ b ∧ Sound acc b P n (ms ++ [m]) (cs ++ [f i])

/-- The prover has a message at every turn, whatever the challenges, and none too long to send. -/
def Wins (acc : List (List W) → List W → Prop) : Nat → List (List W) → List W → Prop
  | 0, ms, cs => ∃ m : List W, m.length ≤ 65536 ∧ acc (ms ++ [m]) cs
  | n + 1, ms, cs => ∃ m : List W, m.length ≤ 65536 ∧ ∀ c, Wins acc n (ms ++ [m]) (cs ++ [c])

/-! ## What a cell asks of an implementation -/

def Impl.env (O : Oracle) (im : Impl) (t : Step) (ms : List (List W)) (cs : List W) : Env where
  tape
    | .vk => im.vk.map w
    | .pre => t.pre
    | .post => t.post
    | .inn => t.inn
    | .out => t.out
    | .ctx => ctx O im.store t
    | .auth => t.auth
    | .chal => cs
  msgs := ms

def Impl.accepts (O : Oracle) (im : Impl) (t : Step) (ms : List (List W)) (cs : List W) : Prop :=
  Accepts O (im.env O t ms cs) im.check

/-- Words a step shows of a state. -/
def Impl.shown (im : Impl) : Nat :=
  match im.store with
  | .opened => im.width
  | .committed => 1

/-- The lengths of a step's tapes, which the node checks before it runs a verifier. -/
def Formed (ports : List Kind) (im : Impl) (t : Step) : Prop :=
  t.pre.length = im.shown ∧ t.post.length = im.shown ∧ t.inn.length = ports.length ∧
    t.out.length = ports.length ∧ t.auth.length = 99 * slots ports ports.length

/-- What it is for external verifier `k` to be right about the steps of `im`: whatever it accepts for a step's
digest and signatures keeps the floor. A certificate can assume this, under a name the cell permits. -/
def Right (O : Oracle) (k : Nat) (ports : List Kind) (im : Impl) : Prop :=
  ∀ t, Formed ports im t → ∀ p, O.ext (w k) (absorb O (digest O im.store t) t.auth) p = w 1 → Kept O ports im t

/-- Every accepted step keeps the floor and the invariant. -/
def Cage (O : Oracle) (ports : List Kind) (im : Impl) : Prop :=
  ∀ t, Formed ports im t → Sound (im.accepts O t) im.bound (Kept O ports im t) im.rounds [] []

/-- What each port reads after everything left: nothing at an asset, the next key at a keyed exit. -/
def Left (O : Oracle) (sp : Spec) (view : List Tm) (s s' next : List W) : Prop :=
  ∀ (i : Nat) (k : Kind), entry sp.ports i = some k → get (look O view s') i = match k, sp.exit with
    | .asset, _ => 0#256
    | _, .keyed => get next i
    | _, .free => get (look O view s) i

/-- The step takes everything out and nothing in. -/
def Leaving (O : Oracle) (ports : List Kind) (view : List Tm) (s : List W) (t : Step) : Prop :=
  ∀ (i : Nat) (k : Kind), entry ports i = some k → get t.inn i = 0#256 ∧ get t.out i = match k with
    | .asset => get (look O view s) i
    | _ => 0#256

/-- Every key signs. -/
def AllSign (O : Oracle) (ports : List Kind) (m : Store) (view : List Tm) (s : List W) (t : Step) : Prop :=
  ∀ (i : Nat) (k : Kind), entry ports i = some k → k.signs = true →
    keyOf O t.seq (digest O m t) t.auth (99 * slots ports i) = get (look O view s) i

/-- From every state with the invariant there is a state in which everything left, with the next keys the
holder chose, and every step there that takes everything out is accepted: signed by every key if the exit
is keyed, and from anyone if it is free. -/
def FireExit (O : Oracle) (sp : Spec) (im : Impl) : Prop :=
  ∀ s next : List W, s.length = im.width → holds O im.inv s →
    ∃ s' : List W, s'.length = im.width ∧ Left O sp im.view s s' next ∧
      ∀ t, Formed sp.ports im t → Shows O im t.pre s → Shows O im t.post s' →
        Leaving O sp.ports im.view s t →
        (match sp.exit with
          | .keyed => AllSign O sp.ports im.store im.view s t
          | .free => True) →
        Wins (im.accepts O t) im.rounds [] []

/-- **The admission statement.** -/
def Admits (O : Oracle) (sp : Spec) (im : Impl) : Prop :=
  im.view.length = sp.ports.length ∧ Cage O sp.ports im ∧ FireExit O sp im

/-- **The migration statement**: `m` takes a state of `old` to one of `new` that reads the same at every
port. How either is shown does not matter. -/
def Migrates (O : Oracle) (old new : Impl) (m : List Tm) : Prop :=
  ∀ s : List W, s.length = old.width → holds O old.inv s →
    (look O m s).length = new.width ∧ holds O new.inv (look O m s) ∧
      look O new.view (look O m s) = look O old.view s

/-! ## Changes that nobody signs for

`Admits` says that the holder's messages exist, and `Migrates` that the ports read the same. Where the holder
does not sign for a change that is too little. A new verifier could ask for two factors of a number, which
exist and which its author alone knows. It could also drop whatever the state holds beside its ports, and the
rules about it. So such a change has to be one of the verifier alone: states correspond one to one, and each
verifier accepts what the other does, by messages that a program on the chain writes from the other's. A
secret that this program needs is in its text. -/

/-- A program that writes the messages for one implementation from an accepted transcript for another.
Message `j` has as many words as entry `j` of `sizes` says. Its word `i` is register 0 after a run of `word`
that starts with `j` in register 0 and `i` in register 1, and zero if that rejects. -/
structure Translator where
  sizes : List Nat
  word : Stm

/-- `f 0, …, f (n - 1)`. -/
def upto {α : Type} (f : Nat → α) : Nat → List α
  | 0 => []
  | n + 1 => upto f n ++ [f n]

/-- What the translator reads: the tapes of the step `t` of `im`, the messages `ms` that `im` accepted, after
them the challenges `cs` they were accepted under as one message more, and as challenges the new ones that
were drawn so far. -/
def Translator.say (O : Oracle) (tr : Translator) (im : Impl) (t : Step) (ms : List (List W)) (cs drawn : List W)
    (j i : Nat) : W :=
  match exec O (im.env O t (ms ++ [cs]) drawn) tr.word (put (put (fun _ => 0#256) 0 (w j)) 1 (w i)) with
  | some ρ => ρ 0
  | none => 0#256

def Translator.run (O : Oracle) (tr : Translator) (im : Impl) (t : Step) (ms : List (List W)) (cs cs' : List W) :
    List (List W) :=
  upto (fun j => upto (tr.say O im t ms cs (cs'.take j) j) ((entry tr.sizes j).getD 0)) tr.sizes.length

/-- No other word and no other list as long give the root that `r` and `s` give. -/
def Alone (O : Oracle) (r : W) (s : List W) : Prop :=
  ∀ (q : W) (u : List W), u.length = s.length → absorb O q u = absorb O r s → q = r ∧ u = s

/-- `a` shows the state `s`, and `b` in the same way, under the same word if it is committed, what `m` makes
of it. A transcript for `a` may open it to whatever it opens to, and is then not about `s`. So this speaks of
oracles at which it opens to `s` alone. A program sees the hashes that it asks for, and they are the same at such
an oracle unless two of them collide. -/
def Paired (O : Oracle) (st : Store) (m : List Tm) (s a b : List W) : Prop :=
  match st with
  | .opened => a = s ∧ b = look O m s
  | .committed => ∃ r, a = [absorb O r s] ∧ b = [absorb O r (look O m s)] ∧ Alone O r s

/-- `t'` is for `new` the step that `t` is for `old`, from `s` to `s'`: at the same place, with the same flows,
and signed by whoever signed `t`. -/
def Alike (O : Oracle) (ports : List Kind) (old new : Impl) (m : List Tm) (s s' : List W) (t t' : Step) : Prop :=
  (t'.cell = t.cell ∧ t'.seq = t.seq ∧ t'.bundle = t.bundle ∧ t'.inn = t.inn ∧ t'.out = t.out) ∧
    Paired O old.store m s t.pre t'.pre ∧ Paired O old.store m s' t.post t'.post ∧
    ∀ (i : Nat) (k : Kind), entry ports i = some k → k.signs = true →
      keyOf O t.seq (digest O old.store t) t.auth (99 * slots ports i) = get (look O old.view s) i →
      keyOf O t'.seq (digest O new.store t') t'.auth (99 * slots ports i) = get (look O old.view s) i

/-- Whoever has a transcript that `old` accepts for a step can have `new` accept the step that is like it,
whatever the new challenges, by the messages that `tr` writes. -/
def Simulates (O : Oracle) (ports : List Kind) (old new : Impl) (m : List Tm) (tr : Translator) : Prop :=
  tr.sizes.length = new.rounds + 1 ∧
    ∀ (s s' : List W) (t t' : Step), s.length = old.width → s'.length = old.width → holds O old.inv s →
      Formed ports old t → Formed ports new t' → Alike O ports old new m s s' t t' →
      ∀ (ms : List (List W)) (cs : List W), ms.length = old.rounds + 1 → cs.length = old.rounds →
        old.accepts O t ms cs →
        ∀ cs' : List W, cs'.length = new.rounds → new.accepts O t' (tr.run O old t ms cs cs') cs'

/-- `back` gives every state back that `m` rewrote. -/
def Undoes (O : Oracle) (im : Impl) (m back : List Tm) : Prop :=
  ∀ s : List W, s.length = im.width → holds O im.inv s → look O back (look O m s) = s

/-- A change of implementation: how states are rewritten and rewritten back, and how messages are. -/
structure Rewrite where
  map : List Tm
  back : List Tm
  wit : Translator
  witBack : Translator

/-- **The optimization statement.** It leaves the holder all they could do and lets nobody do more. That `new`
is cheaper the chain reads off the programs. -/
def ParetoOptimizes (O : Oracle) (ports : List Kind) (old new : Impl) (r : Rewrite) : Prop :=
  old.store = new.store ∧ (Migrates O old new r.map ∧ Migrates O new old r.back) ∧
    (Undoes O old r.map r.back ∧ Undoes O new r.back r.map) ∧
    Simulates O ports old new r.map r.wit ∧ Simulates O ports new old r.back r.witBack

/-! ## Rewriting a state that nobody shows

The chain has the root of a committed state and not its words, so it cannot apply a map. Whoever has the words
does, and names the root of what comes out. A `Checker` is a verifier for that claim. It is a program of the
same machine, and what is proved of it is the same game as for a step. -/

structure Checker where
  vk : List Nat
  rounds : Nat
  bound : Nat
  check : Stm

/-- The root `post` is to stand for the root `pre`, at one place in a cell's history. -/
structure Crossing where
  cell : W
  seq : W
  pre : W
  post : W

def Crossing.digest (O : Oracle) (x : Crossing) : W := absorb O 0#256 [x.cell, x.seq, x.pre, x.post]

def Checker.env (O : Oracle) (v : Checker) (x : Crossing) (ms : List (List W)) (cs : List W) : Env where
  tape
    | .vk => v.vk.map w
    | .pre => [x.pre]
    | .post => [x.post]
    | .ctx => [x.cell, x.seq, x.pre, x.post, x.digest O]
    | .chal => cs
    | _ => []
  msgs := ms

def Checker.accepts (O : Oracle) (v : Checker) (x : Crossing) (ms : List (List W)) (cs : List W) : Prop :=
  Accepts O (v.env O x ms cs) v.check

/-- `root` commits to the `n` words `s` under `r`. -/
def Opens (O : Oracle) (n : Nat) (root r : W) (s : List W) : Prop := s.length = n ∧ root = absorb O r s

/-- There are states of `old` and of `new` under the two roots, and if the first has its invariant, the second has
its own and reads the same. -/
def Passed (O : Oracle) (old new : Impl) (x : Crossing) : Prop :=
  ∃ r s r' s', Opens O old.width x.pre r s ∧ Opens O new.width x.post r' s' ∧
    (holds O old.inv s → holds O new.inv s' ∧ look O new.view s' = look O old.view s)

/-- **The private migration statement**, for a change that the owner signs. Whatever `v` accepts is a change of
representation as `Migrates` has it, and which one is nobody's business. -/
def MigratesBy (O : Oracle) (old new : Impl) (v : Checker) : Prop :=
  (old.store = .committed ∧ new.store = .committed) ∧
    ∀ x, Sound (v.accepts O x) v.bound (Passed O old new x) v.rounds [] []

/-- What the maps make of a state, one after the other. -/
def through (O : Oracle) : List (List Tm) → List W → List W
  | [], s => s
  | m :: ms, s => through O ms (look O m s)

/-- The second root is that of what the maps make of the `n` words under the first, **under the same word**. So
there is one root that a state can cross to, and nobody chooses it. -/
def Settled (O : Oracle) (n : Nat) (ms : List (List Tm)) (x : Crossing) : Prop :=
  ∃ r s, Opens O n x.pre r s ∧ x.post = absorb O r (through O ms s)

/-- **The settlement statement**, for changes that nobody signed for and that wait beside a committed state. -/
def Settles (O : Oracle) (n : Nat) (ms : List (List Tm)) (v : Checker) : Prop :=
  ∀ x, Sound (v.accepts O x) v.bound (Settled O n ms x) v.rounds [] []

/-- What it is for external verifier `k` to be right about these maps. -/
def RightAcross (O : Oracle) (k n : Nat) (ms : List (List Tm)) : Prop :=
  ∀ (x : Crossing) (p : W), O.ext (w k) (x.digest O) p = w 1 → Settled O n ms x

/-! ### Maps that wait

An offer that rewrites a committed state is taken without anyone who could apply it. Its map waits behind those
that wait already, and the cell goes on as it is until a step settles them all. -/

/-- `Migrates`, for maps that wait. -/
def MigratesThrough (O : Oracle) (old new : Impl) (ms : List (List Tm)) : Prop :=
  ∀ s : List W, s.length = old.width → holds O old.inv s →
    (through O ms s).length = new.width ∧ holds O new.inv (through O ms s) ∧
      look O new.view (through O ms s) = look O old.view s

theorem through_append (O : Oracle) : ∀ (ms ns : List (List Tm)) (s : List W),
    through O (ms ++ ns) s = through O ns (through O ms s)
  | [], _, _ => rfl
  | m :: ms, ns, s => through_append O ms ns (look O m s)

theorem nothing_waits (O : Oracle) (im : Impl) : MigratesThrough O im im [] := fun _ l h => ⟨l, h, rfl⟩

/-- One more map behind those that wait. -/
theorem lazy_migration_compose {O : Oracle} {a b c : Impl} {ms : List (List Tm)} {m : List Tm}
    (h : MigratesThrough O a b ms) (k : Migrates O b c m) : MigratesThrough O a c (ms ++ [m]) := fun s l i => by
  obtain ⟨l', i', v⟩ := h s l i
  obtain ⟨l'', i'', v'⟩ := k _ l' i'
  rw [through_append]
  exact ⟨l'', i'', v'.trans v⟩

/-- And they are all undone in the other order: nothing is forgotten on the way. -/
theorem lazy_undo_compose {O : Oracle} {a b : Impl} {ms bs : List (List Tm)} {m back : List Tm}
    (h : MigratesThrough O a b ms) (u : ∀ s, s.length = a.width → holds O a.inv s → through O bs (through O ms s) = s)
    (k : Undoes O b m back) (s : List W) (l : s.length = a.width) (i : holds O a.inv s) :
    through O (back :: bs) (through O (ms ++ [m]) s) = s := by
  obtain ⟨l', i', -⟩ := h s l i
  rw [through_append]
  show through O bs (look O back (look O m (through O ms s))) = s
  rw [k _ l' i', u s l i]

theorem upto_length {α : Type} (f : Nat → α) : ∀ n, (upto f n).length = n
  | 0 => rfl
  | n + 1 => by rw [upto, List.length_append, upto_length f n]; rfl

/-- **Two optimizations in a row** leave the holder what each does: of a transcript that `a` accepts, the two
programs one after the other make one that `c` accepts, whatever challenges `b` would have drawn between them. -/
theorem optimizes_compose {O : Oracle} {ports : List Kind} {a b c : Impl} {p q : Rewrite}
    (h : ParetoOptimizes O ports a b p) (k : ParetoOptimizes O ports b c q) {s s' : List W} {t t₁ t₂ : Step}
    (l : s.length = a.width) (l' : s'.length = a.width) (i : holds O a.inv s) (i' : holds O a.inv s')
    (f : Formed ports a t) (f₁ : Formed ports b t₁) (f₂ : Formed ports c t₂)
    (x : Alike O ports a b p.map s s' t t₁) (y : Alike O ports b c q.map (look O p.map s) (look O p.map s') t₁ t₂)
    {ms : List (List W)} {cs cs₁ cs₂ : List W} (n : ms.length = a.rounds + 1) (n' : cs.length = a.rounds)
    (acc : a.accepts O t ms cs) (n₁ : cs₁.length = b.rounds) (n₂ : cs₂.length = c.rounds) :
    c.accepts O t₂ (q.wit.run O b t₁ (p.wit.run O a t ms cs cs₁) cs₁ cs₂) cs₂ := by
  obtain ⟨-, ⟨m, -⟩, -, ⟨z, w⟩, -⟩ := h
  obtain ⟨-, -, -, ⟨-, w'⟩, -⟩ := k
  have o := m s l i
  exact w' _ _ t₁ t₂ o.1 (m s' l' i').1 o.2.1 f₁ f₂ y _ _ ((upto_length ..).trans z) n₁
    (w s s' t t₁ l l' i f f₁ x ms cs n n' acc cs₁ n₁) cs₂ n₂

/-- **A step that settles.** The maps that waited were settled from the root `x.pre` to the root the step starts
from, and `new` accepted the step. Where that root in between has one opening, the floor holds from the state
under the old root, read as the old implementation reads it, to the state after, read as the new one does. -/
theorem skew_committed_step_sound {O : Oracle} {ports : List Kind} {old new : Impl} {ms : List (List Tm)} {x : Crossing}
    {t : Step} (h : MigratesThrough O old new ms) (st : Settled O old.width ms x) (c : new.store = .committed)
    (at_ : t.pre = [x.post]) (k : Kept O ports new t)
    (one : ∀ r u r' u', Opens O new.width x.post r u → Opens O new.width x.post r' u' → u = u') :
    ∃ r s s', Opens O old.width x.pre r s ∧ Shows O new t.post s' ∧ (holds O old.inv s →
      (∀ (i : Nat) (k : Kind), entry ports i = some k → FloorAt O ports t (digest O new.store t) i
        (get (look O old.view s) i) (get (look O new.view s') i) k) ∧ holds O new.inv s') := by
  obtain ⟨r, s, e, p⟩ := st
  obtain ⟨u, s', ⟨l, hu⟩, hs', k⟩ := k
  rw [c] at hu
  obtain ⟨r', hu⟩ := hu
  rw [at_] at hu
  refine ⟨r, s, s', e, hs', fun i => ?_⟩
  obtain ⟨l', i', v⟩ := h s e.1 i
  cases one _ _ _ _ ⟨l, List.head_eq_of_cons_eq hu⟩ ⟨l', p⟩
  have := k i'
  refine ⟨fun j k hk => ?_, this.2⟩
  rw [← v]
  exact this.1 j k hk

/-- A checker for the maps is one for a change that the owner signs. -/
theorem migratesBy_of_settles {O : Oracle} {old new : Impl} {ms : List (List Tm)} {v : Checker}
    (c : old.store = .committed ∧ new.store = .committed) (h : MigratesThrough O old new ms)
    (k : Settles O old.width ms v) (total : ∀ s : List W, s.length = old.width → (through O ms s).length = new.width) :
    MigratesBy O old new v := by
  refine ⟨c, fun x => ?_⟩
  have p : Settled O old.width ms x → Passed O old new x := fun ⟨r, s, e, p⟩ =>
    ⟨r, s, r, through O ms s, e, ⟨total s e.1, p⟩, fun i => (h s e.1 i).2⟩
  have up : ∀ (n : Nat) (ys : List (List W)) (cs : List W), Sound (v.accepts O x) v.bound (Settled O old.width ms x) n ys cs →
      Sound (v.accepts O x) v.bound (Passed O old new x) n ys cs := by
    intro n
    induction n with
    | zero => exact fun _ _ h m a => p (h m a)
    | succ n ih => exact fun _ _ h m f ne => (h m f ne).imp fun i h => ⟨h.1, ih _ _ h.2⟩
  exact up _ _ _ (k x)

/-! ## Steps of several cells at once -/

/-- A cell and the port at which it holds one asset. -/
structure Member where
  ports : List Kind
  view : List Tm
  port : Nat

/-- A step a member took, between the states it is about. -/
structure Move where
  step : Step
  digest : W
  before : List W
  after : List W

def allAsset : List Member → Bool
  | [] => true
  | m :: g => (match entry m.ports m.port with
    | some .asset => true
    | _ => false) && allAsset g

/-- Each member of the group takes a step within its floor. -/
def Moves (O : Oracle) : List Member → List Move → Prop
  | [], [] => True
  | m :: g, v :: vs => Floor O m.ports m.view v.step v.digest v.before v.after ∧ Moves O g vs
  | _, _ => False

def total (f : Member → Move → W) : List Member → List Move → Nat
  | m :: g, v :: vs => (f m v).toNat + total f g vs
  | _, _ => 0

/-- **Transport**: whatever runs the cells and however each writes its state, if what goes in equals
what goes out over the group, the group holds what it held. -/
def Carries (g : List Member) : Prop :=
  ∀ (O : Oracle) (vs : List Move), Moves O g vs →
    total (fun m v => get v.step.inn m.port) g vs = total (fun m v => get v.step.out m.port) g vs →
    total (fun m v => get (look O m.view v.before) m.port) g vs =
      total (fun m v => get (look O m.view v.after) m.port) g vs

theorem moved (O : Oracle) : ∀ (g : List Member) (vs : List Move), allAsset g = true → Moves O g vs →
    total (fun m v => get (look O m.view v.before) m.port) g vs + total (fun m v => get v.step.inn m.port) g vs =
      total (fun m v => get (look O m.view v.after) m.port) g vs + total (fun m v => get v.step.out m.port) g vs
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim
  | m :: g, v :: vs, a, h => by
    have ih := moved O g vs (by simp only [allAsset, Bool.and_eq_true] at a; exact a.2) h.2
    have here : entry m.ports m.port = some Kind.asset := by
      simp only [allAsset, Bool.and_eq_true] at a
      have a := a.1
      split at a
      · assumption
      · cases a
    have f := h.1 m.port .asset here
    simp only [FloorAt] at f
    simp only [total]
    omega

theorem carry (g : List Member) (a : allAsset g = true) : Carries g := fun O vs h e => by
  have := moved O g vs a h
  omega

/-- A committed root says which state it is as far as it has one opening: then the step's floor is about
the state the holder has. -/
theorem kept_of_binding {O : Oracle} {ports : List Kind} {im : Impl} {t : Step} (k : Kept O ports im t)
    {s : List W} (one : ∀ u, Shows O im t.pre u → u = s) (inv : holds O im.inv s) :
    ∃ s', Shows O im t.post s' ∧ Floor O ports im.view t (digest O im.store t) s s' ∧ holds O im.inv s' := by
  obtain ⟨u, s', h, h', k⟩ := k
  cases one u h
  exact ⟨s', h', k inv⟩

end Pq
