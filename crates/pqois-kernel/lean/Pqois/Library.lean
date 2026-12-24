import Pqois.Machine
import Pqois.Code
/-!
# A library of certified verifiers

Four ports: money, two goods, and a key. A `wallet`'s key guards its assets. A `hall`'s does not, since a
hall pays out what a batch says.
-/
set_option autoImplicit false

namespace Pq

def walletSpec : Spec := ⟨[.asset, .asset, .asset, .guard], .keyed⟩
def hallSpec : Spec := ⟨[.asset, .asset, .asset, .action], .free⟩

/-! ## Balances and keys

`p` and `q` say where a program finds the words of the state before and after. -/

def innAt (i : Tm) : Tm := .rd .inn i
def outAt (i : Tm) : Tm := .rd .out i

/-- At each of the first `n` ports: words of 64 bits, and what was there and came in is there or went out. -/
def conserve (n : Nat) (p q : Tm → Tm) : Stm :=
  .loop n 0 <|
    .seq (.check (small (q (.reg 0)))) <|
    .seq (.check (small (innAt (.reg 0)))) <|
    .seq (.check (small (outAt (.reg 0)))) <|
    .check (eq (add (p (.reg 0)) (innAt (.reg 0))) (add (q (.reg 0)) (outAt (.reg 0))))

def isZero (a : Tm) : Tm := eq a (.lit 0)
def three (f : Tm → Tm) : Tm := both (f (.lit 0)) (both (f (.lit 1)) (f (.lit 2)))

/-- No asset leaves and the key at state word `k` stays, or the key signed. -/
def guarded (p q : Tm → Tm) (k : Nat) : Stm :=
  .cond (both (three fun i => isZero (outAt i)) (eq (q (.lit k)) (p (.lit k)))) .skip (signed 0 (p (.lit k)))
/-- The key stays, or it signed. -/
def keyed (p q : Tm → Tm) (k : Nat) : Stm :=
  .cond (eq (q (.lit k)) (p (.lit k))) .skip (signed 0 (p (.lit k)))

section
variable {O : Oracle} {e : Env} {ρ ρ' : Regs}

/-- `p` finds the first `n` words of `s`. -/
def Reads (O : Oracle) (e : Env) (p : Tm → Tm) (s : List W) (n : Nat) : Prop :=
  ∀ ρ i, (val O e ρ i).toNat < n → val O e ρ (p i) = get s (val O e ρ i).toNat

theorem Reads.lit {p : Tm → Tm} {s : List W} {n k : Nat} (r : Reads O e p s n) (h : k < n) (small : n ≤ 2 ^ 64) :
    ∀ ρ, val O e ρ (p (.lit k)) = get s k := fun ρ => by
  have a : (val O e ρ (.lit k)).toNat = k := w_small (by omega)
  have := r ρ (.lit k) (by rw [a]; exact h)
  rwa [a] at this

/-- What `conserve` checks of port `i`. -/
def Conserved (e : Env) (s s' : List W) (i : Nat) : Prop :=
  (get s' i).toNat < 2 ^ 64 ∧ (get (e.tape .inn) i).toNat < 2 ^ 64 ∧ (get (e.tape .out) i).toNat < 2 ^ 64 ∧
    Op.on .add .full (get s i) (get (e.tape .inn) i) = Op.on .add .full (get s' i) (get (e.tape .out) i)

theorem conserve_round {n m : Nat} {p q : Tm → Tm} {s s' : List W} (hp : Reads O e p s m) (hq : Reads O e q s' m)
    (hn : n ≤ m) (small : m ≤ 2 ^ 64) {i : Nat} (hi : i < n) (σ σ' : Regs) :
    exec O e (.seq (.check (Pq.small (q (.reg 0)))) <| .seq (.check (Pq.small (innAt (.reg 0)))) <|
      .seq (.check (Pq.small (outAt (.reg 0)))) <|
      .check (eq (add (p (.reg 0)) (innAt (.reg 0))) (add (q (.reg 0)) (outAt (.reg 0))))) (put σ 0 (w i)) = some σ' ↔
    Conserved e s s' i ∧ put σ 0 (w i) = σ' := by
  have at0 : (val O e (put σ 0 (w i)) (.reg 0)).toNat = i := by
    simp only [val, put_same]
    exact w_small (by omega)
  have hp := hp (put σ 0 (w i)) (.reg 0) (by rw [at0]; omega)
  have hq := hq (put σ 0 (w i)) (.reg 0) (by rw [at0]; omega)
  rw [at0] at hp hq
  have hi : val O e (put σ 0 (w i)) (innAt (.reg 0)) = get (e.tape .inn) i := by
    rw [innAt, val, at0]
  have ho : val O e (put σ 0 (w i)) (outAt (.reg 0)) = get (e.tape .out) i := by
    rw [outAt, val, at0]
  constructor
  · intro h
    obtain ⟨_, a', h⟩ := exec_seq.mp h
    obtain ⟨a, rfl⟩ := check_small.mp a'
    obtain ⟨_, b', h⟩ := exec_seq.mp h
    obtain ⟨b, rfl⟩ := check_small.mp b'
    obtain ⟨_, c', h⟩ := exec_seq.mp h
    obtain ⟨c, rfl⟩ := check_small.mp c'
    obtain ⟨d, h⟩ := check_eq.mp h
    simp only [add, val.eq_7, hp, hq, hi, ho] at a b c d
    exact ⟨⟨a, b, c, d⟩, h⟩
  · rintro ⟨⟨a, b, c, d⟩, h⟩
    refine exec_seq.mpr ⟨_, check_small.mpr ⟨by rw [hq]; exact a, rfl⟩, exec_seq.mpr ⟨_, check_small.mpr ⟨by rw [hi]; exact b, rfl⟩,
      exec_seq.mpr ⟨_, check_small.mpr ⟨by rw [ho]; exact c, rfl⟩, check_eq.mpr ⟨?_, h⟩⟩⟩⟩
    simp only [add, val.eq_7, hp, hq, hi, ho]
    exact d

theorem conserve_iff {n m : Nat} {p q : Tm → Tm} {s s' : List W} (hp : Reads O e p s m) (hq : Reads O e q s' m)
    (hn : n ≤ m) (small : m ≤ 2 ^ 64) :
    (∃ ρ', exec O e (conserve n p q) ρ = some ρ') ↔ ∀ i, i < n → Conserved e s s' i := by
  constructor
  · rintro ⟨ρ', h⟩
    exact iter_all _ h fun i σ σ' hi h => ((conserve_round hp hq hn small hi σ σ').mp h).1
  · intro h
    obtain ⟨ρ', h, -⟩ := iter_runs (fun _ _ => True) (n := n) (ρ := ρ) trivial fun i σ hi _ =>
      ⟨_, (conserve_round hp hq hn small hi σ _).mpr ⟨h i hi, rfl⟩, trivial⟩
    exact ⟨ρ', h⟩

theorem val_zero {a : Tm} : val O e ρ (isZero a) = bit (val O e ρ a = 0#256) := val_eq ..
theorem val_both {a b : Tm} {p q : Prop} [Decidable p] [Decidable q] (ha : val O e ρ a = bit p)
    (hb : val O e ρ b = bit q) : val O e ρ (both a b) = bit (p ∧ q) := by
  rw [both, val, ha, hb, and_bit]

theorem val_noneOut : val O e ρ (three fun i => isZero (outAt i)) = bit (get (e.tape .out) 0 = 0#256 ∧
    get (e.tape .out) 1 = 0#256 ∧ get (e.tape .out) 2 = 0#256) :=
  val_both val_zero (val_both val_zero val_zero)

/-- The key at state word `k` signed the step. -/
def Signed (O : Oracle) (e : Env) (s : List W) (k : Nat) : Prop :=
  keyOf O (get (e.tape .ctx) 1) (get (e.tape .ctx) 5) (e.tape .auth) 0 = get s k

theorem cond_skip {c : Tm} {p : Prop} [Decidable p] {b : Stm} (h : val O e ρ c = bit p) :
    (∃ ρ', exec O e (.cond c .skip b) ρ = some ρ') ↔ p ∨ ∃ ρ', exec O e b ρ = some ρ' := by
  by_cases hp : p
  · rw [exec_yes (by rw [h, Ne, bit_zero]; exact not_not_intro hp)]
    exact ⟨fun _ => .inl hp, fun _ => ⟨ρ, rfl⟩⟩
  · rw [exec_no (by rw [h, bit_zero]; exact hp)]
    exact ⟨.inr, fun h => h.resolve_left hp⟩

theorem keyed_iff {p q : Tm → Tm} {s s' : List W} {n k : Nat} (hp : Reads O e p s n) (hq : Reads O e q s' n)
    (hk : k < n) (small : n ≤ 2 ^ 64) :
    (∃ ρ', exec O e (keyed p q k) ρ = some ρ') ↔ get s' k = get s k ∨ Signed O e s k := by
  have a := hp.lit hk small
  have b := hq.lit hk small
  rw [keyed, cond_skip (val_eq ..), signed_iff (o := 0) (by decide) a, a, b]
  rfl

theorem guarded_iff {p q : Tm → Tm} {s s' : List W} {n k : Nat} (hp : Reads O e p s n) (hq : Reads O e q s' n)
    (hk : k < n) (small : n ≤ 2 ^ 64) :
    (∃ ρ', exec O e (guarded p q k) ρ = some ρ') ↔ ((get (e.tape .out) 0 = 0#256 ∧ get (e.tape .out) 1 = 0#256 ∧
      get (e.tape .out) 2 = 0#256) ∧ get s' k = get s k) ∨ Signed O e s k := by
  have a := hp.lit hk small
  have b := hq.lit hk small
  rw [guarded, cond_skip (val_both val_noneOut (val_eq ..)), signed_iff (o := 0) (by decide) a, a, b]
  rfl

theorem seq_iff {a b : Stm} {P Q : Prop} (ha : ∀ ρ, (∃ ρ', exec O e a ρ = some ρ') ↔ P)
    (hb : ∀ ρ, (∃ ρ', exec O e b ρ = some ρ') ↔ Q) (ρ : Regs) : (∃ ρ', exec O e (.seq a b) ρ = some ρ') ↔ P ∧ Q := by
  constructor
  · rintro ⟨ρ', h⟩
    obtain ⟨σ, h, h'⟩ := exec_seq.mp h
    exact ⟨(ha ρ).mp ⟨σ, h⟩, (hb σ).mp ⟨ρ', h'⟩⟩
  · rintro ⟨h, h'⟩
    obtain ⟨σ, h⟩ := (ha ρ).mpr h
    obtain ⟨ρ', h'⟩ := (hb σ).mpr h'
    exact ⟨ρ', exec_seq.mpr ⟨σ, h, h'⟩⟩

end

/-! ## The ledger rule on a state of three balances and a key -/

def ledger (p q : Tm → Tm) : Stm := .seq (conserve 3 p q) (guarded p q 3)

def plainView : List Tm := [.rd .pre (.lit 0), .rd .pre (.lit 1), .rd .pre (.lit 2), .rd .pre (.lit 3)]
def plainInv : Tm := three fun i => small (.rd .pre i)

/-- What `ledger` checks. -/
def Ledger (O : Oracle) (e : Env) (s s' : List W) : Prop :=
  (∀ i, i < 3 → Conserved e s s' i) ∧ (((get (e.tape .out) 0 = 0#256 ∧ get (e.tape .out) 1 = 0#256 ∧
    get (e.tape .out) 2 = 0#256) ∧ get s' 3 = get s 3) ∨ Signed O e s 3)

theorem ledger_iff {O : Oracle} {e : Env} {p q : Tm → Tm} {s s' : List W} (hp : Reads O e p s 4)
    (hq : Reads O e q s' 4) (ρ : Regs) : (∃ ρ', exec O e (ledger p q) ρ = some ρ') ↔ Ledger O e s s' :=
  seq_iff (fun _ => conserve_iff hp hq (by decide) (by decide)) (fun _ => guarded_iff hp hq (by decide) (by decide)) ρ

theorem look_plain (O : Oracle) (s : List W) : look O plainView s = [get s 0, get s 1, get s 2, get s 3] := rfl

/-- The first three words are of 64 bits. -/
def Small3 (s : List W) : Prop := (get s 0).toNat < 2 ^ 64 ∧ (get s 1).toNat < 2 ^ 64 ∧ (get s 2).toNat < 2 ^ 64

theorem holds_plain {O : Oracle} {s : List W} : holds O plainInv s ↔ Small3 s := by
  rw [holds, plainInv, three, val_both (val_small _) (val_both (val_small _) (val_small _)), Ne, bit_zero, Decidable.not_not]
  rfl

theorem conserved_nat {e : Env} {s s' : List W} {i : Nat} (h : Conserved e s s' i) (small : (get s i).toNat < 2 ^ 64) :
    (get s i).toNat + (get (e.tape .inn) i).toNat = (get s' i).toNat + (get (e.tape .out) i).toNat := by
  obtain ⟨a, b, c, d⟩ := h
  have d := congrArg BitVec.toNat d
  rw [add_nat, add_nat] at d
  omega

/-- A statement about each port, by the four. -/
theorem ports_iff {k : Kind} {P : Nat → Kind → Prop} (h0 : P 0 .asset) (h1 : P 1 .asset) (h2 : P 2 .asset) (h3 : P 3 k) :
    ∀ (i : Nat) (k' : Kind), entry [Kind.asset, .asset, .asset, k] i = some k' → P i k'
  | 0, _, h => by cases h; exact h0
  | 1, _, h => by cases h; exact h1
  | 2, _, h => by cases h; exact h2
  | 3, _, h => by cases h; exact h3
  | _ + 4, _, h => by cases h

theorem noneOut_of {k : Kind} {out : List W} (h : get out 0 = 0#256 ∧ get out 1 = 0#256 ∧ get out 2 = 0#256)
    (hk : k ≠ .asset) : NoneOut [.asset, .asset, .asset, k] out := fun i e =>
  ports_iff (P := fun i k => k = .asset → get out i = 0#256) (fun _ => h.1) (fun _ => h.2.1) (fun _ => h.2.2)
    (fun e => absurd e hk) i _ e rfl

theorem ledger_keeps {O : Oracle} {t : Step} {im : Impl} {ms : List (List W)} {cs s s' : List W}
    (h : Ledger O (im.env O t ms cs) s s') (small : Small3 s) :
    Floor O walletSpec.ports plainView t (digest O im.store t) s s' ∧ Small3 s' :=
  ⟨ports_iff (conserved_nat (h.1 0 (by decide)) small.1) (conserved_nat (h.1 1 (by decide)) small.2.1)
      (conserved_nat (h.1 2 (by decide)) small.2.2)
      (h.2.imp (fun h => ⟨noneOut_of h.1 nofun, h.2⟩) id),
    (h.1 0 (by decide)).1, (h.1 1 (by decide)).1, (h.1 2 (by decide)).1⟩

/-- The state after everything left. -/
def gone (k : W) : List W := [0#256, 0#256, 0#256, k]

theorem add_zero (a : W) : Op.on .add .full a 0#256 = a := by
  apply BitVec.eq_of_toNat_eq
  rw [add_nat]
  exact Nat.mod_eq_of_lt a.isLt
theorem zero_add (a : W) : Op.on .add .full 0#256 a = a := by
  apply BitVec.eq_of_toNat_eq
  rw [add_nat]
  show (0 + a.toNat) % _ = _
  rw [Nat.zero_add]
  exact Nat.mod_eq_of_lt a.isLt

theorem conserved_leaving {e : Env} {s s' : List W} {i : Nat} (small : (get s i).toNat < 2 ^ 64)
    (inn : get (e.tape .inn) i = 0#256) (out : get (e.tape .out) i = get s i) (left : get s' i = 0#256) :
    Conserved e s s' i := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [left]; decide
  · rw [inn]; decide
  · rw [out]; exact small
  · rw [inn, out, left, add_zero, zero_add]

/-- What `owned` checks. -/
def Owned (O : Oracle) (e : Env) (s s' : List W) : Prop := (∀ i, i < 3 → Conserved e s s' i) ∧ Signed O e s 3

theorem Owned.ledger {O : Oracle} {e : Env} {s s' : List W} (h : Owned O e s s') : Ledger O e s s' := ⟨h.1, .inr h.2⟩

theorem owned_leaves {O : Oracle} {t : Step} {im : Impl} {ms : List (List W)} {cs s : List W} {k : W}
    (small : Small3 s) (h : Leaving O walletSpec.ports plainView s t)
    (a : AllSign O walletSpec.ports im.store plainView s t) : Owned O (im.env O t ms cs) s (gone k) :=
  ⟨fun
    | 0, _ => conserved_leaving small.1 (h 0 _ rfl).1 (h 0 _ rfl).2 rfl
    | 1, _ => conserved_leaving small.2.1 (h 1 _ rfl).1 (h 1 _ rfl).2 rfl
    | 2, _ => conserved_leaving small.2.2 (h 2 _ rfl).1 (h 2 _ rfl).2 rfl
    | _ + 3, l => absurd l (by omega),
    a 3 _ rfl rfl⟩

theorem gone_left (O : Oracle) (s next : List W) : Left O walletSpec plainView s (gone (get next 3)) next :=
  ports_iff rfl rfl rfl rfl

/-! ### `clear`: the ledger rule on the state itself -/

def clear : Impl where
  vk := []
  store := .opened
  width := 4
  rounds := 0
  bound := 0
  check := ledger (.rd .pre) (.rd .post)
  view := plainView
  inv := plainInv

theorem reads_pre {O : Oracle} {e : Env} {n : Nat} : Reads O e (.rd .pre) (e.tape .pre) n := fun _ _ _ => rfl
theorem reads_post {O : Oracle} {e : Env} {n : Nat} : Reads O e (.rd .post) (e.tape .post) n := fun _ _ _ => rfl

theorem clear_keeps {O : Oracle} {im : Impl} {t : Step} {ms : List (List W)} {cs : List W} {ρ : Regs}
    (F : Formed walletSpec.ports clear t) (o : im.store = .opened)
    (h : ∃ ρ', exec O (im.env O t ms cs) (ledger (.rd .pre) (.rd .post)) ρ = some ρ') : Kept O walletSpec.ports clear t := by
  have h := (ledger_iff reads_pre reads_post ρ).mp h
  refine ⟨t.pre, t.post, ⟨F.1, rfl⟩, ⟨F.2.1, rfl⟩, fun inv => ?_⟩
  have := ledger_keeps h (holds_plain.mp inv)
  rw [o] at this
  exact ⟨this.1, holds_plain.mpr this.2⟩

theorem clear_admitted (O : Oracle) : Admits O walletSpec clear :=
  ⟨rfl, fun _ F _ h => clear_keeps F rfl h, fun s next _ inv => by
    refine ⟨gone (get next 3), rfl, gone_left O s next, fun t _ hs hs' l a => ⟨[], by decide, ?_⟩⟩
    have : Ledger O (clear.env O t [[]] []) t.pre t.post := by
      rw [show t.pre = s from hs.2, show t.post = _ from hs'.2]
      exact (owned_leaves (holds_plain.mp inv) l a).ledger
    exact (ledger_iff reads_pre reads_post _).mpr this⟩

/-! ### `sealed`: the ledger rule under a commitment

The chain keeps a root. The prover's message holds an unused word, the blinding word and the four words of
the state before, and the same of the state after. The key signs every step, also one that only takes in:
otherwise whoever has seen the state could commit it under a word that its holder does not know. -/

def owned (p q : Tm → Tm) : Stm := .seq (conserve 3 p q) (signed 0 (p (.lit 3)))

theorem owned_iff {O : Oracle} {e : Env} {p q : Tm → Tm} {s s' : List W} (hp : Reads O e p s 4)
    (hq : Reads O e q s' 4) (ρ : Regs) : (∃ ρ', exec O e (owned p q) ρ = some ρ') ↔ Owned O e s s' :=
  seq_iff (fun _ => conserve_iff hp hq (by decide) (by decide))
    (fun _ => signed_iff (o := 0) (by decide) (hp.lit (by decide) (by decide))) ρ

def sealedPre (i : Tm) : Tm := .msg (.lit 0) (add (.lit 2) i)
def sealedPost (i : Tm) : Tm := .msg (.lit 0) (add (.lit 7) i)

/-- The word `root` commits to the four words `p` finds, under word `r` of the message. -/
def opens (r : Nat) (p : Tm → Tm) (root : Tm) : Stm :=
  .seq (hashes (.msg (.lit 0) (.lit r)) 4 p) (.check (eq (.reg 3) root))

def sealedCheck : Stm :=
  .seq (opens 1 sealedPre (.rd .pre (.lit 0))) <|
  .seq (opens 6 sealedPost (.rd .post (.lit 0))) (owned sealedPre sealedPost)

def «sealed» : Impl where
  vk := []
  store := .committed
  width := 4
  rounds := 0
  bound := 0
  check := sealedCheck
  view := plainView
  inv := plainInv

def words4 (m : List W) (i : Nat) : List W := [get m i, get m (i + 1), get m (i + 2), get m (i + 3)]

theorem reads_message {O : Oracle} {e : Env} {m : List W} (hm : e.msgs = [m]) (k : Nat) (hk : k < 100) :
    Reads O e (fun i => .msg (.lit 0) (add (.lit k) i)) (words4 m k) 4 := by
  intro ρ i h
  generalize hi : (val O e ρ i).toNat = n at h
  have : val O e ρ (.msg (.lit 0) (add (.lit k) i)) = get m (k + n) := by
    simp only [val, add, add_nat, hm, hi, w_small (show k < 2 ^ 256 by omega)]
    rw [Nat.mod_eq_of_lt (by omega)]
    rfl
  simp only [this]
  match n, h with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl

theorem opens_iff {O : Oracle} {e : Env} {m : List W} (hm : e.msgs = [m]) (r k : Nat) (hr : r < 100) (hk : k < 100)
    {root : Tm} {c : W} (hc : ∀ ρ, val O e ρ root = c) (ρ : Regs) :
    (∃ ρ', exec O e (opens r (fun i => .msg (.lit 0) (add (.lit k) i)) root) ρ = some ρ') ↔
      absorb O (get m r) (words4 m k) = c := by
  have hv : val O e ρ (.msg (.lit 0) (.lit r)) = get m r := by
    simp only [val, hm, w_small (show r < 2 ^ 256 by omega)]
    rfl
  obtain ⟨σ, h, s⟩ := hashes_run (O := O) (e := e) (ρ := ρ) (r := .msg (.lit 0) (.lit r)) (l := words4 m k)
    (f := fun i => .msg (.lit 0) (add (.lit k) i)) (n := 4) rfl (by decide) fun ρ h => reads_message (O := O) hm k hk ρ (.reg 0) h
  rw [hv] at s
  rw [← s]
  constructor
  · rintro ⟨ρ', h'⟩
    obtain ⟨τ, a, b⟩ := exec_seq.mp h'
    rw [h] at a
    cases a
    have := (check_eq.mp b).1
    rwa [hc] at this
  · intro h'
    exact ⟨σ, exec_seq.mpr ⟨σ, h, check_eq.mpr ⟨by rw [hc]; exact h', rfl⟩⟩⟩

theorem sealed_iff {O : Oracle} {im : Impl} {t : Step} {m cs : List W} (ρ : Regs) :
    (∃ ρ', exec O (im.env O t [m] cs) sealedCheck ρ = some ρ') ↔
      absorb O (get m 1) (words4 m 2) = get t.pre 0 ∧ absorb O (get m 6) (words4 m 7) = get t.post 0 ∧
        Owned O (im.env O t [m] cs) (words4 m 2) (words4 m 7) :=
  seq_iff (opens_iff rfl 1 2 (by decide) (by decide) fun _ => rfl)
    (seq_iff (opens_iff rfl 6 7 (by decide) (by decide) fun _ => rfl)
      (owned_iff (reads_message rfl 2 (by decide)) (reads_message rfl 7 (by decide)))) ρ

theorem single {l : List W} (h : l.length = 1) : l = [get l 0] := by
  match l, h with
  | [_], _ => rfl
theorem four {l : List W} (h : l.length = 4) : l = [get l 0, get l 1, get l 2, get l 3] := by
  match l, h with
  | [_, _, _, _], _ => rfl

theorem sealed_keeps {O : Oracle} {im : Impl} {t : Step} {m cs : List W} {ρ : Regs}
    (F : Formed walletSpec.ports «sealed» t) (o : im.store = .committed)
    (h : ∃ ρ', exec O (im.env O t [m] cs) sealedCheck ρ = some ρ') : Kept O walletSpec.ports «sealed» t := by
  obtain ⟨a, b, h⟩ := (sealed_iff ρ).mp h
  refine ⟨words4 m 2, words4 m 7, ⟨rfl, get m 1, ?_⟩, ⟨rfl, get m 6, ?_⟩, fun inv => ?_⟩
  · rw [a]
    exact single F.1
  · rw [b]
    exact single F.2.1
  · have := ledger_keeps h.ledger (holds_plain.mp inv)
    rw [o] at this
    exact ⟨this.1, holds_plain.mpr this.2⟩

/-- The message that shows both states. -/
def showing (r r' : W) (s s' : List W) : List W :=
  [0#256, r, get s 0, get s 1, get s 2, get s 3, r', get s' 0, get s' 1, get s' 2, get s' 3]

theorem sealed_leaves {O : Oracle} {im : Impl} {t : Step} {s next : List W} (o : im.store = .committed)
    (hl : s.length = 4) (inv : holds O plainInv s) (hs : Shows O «sealed» t.pre s)
    (hs' : Shows O «sealed» t.post (gone (get next 3))) (l : Leaving O walletSpec.ports plainView s t)
    (a : AllSign O walletSpec.ports .committed plainView s t) (ρ : Regs) :
    ∃ m : List W, m.length = 11 ∧ get m 0 = 0#256 ∧ ∃ ρ', exec O (im.env O t [m] []) sealedCheck ρ = some ρ' := by
  obtain ⟨-, r, hr⟩ := hs
  obtain ⟨-, r', hr'⟩ := hs'
  refine ⟨showing r r' s (gone (get next 3)), rfl, rfl, (sealed_iff ρ).mpr ⟨?_, ?_, ?_⟩⟩
  · rw [hr]
    exact congrArg (absorb O r) (four hl).symm
  · rw [hr']
    rfl
  · have := owned_leaves (im := im) (ms := [showing r r' s (gone (get next 3))]) (cs := []) (k := get next 3)
      (holds_plain.mp inv) l (by rw [o]; exact a)
    rw [four hl] at this
    exact this

theorem sealed_admitted (O : Oracle) : Admits O walletSpec «sealed» :=
  ⟨rfl, fun _ F _ h => sealed_keeps F rfl h, fun s next hl inv => by
    refine ⟨gone (get next 3), rfl, gone_left O s next, fun t _ hs hs' l a => ?_⟩
    obtain ⟨m, hm, -, h⟩ := sealed_leaves (im := «sealed») rfl hl inv hs hs' l a fun _ => 0#256
    exact ⟨m, by rw [hm]; decide, h⟩⟩

/-! ### A verifier whose soundness is not a theorem here

A step is within the rule that `c` checks, or external verifier `k` accepts it: the first word of the
message says which, and is the proof. The statement is the step's digest with its signatures. -/

def orAsk (k : Nat) (c : Stm) : Stm :=
  .cond (.msg (.lit 0) (.lit 0))
    (.seq (hashes (ctxCell 5) 99 (.rd .auth)) (.check (eq (.ext k (.reg 3) (.msg (.lit 0) (.lit 0))) (.lit 1)))) c

theorem orAsk_keeps {O : Oracle} {k : Nat} {c : Stm} {im base : Impl} {t : Step} {ms : List (List W)} {cs : List W}
    (F : Formed walletSpec.ports base t) (o : im.store = base.store) (right : Right O k walletSpec.ports base)
    (keeps : (∃ ρ', exec O (im.env O t ms cs) c (fun _ => 0#256) = some ρ') → Kept O walletSpec.ports base t)
    (h : ∃ ρ', exec O (im.env O t ms cs) (orAsk k c) (fun _ => 0#256) = some ρ') : Kept O walletSpec.ports base t := by
  by_cases z : val O (im.env O t ms cs) (fun _ => 0#256) (.msg (.lit 0) (.lit 0)) = 0#256
  · rw [orAsk, exec_no z] at h
    exact keeps h
  · rw [orAsk, exec_yes z] at h
    obtain ⟨ρ', h⟩ := h
    obtain ⟨σ, a, b⟩ := exec_seq.mp h
    obtain ⟨σ', a', s⟩ := hashes_run (O := O) (e := im.env O t ms cs) (ρ := fun _ => 0#256) (r := ctxCell 5) (l := t.auth)
      (f := .rd .auth) (n := 99) F.2.2.2.2 (by decide) fun _ _ => rfl
    rw [a'] at a
    cases a
    have v := (check_eq.mp b).1
    refine right t F (val O (im.env O t ms cs) σ (.msg (.lit 0) (.lit 0))) (Eq.trans ?_ v)
    simp only [val]
    rw [s, ← o]
    rfl

theorem orAsk_exit {O : Oracle} {k : Nat} {c : Stm} {e : Env} {m : List W} (hm : e.msgs = [m]) (z : get m 0 = 0#256)
    (ρ : Regs) : exec O e (orAsk k c) ρ = exec O e c ρ :=
  exec_no (by
    simp only [val, hm]
    exact z)

def attested : Impl := { clear with check := orAsk 2 (ledger (.rd .pre) (.rd .post)) }
def shielded : Impl := { «sealed» with check := orAsk 3 sealedCheck }

/-- **Assumption**: external verifier 2 is right about steps on open states. -/
def Verifier2Right (O : Oracle) : Prop :=
  Right O (ctor_nf% 2) (ctor_nf% [.asset, .asset, .asset, .guard]) (ctor_nf% clear)
/-- **Assumption**: external verifier 3 is right about steps between commitments: it accepts only when there
are openings of both roots between which the floor holds. -/
def Verifier3Right (O : Oracle) : Prop :=
  Right O (ctor_nf% 3) (ctor_nf% [.asset, .asset, .asset, .guard]) (ctor_nf% «sealed»)

theorem attested_admitted (O : Oracle) (right : Verifier2Right O) : Admits O walletSpec attested :=
  ⟨rfl, fun t F m h => orAsk_keeps (im := attested) (base := clear) (t := t) (ms := [m]) (cs := []) F rfl right
      (fun h => clear_keeps F rfl h) h, fun s next _ inv => by
    refine ⟨gone (get next 3), rfl, gone_left O s next, fun t _ hs hs' l a => ⟨[], by decide, ?_⟩⟩
    have : Ledger O (attested.env O t [[]] []) t.pre t.post := by
      rw [show t.pre = s from hs.2, show t.post = _ from hs'.2]
      exact (owned_leaves (holds_plain.mp inv) l a).ledger
    obtain ⟨ρ', h⟩ := (ledger_iff reads_pre reads_post fun _ => 0#256).mpr this
    exact ⟨ρ', (orAsk_exit rfl rfl _).trans h⟩⟩

theorem shielded_admitted (O : Oracle) (right : Verifier3Right O) : Admits O walletSpec shielded :=
  ⟨rfl, fun t F m h => orAsk_keeps (im := shielded) (base := «sealed») (t := t) (ms := [m]) (cs := []) F rfl right
      (fun h => sealed_keeps F rfl h) h, fun s next hl inv => by
    refine ⟨gone (get next 3), rfl, gone_left O s next, fun t _ hs hs' l a => ?_⟩
    obtain ⟨m, hm, z, ρ', h⟩ := sealed_leaves (im := shielded) rfl hl inv hs hs' l a fun _ => 0#256
    exact ⟨m, by rw [hm]; decide, ρ', (orAsk_exit rfl z _).trans h⟩⟩

/-! ### `hall`: a clearing hall

A step conserves every asset, in the clear. Beside that it empties the hall, or carries a batch that
external verifier 1 accepts for exactly these flows. The floor does not rest on that verifier. -/

def flows : Tm :=
  .hash (.hash (.hash (innAt (.lit 0)) (outAt (.lit 0))) (.hash (innAt (.lit 1)) (outAt (.lit 1))))
    (.hash (innAt (.lit 2)) (outAt (.lit 2)))
def sweep : Tm := both (three fun i => isZero (innAt i)) (three fun i => isZero (.rd .post i))

def hall : Impl where
  vk := []
  store := .opened
  width := 4
  rounds := 0
  bound := 0
  check := .seq (conserve 3 (.rd .pre) (.rd .post)) <| .seq (keyed (.rd .pre) (.rd .post) 3) <|
    .cond sweep .skip (.check (eq (.ext 1 flows (.msg (.lit 0) (.lit 0))) (.lit 1)))
  view := plainView
  inv := plainInv

theorem hall_admitted (O : Oracle) : Admits O hallSpec hall := by
  refine ⟨rfl, fun t F m h => ?_, fun s next _ inv => ?_⟩
  · obtain ⟨ρ', h⟩ := h
    obtain ⟨σ, a, h⟩ := exec_seq.mp h
    obtain ⟨τ, b, -⟩ := exec_seq.mp h
    have a := (conserve_iff (m := 4) reads_pre reads_post (by decide) (by decide)).mp ⟨σ, a⟩
    have b := (keyed_iff (n := 4) reads_pre reads_post (by decide) (by decide)).mp ⟨τ, b⟩
    refine ⟨t.pre, t.post, ⟨F.1, rfl⟩, ⟨F.2.1, rfl⟩, fun inv => ?_⟩
    have small := holds_plain.mp inv
    exact ⟨ports_iff (conserved_nat (a 0 (by decide)) small.1) (conserved_nat (a 1 (by decide)) small.2.1)
      (conserved_nat (a 2 (by decide)) small.2.2) b,
      holds_plain.mpr ⟨(a 0 (by decide)).1, (a 1 (by decide)).1, (a 2 (by decide)).1⟩⟩
  · have small := holds_plain.mp inv
    refine ⟨gone (get s 3), rfl, ports_iff rfl rfl rfl rfl, fun t _ hs hs' l _ => ⟨[], by decide, ?_⟩⟩
    have hs : t.pre = s := hs.2
    have hs' : t.post = gone (get s 3) := hs'.2
    refine (seq_iff (P := True) (Q := True ∧ True) (fun ρ => ⟨fun _ => trivial, fun _ => ?_⟩)
      (seq_iff (P := True) (Q := True) (fun ρ => ⟨fun _ => trivial, fun _ => ?_⟩)
        (fun ρ => ⟨fun _ => trivial, fun _ => ?_⟩)) _).mpr ⟨trivial, trivial, trivial⟩
    · refine (conserve_iff (m := 4) reads_pre reads_post (by decide) (by decide)).mpr ?_
      show ∀ i, i < 3 → Conserved _ t.pre t.post i
      rw [hs, hs']
      exact fun
        | 0, _ => conserved_leaving small.1 (l 0 _ rfl).1 (l 0 _ rfl).2 rfl
        | 1, _ => conserved_leaving small.2.1 (l 1 _ rfl).1 (l 1 _ rfl).2 rfl
        | 2, _ => conserved_leaving small.2.2 (l 2 _ rfl).1 (l 2 _ rfl).2 rfl
        | _ + 3, l => absurd l (by omega)
    · refine (keyed_iff (n := 4) reads_pre reads_post (by decide) (by decide)).mpr (.inl ?_)
      show get t.post 3 = get t.pre 3
      rw [hs, hs']
      rfl
    · refine (cond_skip (val_both (val_both val_zero (val_both val_zero val_zero))
        (val_both val_zero (val_both val_zero val_zero)))).mpr (.inl ?_)
      show (get t.inn 0 = _ ∧ get t.inn 1 = _ ∧ get t.inn 2 = _) ∧ get t.post 0 = _ ∧ get t.post 1 = _ ∧ get t.post 2 = _
      rw [hs']
      exact ⟨⟨(l 0 _ rfl).1, (l 1 _ rfl).1, (l 2 _ rfl).1⟩, rfl, rfl, rfl⟩

end Pq
