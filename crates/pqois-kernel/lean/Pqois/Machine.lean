import Pqois
/-!
# Reasoning about register programs, and the programs verifiers share

`signed` checks a signature, `conserve` the balances of three assets, `opens` a commitment. Each comes with
what follows when it accepts, and with when it does.
-/
set_option autoImplicit false

namespace Pq

/-! ## Words -/

theorem w_nat (n : Nat) : (w n).toNat = n % 2 ^ 256 := BitVec.toNat_ofNat n 256
theorem w_small {n : Nat} (h : n < 2 ^ 256) : (w n).toNat = n := by rw [w_nat, Nat.mod_eq_of_lt h]
theorem w_toNat (a : W) : w a.toNat = a := by
  apply BitVec.eq_of_toNat_eq
  rw [w_small a.isLt]

/-- One if `p`, else zero. -/
def bit (p : Prop) [Decidable p] : W := if p then w 1 else 0#256

theorem one_ne : w 1 ≠ 0#256 := by decide
theorem bit_zero {p : Prop} [Decidable p] : bit p = 0#256 ↔ ¬p := by
  unfold bit
  split <;> simp [*, one_ne]
theorem bit_nat {p : Prop} [Decidable p] : (bit p).toNat = if p then 1 else 0 := by
  unfold bit
  split <;> rfl

theorem on_full (o : Op) (a b : W) : o.on .full a b = w (o.run (2 ^ 256) a.toNat b.toNat % 2 ^ 256) := by
  simp only [Op.on, Size.modulus, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt]

theorem on_nat (o : Op) (a b : W) : (o.on .full a b).toNat = o.run (2 ^ 256) a.toNat b.toNat % 2 ^ 256 := by
  rw [on_full, w_nat, Nat.mod_mod]

theorem add_nat (a b : W) : (Op.on .add .full a b).toNat = (a.toNat + b.toNat) % 2 ^ 256 := on_nat ..
theorem mul_nat (a b : W) : (Op.on .mul .full a b).toNat = (a.toNat * b.toNat) % 2 ^ 256 := on_nat ..
theorem sub_nat (a b : W) (h : b.toNat ≤ a.toNat) : (Op.on .sub .full a b).toNat = a.toNat - b.toNat := by
  rw [on_nat]
  have := a.isLt
  simp only [Op.run]
  omega
theorem and_nat (a b : W) : (Op.on .and .full a b).toNat = a.toNat &&& b.toNat := by
  rw [on_nat]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_left a.isLt)
theorem shr_nat (a b : W) : (Op.on .shr .full a b).toNat = a.toNat >>> b.toNat := by
  rw [on_nat]
  refine Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt ?_ a.isLt)
  simp only [Op.run, Nat.shiftRight_eq_div_pow]
  exact Nat.div_le_self ..

theorem lt_bit (a b : W) : Op.on .lt .full a b = bit (a.toNat < b.toNat) := by
  rw [on_full]
  simp only [Op.run, bit]
  split <;> rfl
theorem eq_bit (a b : W) : Op.on .eq .full a b = bit (a = b) := by
  rw [on_full]
  simp only [Op.run, bit, ← BitVec.toNat_inj]
  split <;> rfl
theorem and_bit {p q : Prop} [Decidable p] [Decidable q] : Op.on .and .full (bit p) (bit q) = bit (p ∧ q) := by
  apply BitVec.eq_of_toNat_eq
  rw [and_nat, bit_nat, bit_nat, bit_nat]
  by_cases p <;> by_cases q <;> simp [*]

/-! ## Programs -/

section
variable {O : Oracle} {e : Env} {ρ ρ' : Regs}

theorem put_same (r : Nat) (v : W) : put ρ r v r = v := by simp [put]
theorem put_other {r k : Nat} (v : W) (h : k ≠ r) : put ρ r v k = ρ k := by simp [put, h]

theorem exec_seq {a b : Stm} : exec O e (.seq a b) ρ = some ρ' ↔
    ∃ σ, exec O e a ρ = some σ ∧ exec O e b σ = some ρ' := by
  simp only [exec, Option.bind_eq_some_iff]
theorem exec_check {t : Tm} : exec O e (.check t) ρ = some ρ' ↔ val O e ρ t ≠ 0#256 ∧ ρ = ρ' := by
  simp only [exec]
  split <;> simp [*]
theorem exec_set {r : Nat} {t : Tm} : exec O e (.set r t) ρ = some ρ' ↔ put ρ r (val O e ρ t) = ρ' := by
  simp only [exec, Option.some.injEq]
theorem exec_skip : exec O e .skip ρ = some ρ' ↔ ρ = ρ' := by simp only [exec, Option.some.injEq]
theorem exec_yes {c : Tm} {a b : Stm} (h : val O e ρ c ≠ 0#256) : exec O e (.cond c a b) ρ = exec O e a ρ := by
  simp only [exec, h, ite_false]
theorem exec_no {c : Tm} {a b : Stm} (h : val O e ρ c = 0#256) : exec O e (.cond c a b) ρ = exec O e b ρ := by
  simp only [exec, h, ite_true]

/-- What each round of a loop leaves behind, a loop that accepted leaves behind. -/
theorem iter_keeps {f : Nat → Regs → Option Regs} (I : Nat → Regs → Prop) : ∀ {n : Nat} {ρ ρ' : Regs},
    iter f n ρ = some ρ' → I 0 ρ → (∀ i σ σ', i < n → I i σ → f i σ = some σ' → I (i + 1) σ') → I n ρ'
  | 0, _, _, h, h0, _ => by
    cases h
    exact h0
  | n + 1, _, _, h, h0, hs => by
    simp only [iter, Option.bind_eq_some_iff] at h
    obtain ⟨σ, h, l⟩ := h
    exact hs n σ _ (Nat.lt_succ_self n) (iter_keeps I h h0 fun i σ σ' hi => hs i σ σ' (Nat.lt_succ_of_lt hi)) l

/-- A loop none of whose rounds rejects accepts. -/
theorem iter_runs {f : Nat → Regs → Option Regs} (I : Nat → Regs → Prop) : ∀ {n : Nat} {ρ : Regs}, I 0 ρ →
    (∀ i σ, i < n → I i σ → ∃ σ', f i σ = some σ' ∧ I (i + 1) σ') → ∃ ρ', iter f n ρ = some ρ' ∧ I n ρ'
  | 0, ρ, h0, _ => ⟨ρ, rfl, h0⟩
  | n + 1, _, h0, hs => by
    obtain ⟨σ, h, hI⟩ := iter_runs I h0 fun i σ hi => hs i σ (Nat.lt_succ_of_lt hi)
    obtain ⟨σ', h', hI'⟩ := hs n σ (Nat.lt_succ_self n) hI
    exact ⟨σ', by simp only [iter, h, Option.bind_some, h'], hI'⟩

/-- What each round checks holds of every round. -/
theorem iter_all {f : Nat → Regs → Option Regs} (P : Nat → Prop) {n : Nat} (h : iter f n ρ = some ρ')
    (hs : ∀ i σ σ', i < n → f i σ = some σ' → P i) : ∀ i, i < n → P i :=
  iter_keeps (fun m _ => ∀ i, i < m → P i) h (fun _ h => absurd h (Nat.not_lt_zero _))
    fun i σ σ' hi hI h j hj => (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (hI j) fun e => e ▸ hs i σ σ' hi h

end

/-! ## Terms -/

def add (a b : Tm) : Tm := .op .add .full a b
def sub (a b : Tm) : Tm := .op .sub .full a b
def mul (a b : Tm) : Tm := .op .mul .full a b
def shr (a b : Tm) : Tm := .op .shr .full a b
def both (a b : Tm) : Tm := .op .and .full a b
def lt (a b : Tm) : Tm := .op .lt .full a b
def eq (a b : Tm) : Tm := .op .eq .full a b
def small (a : Tm) : Tm := lt a (.lit (2 ^ 64))

section
variable {O : Oracle} {e : Env} {ρ ρ' : Regs}

theorem val_eq (a b : Tm) : val O e ρ (eq a b) = bit (val O e ρ a = val O e ρ b) := eq_bit ..
theorem val_small (a : Tm) : val O e ρ (small a) = bit ((val O e ρ a).toNat < 2 ^ 64) := lt_bit ..

theorem check_eq {a b : Tm} : exec O e (.check (eq a b)) ρ = some ρ' ↔ val O e ρ a = val O e ρ b ∧ ρ = ρ' := by
  rw [exec_check, val_eq, Ne, bit_zero, Decidable.not_not]
theorem check_small {a : Tm} : exec O e (.check (small a)) ρ = some ρ' ↔ (val O e ρ a).toNat < 2 ^ 64 ∧ ρ = ρ' := by
  rw [exec_check, val_small, Ne, bit_zero, Decidable.not_not]

/-! ## Hashing a list -/

/-- Register 3 becomes the hash of `f 0, …, f (n - 1)` under `r`. -/
def hashes (r : Tm) (n : Nat) (f : Tm → Tm) : Stm :=
  .seq (.set 3 (.hash r (.lit n))) (.loop n 0 (.set 3 (.hash (.reg 3) (f (.reg 0)))))

theorem absorb_take (l : List W) (r : W) (n : Nat) (h : n < l.length) :
    (l.take (n + 1)).foldl O.hash r = O.hash ((l.take n).foldl O.hash r) (get l n) := by
  rw [List.take_add_one, List.getElem?_eq_getElem h]
  simp only [Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil, get, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h, Option.getD_some]

theorem hashes_run {r : Tm} {l : List W} {f : Tm → Tm} {n : Nat} (hl : l.length = n) (small : n < 2 ^ 256)
    (hf : ∀ ρ, (ρ 0).toNat < n → val O e ρ (f (.reg 0)) = get l (ρ 0).toNat) :
    ∃ ρ', exec O e (hashes r n f) ρ = some ρ' ∧ ρ' 3 = absorb O (val O e ρ r) l := by
  subst hl
  obtain ⟨ρ', h, hI⟩ := iter_runs (n := l.length) (ρ := put ρ 3 (O.hash (val O e ρ r) (w l.length)))
    (f := fun i ρ => exec O e (.set 3 (.hash (.reg 3) (f (.reg 0)))) (put ρ 0 (w i)))
    (fun i σ => σ 3 = (l.take i).foldl O.hash (O.hash (val O e ρ r) (w l.length))) (by simp [put]) (by
      intro i σ hi hI
      have at0 : (put σ 0 (w i) 0).toNat = i := by rw [put_same, w_small (Nat.lt_trans hi small)]
      refine ⟨_, rfl, ?_⟩
      rw [put_same, absorb_take l _ i hi, ← hI]
      simp only [val]
      rw [hf _ (by rw [at0]; exact hi), at0, put_other _ (by decide)])
  refine ⟨ρ', ?_, by rw [hI, List.take_length, absorb]⟩
  simp only [hashes, exec, Option.bind_some, val]
  exact h

end

/-! ## Signatures -/

def ctxCell (i : Nat) : Tm := .rd .ctx (.lit i)

def nibble (x i : Tm) : Tm := both (shr x (mul (.lit 4) i)) (.lit 15)

/-- Register 5 becomes the key that the signature at `auth[o..]` opens for the step's digest. -/
def signer (o : Nat) : Stm :=
  .seq (.set 2 (.lit 0)) <|
  .seq (.loop 64 0 (.set 2 (add (.reg 2) (sub (.lit 15) (nibble (ctxCell 5) (.reg 0)))))) <|
  .seq (.set 5 (.lit 0)) <|
  .seq (.loop 67 0 <|
    .seq (.cond (lt (.reg 0) (.lit 64)) (.set 4 (nibble (ctxCell 5) (.reg 0)))
      (.set 4 (nibble (.reg 2) (sub (.reg 0) (.lit 64))))) <|
    .seq (.set 3 (.rd .auth (add (.lit o) (.reg 0)))) <|
    .seq (.loop 15 1 (.cond (lt (.reg 1) (.reg 4)) .skip
      (.set 3 (.hash (.reg 3)
        (add (mul (ctxCell 1) (.lit 65536)) (add (mul (.reg 0) (.lit 256)) (.reg 1))))))) <|
    .set 5 (.hash (.reg 5) (.reg 3))) <|
  .loop 32 0 (.cond (both (shr (ctxCell 1) (.reg 0)) (.lit 1))
    (.set 5 (.hash (.rd .auth (add (.lit (o + 67)) (.reg 0))) (.reg 5)))
    (.set 5 (.hash (.reg 5) (.rd .auth (add (.lit (o + 67)) (.reg 0))))))

/-- Reject unless the signature at `auth[o..]` opens `key` for the step's digest. -/
def signed (o : Nat) (key : Tm) : Stm := .seq (signer o) (.check (eq (.reg 5) key))

theorem nib_le (x i : Nat) : nib x i ≤ 15 := Nat.and_le_right
theorem csum_le (d : W) : ∀ i, csum d i ≤ 15 * i
  | 0 => Nat.le_refl _
  | i + 1 => by
    have := csum_le d i
    simp only [csum]
    omega

section
variable {O : Oracle} {e : Env} {ρ ρ' : Regs}

theorem val_nibble {x i : Tm} (h : (val O e ρ i).toNat < 256) :
    (val O e ρ (nibble x i)).toNat = nib (val O e ρ x).toNat (val O e ρ i).toNat := by
  simp only [nibble, both, shr, mul, val, and_nat, shr_nat, mul_nat, nib, w_nat]
  rw [Nat.mod_eq_of_lt (a := 4 % 2 ^ 256 * _) (by omega)]

theorem signer_runs (o : Nat) (small : o < 2 ^ 64) (ρ : Regs) :
    ∃ ρ', exec O e (signer o) ρ = some ρ' ∧
      ρ' 5 = keyOf O (get (e.tape .ctx) 1) (get (e.tape .ctx) 5) (e.tape .auth) o := by
  generalize hs : get (e.tape .ctx) 1 = seq
  generalize hd : get (e.tape .ctx) 5 = d
  have ctx1 : ∀ ρ, val O e ρ (ctxCell 1) = seq := fun ρ => by
    simp only [ctxCell, val]
    rw [w_small (by decide), hs]
  have ctx5 : ∀ ρ, val O e ρ (ctxCell 5) = d := fun ρ => by
    simp only [ctxCell, val]
    rw [w_small (by decide), hd]
  -- the checksum
  obtain ⟨ρ₁, h₁, s₁⟩ := iter_runs (n := 64) (ρ := put ρ 2 (w 0))
    (f := fun i ρ => exec O e (.set 2 (add (.reg 2) (sub (.lit 15) (nibble (ctxCell 5) (.reg 0))))) (put ρ 0 (w i)))
    (fun i σ => (σ 2).toNat = csum d i) (by rw [put_same]; rfl) (by
      intro i σ hi hI
      have hi' : (w i).toNat = i := w_small (by omega)
      refine ⟨_, rfl, ?_⟩
      have n := val_nibble (O := O) (e := e) (ρ := put σ 0 (w i)) (x := ctxCell 5) (i := .reg 0)
        (by simp only [val, put_same, hi']; omega)
      simp only [val, put_same, hi', ctx5] at n
      have := nib_le d.toNat i
      have := csum_le d i
      rw [put_same]
      simp only [add, sub, val, add_nat, csum]
      rw [put_other _ (by decide), hI, sub_nat _ _ (by rw [n, w_small (by decide)]; assumption), n, w_small (by decide)]
      omega)
  -- the chains
  obtain ⟨ρ₂, h₂, -, s₂⟩ := iter_runs (n := 67) (ρ := put ρ₁ 5 (w 0))
    (f := fun i ρ => exec O e (.seq (.cond (lt (.reg 0) (.lit 64)) (.set 4 (nibble (ctxCell 5) (.reg 0)))
        (.set 4 (nibble (.reg 2) (sub (.reg 0) (.lit 64))))) <|
      .seq (.set 3 (.rd .auth (add (.lit o) (.reg 0)))) <|
      .seq (.loop 15 1 (.cond (lt (.reg 1) (.reg 4)) .skip
        (.set 3 (.hash (.reg 3)
          (add (mul (ctxCell 1) (.lit 65536)) (add (mul (.reg 0) (.lit 256)) (.reg 1))))))) <|
      .set 5 (.hash (.reg 5) (.reg 3))) (put ρ 0 (w i)))
    (fun i σ => (σ 2).toNat = csum d 64 ∧ σ 5 = leaf O seq d (e.tape .auth) o i)
    ⟨by rw [put_other _ (by decide)]; exact s₁, by rw [put_same]; rfl⟩ (by
      intro i σ hi ⟨hc, hI⟩
      have hi' : (w i).toNat = i := w_small (by omega)
      -- the digit
      obtain ⟨σ₁, g₁, k₀, k₂, k₅, k₄⟩ : ∃ σ₁, exec O e (.cond (lt (.reg 0) (.lit 64)) (.set 4 (nibble (ctxCell 5) (.reg 0)))
          (.set 4 (nibble (.reg 2) (sub (.reg 0) (.lit 64))))) (put σ 0 (w i)) = some σ₁ ∧
          σ₁ 0 = w i ∧ σ₁ 2 = σ 2 ∧ σ₁ 5 = σ 5 ∧ (σ₁ 4).toNat = digit d i := by
        have c : val O e (put σ 0 (w i)) (lt (.reg 0) (.lit 64)) = bit (i < 64) := by
          simp only [lt, val, lt_bit, put_same, hi', w_small (show 64 < 2 ^ 256 by decide)]
        by_cases h : i < 64
        · rw [exec_yes (by rw [c, Ne, bit_zero]; exact not_not_intro h)]
          refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩ <;>
            first
            | (rw [put_other _ (by decide), put_same]; done)
            | (rw [put_other _ (by decide), put_other _ (by decide)]; done)
            | skip
          rw [put_same, val_nibble (by simp only [val, put_same, hi']; omega), ctx5]
          simp only [val, put_same, hi', digit, h, ite_true]
        · rw [exec_no (by rw [c, bit_zero]; exact h)]
          refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩ <;>
            first
            | (rw [put_other _ (by decide), put_same]; done)
            | (rw [put_other _ (by decide), put_other _ (by decide)]; done)
            | skip
          have s : (val O e (put σ 0 (w i)) (sub (.reg 0) (.lit 64))).toNat = i - 64 := by
            simp only [sub, val, put_same]
            rw [sub_nat _ _ (by rw [hi', w_small (by decide)]; omega), hi', w_small (by decide)]
          rw [put_same, val_nibble (by rw [s]; omega), s]
          simp only [val, digit, h, ite_false]
          rw [put_other _ (by decide), hc]
      -- the chain
      obtain ⟨σ₂, g₂, l₀, l₂, l₅, -, l₃⟩ := iter_runs (n := 15) (ρ := put σ₁ 3 (get (e.tape .auth) (o + i)))
        (f := fun j ρ => exec O e (.cond (lt (.reg 1) (.reg 4)) .skip
          (.set 3 (.hash (.reg 3)
            (add (mul (ctxCell 1) (.lit 65536)) (add (mul (.reg 0) (.lit 256)) (.reg 1)))))) (put ρ 1 (w j)))
        (fun j τ => τ 0 = w i ∧ τ 2 = σ 2 ∧ τ 5 = σ 5 ∧ (τ 4).toNat = digit d i ∧
          τ 3 = climb O seq i (digit d i) (get (e.tape .auth) (o + i)) j)
        ⟨by rw [put_other _ (by decide), k₀], by rw [put_other _ (by decide), k₂],
          by rw [put_other _ (by decide), k₅], by rw [put_other _ (by decide), k₄], by rw [put_same]; rfl⟩ (by
          intro j τ hj ⟨m₀, m₂, m₅, m₄, m₃⟩
          have hj' : (w j).toNat = j := w_small (by omega)
          have c : val O e (put τ 1 (w j)) (lt (.reg 1) (.reg 4)) = bit (j < digit d i) := by
            simp only [lt, val, lt_bit, put_same, hj']
            rw [put_other _ (by decide)]
            simp only [m₄]
          by_cases h : j < digit d i
          · rw [exec_yes (by rw [c, Ne, bit_zero]; exact not_not_intro h)]
            refine ⟨_, rfl, ?_⟩
            simp only [put_other (ρ := τ) (w j) (show (0 : Nat) ≠ 1 by decide),
              put_other (ρ := τ) (w j) (show (2 : Nat) ≠ 1 by decide),
              put_other (ρ := τ) (w j) (show (3 : Nat) ≠ 1 by decide),
              put_other (ρ := τ) (w j) (show (4 : Nat) ≠ 1 by decide),
              put_other (ρ := τ) (w j) (show (5 : Nat) ≠ 1 by decide), climb, h, ite_true]
            exact ⟨m₀, m₂, m₅, m₄, m₃⟩
          · rw [exec_no (by rw [c, bit_zero]; exact h)]
            refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_⟩
            · rw [put_other _ (by decide), put_other _ (by decide), m₀]
            · rw [put_other _ (by decide), put_other _ (by decide), m₂]
            · rw [put_other _ (by decide), put_other _ (by decide), m₅]
            · rw [put_other _ (by decide), put_other _ (by decide), m₄]
            · rw [put_same]
              simp only [val, climb, h, ite_false]
              rw [put_other _ (by decide), m₃]
              congr 1
              apply BitVec.eq_of_toNat_eq
              have c1 := ctx1 (put τ 1 (w j))
              simp only [add, mul, val, add_nat, mul_nat, c1, put_same, hj', tweak, w_nat]
              rw [put_other _ (by decide), m₀, hi']
              omega)
      refine ⟨put σ₂ 5 (O.hash (σ₂ 5) (σ₂ 3)), ?_, ?_, ?_⟩
      · have a : val O e σ₁ (.rd .auth (add (.lit o) (.reg 0))) = get (e.tape .auth) (o + i) := by
          simp only [add, val, add_nat, k₀, hi', w_small (show o < 2 ^ 256 by omega)]
          rw [Nat.mod_eq_of_lt (by omega)]
        rw [exec_seq]
        refine ⟨σ₁, g₁, ?_⟩
        rw [exec_seq]
        refine ⟨_, rfl, ?_⟩
        rw [a, exec_seq]
        exact ⟨σ₂, g₂, rfl⟩
      · rw [put_other _ (by decide), l₂, hc]
      · rw [put_same, l₅, l₃, hI]
        rfl)
  -- the way to the root
  obtain ⟨ρ₃, h₃, s₃⟩ := iter_runs (n := 32) (ρ := ρ₂)
    (f := fun i ρ => exec O e (.cond (both (shr (ctxCell 1) (.reg 0)) (.lit 1))
      (.set 5 (.hash (.rd .auth (add (.lit (o + 67)) (.reg 0))) (.reg 5)))
      (.set 5 (.hash (.reg 5) (.rd .auth (add (.lit (o + 67)) (.reg 0)))))) (put ρ 0 (w i)))
    (fun i σ => σ 5 = path O seq (e.tape .auth) o (leaf O seq d (e.tape .auth) o 67) i) s₂ (by
      intro i σ hi hI
      have hi' : (w i).toNat = i := w_small (by omega)
      have a : val O e (put σ 0 (w i)) (.rd .auth (add (.lit (o + 67)) (.reg 0))) = get (e.tape .auth) (o + 67 + i) := by
        simp only [add, val, add_nat, put_same, hi', w_small (show o + 67 < 2 ^ 256 by omega)]
        rw [Nat.mod_eq_of_lt (by omega)]
      have c : (val O e (put σ 0 (w i)) (both (shr (ctxCell 1) (.reg 0)) (.lit 1))).toNat = seq.toNat >>> i &&& 1 := by
        simp only [both, shr, val, and_nat, shr_nat, ctx1, put_same, hi']
        rfl
      have r : put σ 0 (w i) 5 = path O seq (e.tape .auth) o (leaf O seq d (e.tape .auth) o 67) i := by
        rw [put_other _ (by decide), hI]
      by_cases h : seq.toNat >>> i &&& 1 = 0
      · rw [exec_no (BitVec.eq_of_toNat_eq (by rw [c, h]; rfl))]
        refine ⟨_, rfl, ?_⟩
        rw [put_same]
        simp only [val, path, h, ite_true] at a ⊢
        rw [a, r]
      · rw [exec_yes (fun z => h (by rw [← c, z]; rfl))]
        refine ⟨_, rfl, ?_⟩
        rw [put_same]
        simp only [val, path, h, ite_false] at a ⊢
        rw [a, r])
  refine ⟨ρ₃, ?_, s₃⟩
  rw [signer, exec_seq]
  refine ⟨_, rfl, ?_⟩
  rw [exec_seq]
  refine ⟨ρ₁, h₁, ?_⟩
  rw [exec_seq]
  refine ⟨_, rfl, ?_⟩
  rw [exec_seq]
  exact ⟨ρ₂, h₂, h₃⟩

theorem signed_iff {o : Nat} (small : o < 2 ^ 64) {key : Tm} {k : W} (hk : ∀ ρ, val O e ρ key = k) :
    (∃ ρ', exec O e (signed o key) ρ = some ρ') ↔
      keyOf O (get (e.tape .ctx) 1) (get (e.tape .ctx) 5) (e.tape .auth) o = k := by
  obtain ⟨σ, h, s⟩ := signer_runs (O := O) (e := e) o small ρ
  rw [← s]
  constructor
  · rintro ⟨ρ', h'⟩
    obtain ⟨τ, a, b⟩ := exec_seq.mp h'
    rw [h] at a
    cases a
    have := (check_eq.mp b).1
    rwa [hk] at this
  · intro h'
    exact ⟨σ, exec_seq.mpr ⟨σ, h, check_eq.mpr ⟨by rw [hk]; exact h', rfl⟩⟩⟩

end

end Pq
