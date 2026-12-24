import Pqois.Library
/-!
# A verifier with rounds, changes of representation, and what has no certificate

`batched` keeps its money in two places and their total, and checks the three balances by one equation at
two random points. The first part is why few points are bad.
-/
set_option autoImplicit false

namespace Pq

/-! ## Few challenges are bad -/

theorem pigeon : ∀ (b : Nat) (g : Nat → Nat), (∀ i, i ≤ b → g i < b) → (∀ i j, i < j → j ≤ b → g i ≠ g j) → False
  | 0, _, h, _ => absurd (h 0 (Nat.le_refl 0)) (Nat.not_lt_zero _)
  | b + 1, g, h, ne => by
    refine pigeon b (fun i => if g (b + 1) < g i then g i - 1 else g i) (fun i hi => ?_) (fun i j hij hj => ?_)
    · have a := h i (by omega)
      have l := h (b + 1) (Nat.le_refl _)
      have n := ne i (b + 1) (by omega) (Nat.le_refl _)
      split <;> omega
    · have a := ne i j hij (by omega)
      have l := ne i (b + 1) (by omega) (Nat.le_refl _)
      have n := ne j (b + 1) (by omega) (Nat.le_refl _)
      split <;> split <;> omega

/-- `a + x a' = b + x b'` at two different `x` gives both equations. -/
theorem combine {a a' b b' x y : Nat} (l : x < y) (h : a + x * a' = b + x * b') (k : a + y * a' = b + y * b') :
    a = b ∧ a' = b' := by
  obtain ⟨d, rfl⟩ : ∃ d, y = x + (d + 1) := ⟨y - x - 1, by omega⟩
  rw [Nat.add_mul, Nat.add_mul x (d + 1) b'] at k
  have e : a' = b' := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos d) (show (d + 1) * a' = (d + 1) * b' by omega)
  subst e
  exact ⟨by omega, rfl⟩

/-- What a program makes of challenge `c`: its upper 188 bits, so that nothing below wraps around. -/
def point (c : W) : Nat := c.toNat >>> 68

/-- Among any `2^68 + 1` different challenges there is one at which the combined equation holds only if both
equations do. -/
theorem one_good {f : Nat → W} (ne : ∀ i j, i < j → j ≤ 2 ^ 68 → f i ≠ f j) (a a' b b' : Nat) :
    ∃ i, i ≤ 2 ^ 68 ∧ (a + point (f i) * a' = b + point (f i) * b' → a = b ∧ a' = b') := by
  refine Classical.byContradiction fun no => ?_
  have all : ∀ i, i ≤ 2 ^ 68 → a + point (f i) * a' = b + point (f i) * b' ∧ ¬(a = b ∧ a' = b') := fun i hi =>
    Classical.byContradiction fun h => no ⟨i, hi, fun e => Classical.byContradiction fun c => h ⟨e, c⟩⟩
  have same : ∀ i j, i ≤ 2 ^ 68 → j ≤ 2 ^ 68 → point (f i) = point (f j) := fun i j hi hj => by
    have p := all i hi
    have q := all j hj
    rcases Nat.lt_trichotomy (point (f i)) (point (f j)) with l | e | l
    · exact absurd (combine l p.1 q.1) p.2
    · exact e
    · exact absurd (combine l q.1 p.1) p.2
  refine pigeon (2 ^ 68) (fun i => (f i).toNat % 2 ^ 68) (fun i _ => Nat.mod_lt _ (by decide)) fun i j hij hj e => ?_
  refine ne i j hij hj (BitVec.eq_of_toNat_eq ?_)
  have s := same i j (by omega) hj
  simp only [point, Nat.shiftRight_eq_div_pow] at s
  have p := Nat.div_add_mod (f i).toNat (2 ^ 68)
  have q := Nat.div_add_mod (f j).toNat (2 ^ 68)
  rw [← p, ← q, s, e]

/-! ## The program -/

def splitView : List Tm :=
  [add (.rd .pre (.lit 0)) (.rd .pre (.lit 1)), .rd .pre (.lit 3), .rd .pre (.lit 4), .rd .pre (.lit 5)]

/-- Five words of 64 bits, the third the sum of the first two. -/
def splitOver (p : Tm → Tm) : Tm :=
  both (both (small (p (.lit 0))) (small (p (.lit 1)))) <|
    both (both (small (p (.lit 2))) (both (small (p (.lit 3))) (small (p (.lit 4)))))
      (eq (add (p (.lit 0)) (p (.lit 1))) (p (.lit 2)))

def nth (i : Tm) : Tm := add (.lit 2) i

/-- One equation for the three ports: at port `i`, by the challenge of round `i - 1`. -/
def combined : Stm :=
  .seq (.set 1 (.lit 0)) <| .seq (.set 2 (.lit 0)) <| .seq (.set 3 (.lit 1)) <|
  .seq (.loop 3 0 <|
    .seq (.check (small (innAt (.reg 0)))) <|
    .seq (.check (small (outAt (.reg 0)))) <|
    .seq (.set 1 (add (.reg 1) (mul (.reg 3) (add (.rd .pre (nth (.reg 0))) (innAt (.reg 0)))))) <|
    .seq (.set 2 (add (.reg 2) (mul (.reg 3) (add (.rd .post (nth (.reg 0))) (outAt (.reg 0)))))) <|
    .set 3 (shr (.rd .chal (.reg 0)) (.lit 68))) <|
  .check (eq (.reg 1) (.reg 2))

def batched : Impl where
  vk := []
  store := .opened
  width := 6
  rounds := 2
  bound := 2 ^ 68
  check := .seq (.check (splitOver (.rd .post))) <| .seq combined (guarded (.rd .pre) (.rd .post) 5)
  view := splitView
  inv := splitOver (.rd .pre)

structure Split (s : List W) : Prop where
  hot : (get s 0).toNat < 2 ^ 64
  cold : (get s 1).toNat < 2 ^ 64
  money : (get s 2).toNat < 2 ^ 64
  good₁ : (get s 3).toNat < 2 ^ 64
  good₂ : (get s 4).toNat < 2 ^ 64
  sum : Op.on .add .full (get s 0) (get s 1) = get s 2

/-- The three balances, by port. -/
theorem Split.goods {s : List W} (h : Split s) : ∀ i, i < 3 → (get s (2 + i)).toNat < 2 ^ 64
  | 0, _ => h.money
  | 1, _ => h.good₁
  | 2, _ => h.good₂
  | _ + 3, l => absurd l (by omega)

theorem val_split {O : Oracle} {e : Env} {ρ : Regs} {p : Tm → Tm} {s : List W}
    (h : ∀ k, k < 5 → val O e ρ (p (.lit k)) = get s k) : val O e ρ (splitOver p) ≠ 0#256 ↔ Split s := by
  rw [splitOver, val_both (val_both (val_small _) (val_small _))
    (val_both (val_both (val_small _) (val_both (val_small _) (val_small _))) (val_eq ..)), Ne, bit_zero, Decidable.not_not]
  simp only [add, val.eq_7, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide)]
  exact ⟨fun ⟨⟨a, b⟩, ⟨c, d, e⟩, f⟩ => ⟨a, b, c, d, e, f⟩, fun ⟨a, b, c, d, e, f⟩ => ⟨⟨a, b⟩, ⟨c, d, e⟩, f⟩⟩

theorem reads_lit {O : Oracle} {e : Env} {ρ : Regs} (t : Tape) : ∀ k, k < 5 → val O e ρ (.rd t (.lit k)) = get (e.tape t) k :=
  fun k hk => by rw [val, val, w_small (by omega)]

theorem holds_split {O : Oracle} {s : List W} : holds O batched.inv s ↔ Split s := val_split (reads_lit .pre)

/-- What the equation is multiplied by at port `i`. -/
def coeff (cs : List W) : Nat → Nat
  | 0 => 1
  | i + 1 => point (get cs i)

/-- `Σ coeff i * f i` over the first `n`. -/
def sum (cs : List W) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => sum cs f i + coeff cs i * f i

theorem coeff_lt (cs : List W) : ∀ i, coeff cs i < 2 ^ 188
  | 0 => show 1 < 2 ^ 188 by decide
  | i + 1 => by
    have := (get cs i).isLt
    simp only [coeff, point, Nat.shiftRight_eq_div_pow]
    omega

theorem sum_le (cs : List W) (f : Nat → Nat) : ∀ n, (∀ i, i < n → f i ≤ 2 ^ 65) → sum cs f n ≤ n * 2 ^ 253
  | 0, _ => Nat.zero_le _
  | n + 1, h => by
    have a := sum_le cs f n fun i hi => h i (by omega)
    have b := Nat.mul_le_mul (Nat.le_of_lt (coeff_lt cs n)) (h n (by omega))
    simp only [sum]
    omega

/-- One round of the loop, once its two checks passed. -/
def folded (O : Oracle) (e : Env) (σ : Regs) (i : Nat) : Regs :=
  let σ := put σ 0 (w i)
  let σ₁ := put σ 1 (val O e σ (add (.reg 1) (mul (.reg 3) (add (.rd .pre (nth (.reg 0))) (innAt (.reg 0))))))
  let σ₂ := put σ₁ 2 (val O e σ₁ (add (.reg 2) (mul (.reg 3) (add (.rd .post (nth (.reg 0))) (outAt (.reg 0))))))
  put σ₂ 3 (val O e σ₂ (shr (.rd .chal (.reg 0)) (.lit 68)))

section
variable {O : Oracle} {e : Env} {ρ ρ' σ σ' : Regs}

theorem combined_round {i : Nat} (hi : i < 3) : exec O e (
    .seq (.check (small (innAt (.reg 0)))) <|
    .seq (.check (small (outAt (.reg 0)))) <|
    .seq (.set 1 (add (.reg 1) (mul (.reg 3) (add (.rd .pre (nth (.reg 0))) (innAt (.reg 0)))))) <|
    .seq (.set 2 (add (.reg 2) (mul (.reg 3) (add (.rd .post (nth (.reg 0))) (outAt (.reg 0)))))) <|
    .set 3 (shr (.rd .chal (.reg 0)) (.lit 68))) (put σ 0 (w i)) = some σ' ↔
    ((get (e.tape .inn) i).toNat < 2 ^ 64 ∧ (get (e.tape .out) i).toNat < 2 ^ 64) ∧ folded O e σ i = σ' := by
  have at0 : (put σ 0 (w i) 0).toNat = i := by rw [put_same, w_small (by omega)]
  have hi : val O e (put σ 0 (w i)) (innAt (.reg 0)) = get (e.tape .inn) i := by rw [innAt, val, val, at0]
  have ho : val O e (put σ 0 (w i)) (outAt (.reg 0)) = get (e.tape .out) i := by rw [outAt, val, val, at0]
  constructor
  · intro h
    obtain ⟨_, a', h⟩ := exec_seq.mp h
    obtain ⟨a, rfl⟩ := check_small.mp a'
    obtain ⟨_, b', h⟩ := exec_seq.mp h
    obtain ⟨b, rfl⟩ := check_small.mp b'
    rw [hi] at a
    rw [ho] at b
    exact ⟨⟨a, b⟩, Option.some.inj h⟩
  · rintro ⟨⟨a, b⟩, h⟩
    exact exec_seq.mpr ⟨_, check_small.mpr ⟨by rw [hi]; exact a, rfl⟩,
      exec_seq.mpr ⟨_, check_small.mpr ⟨by rw [ho]; exact b, rfl⟩, congrArg some h⟩⟩

theorem folded_regs {i : Nat} (hi : i < 3) :
    folded O e σ i 1 = Op.on .add .full (σ 1)
        (Op.on .mul .full (σ 3) (Op.on .add .full (get (e.tape .pre) (2 + i)) (get (e.tape .inn) i))) ∧
      folded O e σ i 2 = Op.on .add .full (σ 2)
        (Op.on .mul .full (σ 3) (Op.on .add .full (get (e.tape .post) (2 + i)) (get (e.tape .out) i))) ∧
      (folded O e σ i 3).toNat = point (get (e.tape .chal) i) := by
  have hi' : (w i).toNat = i := w_small (by omega)
  have n : (Op.on .add .full (w 2) (w i)).toNat = 2 + i := by
    rw [add_nat, hi', w_small (by decide), Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, ?_, ?_⟩
  · simp [folded, put, val, add, mul, nth, innAt, hi', n]
  · simp [folded, put, val, add, mul, nth, outAt, hi', n]
  · simp [folded, put, val, shr, shr_nat, hi', w_small (show 68 < 2 ^ 256 by decide), point]

/-- What the state and the flow make of port `i`, as a number. -/
def side (s f : List W) (i : Nat) : Nat := (get s (2 + i)).toNat + (get f i).toNat

theorem combined_sound (hpre : ∀ i, i < 3 → (get (e.tape .pre) (2 + i)).toNat < 2 ^ 64)
    (hpost : ∀ i, i < 3 → (get (e.tape .post) (2 + i)).toNat < 2 ^ 64) (h : exec O e combined ρ = some ρ') :
    sum (e.tape .chal) (side (e.tape .pre) (e.tape .inn)) 3 = sum (e.tape .chal) (side (e.tape .post) (e.tape .out)) 3 := by
  obtain ⟨_, a, h⟩ := exec_seq.mp h
  cases exec_set.mp a
  obtain ⟨_, a, h⟩ := exec_seq.mp h
  cases exec_set.mp a
  obtain ⟨_, a, h⟩ := exec_seq.mp h
  cases exec_set.mp a
  obtain ⟨σ, l, h⟩ := exec_seq.mp h
  obtain ⟨h, -⟩ := check_eq.mp h
  have I := iter_keeps (fun i σ => (∀ k, k < i → (get (e.tape .inn) k).toNat < 2 ^ 64 ∧ (get (e.tape .out) k).toNat < 2 ^ 64) ∧
      (σ 1).toNat = sum (e.tape .chal) (side (e.tape .pre) (e.tape .inn)) i ∧
      (σ 2).toNat = sum (e.tape .chal) (side (e.tape .post) (e.tape .out)) i ∧ (σ 3).toNat = coeff (e.tape .chal) i) l
    ⟨fun _ h => absurd h (Nat.not_lt_zero _), rfl, rfl, rfl⟩ (by
      intro i σ σ' hi ⟨hs, h1, h2, h3⟩ h
      obtain ⟨now, rfl⟩ := (combined_round hi).mp h
      obtain ⟨r1, r2, r3⟩ := folded_regs (O := O) (e := e) (σ := σ) hi
      have hs' : ∀ k, k < i + 1 → (get (e.tape .inn) k).toNat < 2 ^ 64 ∧ (get (e.tape .out) k).toNat < 2 ^ 64 := fun k hk =>
        (Nat.lt_succ_iff_lt_or_eq.mp hk).elim (hs k) fun e => e ▸ now
      have b1 := sum_le (e.tape .chal) (side (e.tape .pre) (e.tape .inn)) (i + 1) fun k hk => by
        have := (hs' k hk).1
        have := hpre k (by omega)
        simp only [side]
        omega
      have b2 := sum_le (e.tape .chal) (side (e.tape .post) (e.tape .out)) (i + 1) fun k hk => by
        have := (hs' k hk).2
        have := hpost k (by omega)
        simp only [side]
        omega
      have wrap : (i + 1) * 2 ^ 253 < 2 ^ 256 := by omega
      refine ⟨hs', ?_, ?_, r3⟩
      · have := hpre i hi
        have := now.1
        simp only [sum, side] at b1 ⊢
        rw [r1, add_nat, mul_nat, add_nat, h1, h3, Nat.mod_eq_of_lt (a := (get (e.tape .pre) (2 + i)).toNat + _) (by omega),
          Nat.mod_eq_of_lt (a := coeff (e.tape .chal) i * _) (by omega), Nat.mod_eq_of_lt (by omega)]
      · have := hpost i hi
        have := now.2
        simp only [sum, side] at b2 ⊢
        rw [r2, add_nat, mul_nat, add_nat, h2, h3, Nat.mod_eq_of_lt (a := (get (e.tape .post) (2 + i)).toNat + _) (by omega),
          Nat.mod_eq_of_lt (a := coeff (e.tape .chal) i * _) (by omega), Nat.mod_eq_of_lt (by omega)])
  rw [← I.2.1, ← I.2.2.1]
  exact congrArg BitVec.toNat h

theorem combined_runs (small : ∀ i, i < 3 → (get (e.tape .inn) i).toNat < 2 ^ 64 ∧ (get (e.tape .out) i).toNat < 2 ^ 64)
    (same : ∀ i, i < 3 → Op.on .add .full (get (e.tape .pre) (2 + i)) (get (e.tape .inn) i) =
      Op.on .add .full (get (e.tape .post) (2 + i)) (get (e.tape .out) i)) (ρ : Regs) :
    ∃ ρ', exec O e combined ρ = some ρ' := by
  obtain ⟨σ, l, h⟩ := iter_runs (fun _ σ => σ 1 = σ 2) (n := 3) (ρ := put (put (put ρ 1 (w 0)) 2 (w 0)) 3 (w 1)) rfl
    fun i σ hi h => ⟨_, (combined_round (O := O) (e := e) (σ := σ) hi).mpr ⟨small i hi, rfl⟩, by
      obtain ⟨r1, r2, -⟩ := folded_regs (O := O) (e := e) (σ := σ) hi
      rw [r1, r2, h, same i hi]⟩
  exact ⟨σ, exec_seq.mpr ⟨_, rfl, exec_seq.mpr ⟨_, rfl, exec_seq.mpr ⟨_, rfl, exec_seq.mpr ⟨σ, l, check_eq.mpr ⟨h, rfl⟩⟩⟩⟩⟩⟩

end

theorem look_split (O : Oracle) (s : List W) :
    look O splitView s = [Op.on .add .full (get s 0) (get s 1), get s 3, get s 4, get s 5] := rfl

theorem batched_caged (O : Oracle) : Cage O walletSpec.ports batched := by
  intro t F m f ne
  obtain ⟨i, hi, g⟩ := one_good ne (side t.pre t.inn 0) (side t.pre t.inn 1) (side t.post t.out 0) (side t.post t.out 1)
  refine ⟨i, hi, fun m' f' ne' => ?_⟩
  obtain ⟨j, hj, g'⟩ := one_good ne' (side t.pre t.inn 0 + point (f i) * side t.pre t.inn 1) (side t.pre t.inn 2)
    (side t.post t.out 0 + point (f i) * side t.post t.out 1) (side t.post t.out 2)
  refine ⟨j, hj, fun m'' h => ⟨t.pre, t.post, ⟨F.1, rfl⟩, ⟨F.2.1, rfl⟩, fun inv => ?_⟩⟩
  have inv := holds_split.mp inv
  obtain ⟨ρ', h⟩ := h
  obtain ⟨σ, a', h⟩ := exec_seq.mp h
  obtain ⟨a, rfl⟩ := exec_check.mp a'
  have inv' : Split t.post := (val_split (reads_lit .post)).mp a
  obtain ⟨τ, b, c⟩ := exec_seq.mp h
  have b := combined_sound (e := batched.env O t [m, m', m''] [f i, f' j]) inv.goods inv'.goods b
  have b : 0 + 1 * side t.pre t.inn 0 + point (f i) * side t.pre t.inn 1 + point (f' j) * side t.pre t.inn 2 =
      0 + 1 * side t.post t.out 0 + point (f i) * side t.post t.out 1 + point (f' j) * side t.post t.out 2 := b
  rw [Nat.zero_add, Nat.zero_add, Nat.one_mul, Nat.one_mul] at b
  obtain ⟨b, good₂⟩ := g' b
  obtain ⟨money, good₁⟩ := g b
  have c := (guarded_iff (n := 6) reads_pre reads_post (by decide) (by decide)).mp ⟨ρ', c⟩
  refine ⟨ports_iff ?_ good₁ good₂ (c.imp (fun h => ⟨noneOut_of h.1 nofun, h.2⟩) id), holds_split.mpr inv'⟩
  show (Op.on .add .full (get t.pre 0) (get t.pre 1)).toNat + _ = (Op.on .add .full (get t.post 0) (get t.post 1)).toNat + _
  rw [inv.sum, inv'.sum]
  exact money

theorem zero_small : (0#256).toNat < 2 ^ 64 := by decide

theorem batched_admitted (O : Oracle) : Admits O walletSpec batched := by
  refine ⟨rfl, batched_caged O, fun s next _ inv => ?_⟩
  have inv := holds_split.mp inv
  have inv' : Split [0#256, 0#256, 0#256, 0#256, 0#256, get next 3] :=
    ⟨zero_small, zero_small, zero_small, zero_small, zero_small, rfl⟩
  refine ⟨[0#256, 0#256, 0#256, 0#256, 0#256, get next 3], rfl, ports_iff rfl rfl rfl rfl, fun t _ hs hs' l a =>
    ⟨[], by decide, fun _ => ⟨[], by decide, fun _ => ⟨[], by decide, ?_⟩⟩⟩⟩
  have hs : t.pre = s := hs.2
  have hs' : t.post = _ := hs'.2
  have out : ∀ i, i < 3 → get t.out i = get s (2 + i) := fun
    | 0, _ => (l 0 _ rfl).2.trans inv.sum
    | 1, _ => (l 1 _ rfl).2
    | 2, _ => (l 2 _ rfl).2
    | _ + 3, l => absurd l (by omega)
  have inn : ∀ i, i < 3 → get t.inn i = 0#256 := fun
    | 0, _ => (l 0 _ rfl).1
    | 1, _ => (l 1 _ rfl).1
    | 2, _ => (l 2 _ rfl).1
    | _ + 3, l => absurd l (by omega)
  have nil : ∀ i, i < 3 → get t.post (2 + i) = 0#256 := by
    rw [hs']
    exact fun
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
      | _ + 3, l => absurd l (by omega)
  refine (seq_iff (P := True) (Q := True ∧ True) (fun ρ => ⟨fun _ => trivial, fun _ => ⟨ρ, exec_check.mpr ⟨?_, rfl⟩⟩⟩)
    (seq_iff (P := True) (Q := True) (fun ρ => ⟨fun _ => trivial, fun _ => combined_runs ?_ ?_ ρ⟩)
      (fun ρ => ⟨fun _ => trivial, fun _ => ?_⟩)) _).mpr ⟨trivial, trivial, trivial⟩
  · refine (val_split (reads_lit .post)).mpr ?_
    show Split t.post
    rw [hs']
    exact inv'
  · intro i hi
    show (get t.inn i).toNat < _ ∧ (get t.out i).toNat < _
    rw [inn i hi, out i hi]
    exact ⟨by decide, inv.goods i hi⟩
  · intro i hi
    show Op.on .add .full (get t.pre (2 + i)) (get t.inn i) = Op.on .add .full (get t.post (2 + i)) (get t.out i)
    rw [inn i hi, out i hi, nil i hi, hs, add_zero, zero_add]
  · refine (guarded_iff (n := 6) reads_pre reads_post (by decide) (by decide)).mpr (.inr ?_)
    show keyOf O t.seq _ t.auth 0 = get t.pre 5
    rw [hs]
    exact a 3 _ rfl rfl

/-! ## Changes of representation -/

def toSplit : List Tm := [.rd .pre (.lit 0), .lit 0, .rd .pre (.lit 0), .rd .pre (.lit 1), .rd .pre (.lit 2), .rd .pre (.lit 3)]

/-- Implementations that keep the plain state differ in what they check and how they show it, not here. -/
theorem plain_to_plain (O : Oracle) (old new : Impl) (h : old.view = plainView ∧ old.inv = plainInv)
    (h' : new.view = plainView ∧ new.inv = plainInv ∧ new.width = 4) : Migrates O old new plainView := fun s _ inv => by
  rw [h.2] at inv
  rw [h.1, h'.1, h'.2.1, h'.2.2]
  have small : Small3 s := holds_plain.mp inv
  exact ⟨rfl, (holds_plain (s := look O plainView s)).mpr small, rfl⟩

theorem clear_to_batched (O : Oracle) : Migrates O clear batched toSplit := fun s _ inv => by
  have ⟨a, b, c⟩ := holds_plain.mp inv
  refine ⟨rfl, holds_split.mpr ⟨a, zero_small, a, b, c, add_zero _⟩, ?_⟩
  show [Op.on .add .full (get s 0) 0#256, get s 1, get s 2, get s 3] = _
  rw [add_zero]
  rfl

theorem batched_to_plain (O : Oracle) (new : Impl) (h : new.view = plainView ∧ new.inv = plainInv ∧ new.width = 4) :
    Migrates O batched new splitView := fun s _ inv => by
  have i := holds_split.mp inv
  rw [h.1, h.2.1, h.2.2]
  refine ⟨rfl, holds_plain.mpr ⟨?_, i.good₁, i.good₂⟩, rfl⟩
  show (Op.on .add .full (get s 0) (get s 1)).toNat < _
  rw [i.sum]
  exact i.money

theorem batched_to_clear (O : Oracle) : Migrates O batched clear splitView := batched_to_plain O _ ⟨rfl, rfl, rfl⟩
theorem batched_to_attested (O : Oracle) : Migrates O batched attested splitView := batched_to_plain O _ ⟨rfl, rfl, rfl⟩
theorem batched_to_sealed (O : Oracle) : Migrates O batched «sealed» splitView := batched_to_plain O _ ⟨rfl, rfl, rfl⟩
theorem clear_to_attested (O : Oracle) : Migrates O clear attested plainView := plain_to_plain O _ _ ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl⟩
theorem clear_to_sealed (O : Oracle) : Migrates O clear «sealed» plainView := plain_to_plain O _ _ ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl⟩
theorem sealed_to_clear (O : Oracle) : Migrates O «sealed» clear plainView := plain_to_plain O _ _ ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl⟩
theorem sealed_to_shielded (O : Oracle) : Migrates O «sealed» shielded plainView := plain_to_plain O _ _ ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl⟩
theorem shielded_to_sealed (O : Oracle) : Migrates O shielded «sealed» plainView := plain_to_plain O _ _ ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl⟩

/-! ## What has no certificate

A certificate holds for every oracle, so one oracle at which the statement fails is enough. -/

def nothing : Oracle := ⟨fun _ _ => 0#256, fun _ _ _ => 0#256⟩

theorem nothing_key (seq d : W) (sig : List W) (o : Nat) : keyOf nothing seq d sig o = 0#256 := by
  unfold keyOf path
  split <;> rfl

def blank (pre post out : List W) : Step := ⟨0#256, 0#256, 0#256, pre, post, gone 0#256, out, List.replicate 99 0#256⟩

/-- Accepts nothing. Its cage is a theorem and its exit is not. -/
def dead : Impl := { clear with check := .check (.lit 0) }

theorem dead_caged (O : Oracle) : Cage O walletSpec.ports dead := fun _ _ _ ⟨_, h⟩ => absurd rfl (exec_check.mp h).1

theorem dead_refuted (h : ∀ O, Admits O walletSpec dead) : False := by
  obtain ⟨s', hl, -, h⟩ := (h nothing).2.2 (gone 0#256) (gone 0#256) rfl (holds_plain.mpr ⟨by decide, by decide, by decide⟩)
  obtain ⟨m, -, ρ, h⟩ := h (blank (gone 0#256) s' (gone 0#256)) ⟨rfl, hl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨hl, rfl⟩
    (ports_iff ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩) (fun i k hk _ => by
      rw [nothing_key]
      exact ports_iff (P := fun i _ => 0#256 = get (look nothing plainView (gone 0#256)) i) rfl rfl rfl rfl i k hk)
  exact (exec_check.mp h).1 rfl

/-- Forgets the second good. -/
def minting : Impl :=
  { clear with check := .seq (conserve 2 (.rd .pre) (.rd .post)) (guarded (.rd .pre) (.rd .post) 3) }

theorem minting_refuted (h : ∀ O, Admits O walletSpec minting) : False := by
  let t := blank (gone 0#256) [0#256, 0#256, w 1, 0#256] (gone 0#256)
  have a : minting.accepts nothing t [[]] [] := by
    refine (seq_iff (fun _ => conserve_iff (m := 4) (s := t.pre) (s' := t.post) reads_pre reads_post (by decide) (by decide))
      (fun _ => guarded_iff (n := 4) (s := t.pre) (s' := t.post) reads_pre reads_post (by decide) (by decide)) _).mpr ⟨?_, .inl ⟨⟨rfl, rfl, rfl⟩, rfl⟩⟩
    exact fun
      | 0, _ => ⟨by decide, by decide, by decide, rfl⟩
      | 1, _ => ⟨by decide, by decide, by decide, rfl⟩
      | _ + 2, l => absurd l (by omega)
  obtain ⟨s, s', ⟨-, hs⟩, ⟨-, hs'⟩, k⟩ := (h nothing).2.1 t ⟨rfl, rfl, rfl, rfl, rfl⟩ [] a
  cases hs
  cases hs'
  have f : 0 + 0 = 1 + 0 := (k (holds_plain.mpr ⟨by decide, by decide, by decide⟩)).1 2 .asset rfl
  exact absurd f (by decide)

/-- Lets the money out without the key. -/
def leaky : Impl :=
  { clear with check := .seq (conserve 3 (.rd .pre) (.rd .post)) (keyed (.rd .pre) (.rd .post) 3) }

theorem leaky_refuted (h : ∀ O, Admits O walletSpec leaky) : False := by
  let t := blank [w 1, 0#256, 0#256, w 1] (gone (w 1)) [w 1, 0#256, 0#256, 0#256]
  have a : leaky.accepts nothing t [[]] [] := by
    refine (seq_iff (fun _ => conserve_iff (m := 4) (s := t.pre) (s' := t.post) reads_pre reads_post (by decide) (by decide))
      (fun _ => keyed_iff (n := 4) (s := t.pre) (s' := t.post) reads_pre reads_post (by decide) (by decide)) _).mpr ⟨?_, .inl rfl⟩
    exact fun
      | 0, _ => ⟨by decide, by decide, by decide, rfl⟩
      | 1, _ => ⟨by decide, by decide, by decide, rfl⟩
      | 2, _ => ⟨by decide, by decide, by decide, rfl⟩
      | _ + 3, l => absurd l (by omega)
  obtain ⟨s, s', ⟨-, hs⟩, ⟨-, hs'⟩, k⟩ := (h nothing).2.1 t ⟨rfl, rfl, rfl, rfl, rfl⟩ [] a
  cases hs
  cases hs'
  rcases (k (holds_plain.mpr ⟨by decide, by decide, by decide⟩)).1 3 .guard rfl with q | q
  · exact one_ne (q.1 0 rfl)
  · rw [nothing_key] at q
    exact one_ne q.symm

end Pq
