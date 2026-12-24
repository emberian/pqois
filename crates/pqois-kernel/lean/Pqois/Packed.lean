import Pqois.Optimized
/-!
# Committed states that change their layout

`laden` keeps the plain words of `sealed` and goes over its rule three times. `packed` has the three balances in one
word, and goes over the rule twice. `flipped` has the key before them, and goes over it once. Each is an
optimization of the one before, and nobody has to open a state for it. What a state crosses by is at the end: a
checker that is shown the state, and one that asks an external verifier and is shown nothing.
-/
set_option autoImplicit false

namespace Pq

/-! ## Verifiers that are shown both states -/

/-- What a message says of a step: words under its two roots, and the words they are committed under. -/
structure Openings where
  r : W
  s : List W
  r' : W
  s' : List W

/-- The two roots open to these, and the step between them is one that `owned` lets through. -/
structure Shown (O : Oracle) (im : Impl) (t : Step) (o : Openings) : Prop where
  len : o.s.length = im.width
  len' : o.s'.length = im.width
  pre : absorb O o.r o.s = get t.pre 0
  post : absorb O o.r' o.s' = get t.post 0
  inv : holds O im.inv o.s'
  owned : Owned O (im.env O t [] []) (look O im.view o.s) (look O im.view o.s')

/-- `im` accepts a message exactly if what `read` finds in it is shown. -/
structure ByShowing (im : Impl) (read : List W → Openings) (write : Openings → List W) : Prop where
  store : im.store = .committed
  rounds : im.rounds = 0
  ports : im.view.length = 4
  small : ∀ O s, holds O im.inv s → Small3 (look O im.view s)
  empty : ∀ O k, ∃ s, s.length = im.width ∧ holds O im.inv s ∧ look O im.view s = gone k
  accepts : ∀ O t m cs, im.accepts O t [m] cs ↔ Shown O im t (read m)
  reads : ∀ o, o.s.length = im.width → o.s'.length = im.width → read (write o) = o
  short : ∀ o, (write o).length ≤ 65536

section
variable {O : Oracle} {im a b : Impl} {t t' : Step}

theorem shows_committed (c : im.store = .committed) {shown s : List W} :
    Shows O im shown s ↔ s.length = im.width ∧ ∃ r, shown = [absorb O r s] := by
  rw [Shows, c]
theorem shown_committed (c : im.store = .committed) : im.shown = 1 := by rw [Impl.shown, c]

theorem looks_four (h : im.view.length = 4) (s : List W) : look O plainView (look O im.view s) = look O im.view s :=
  look_four O (by rw [look, List.length_map, h])

theorem floor_read (h : im.view.length = 4) {d : W} {s s' : List W}
    (f : Floor O walletSpec.ports plainView t d (look O im.view s) (look O im.view s')) :
    Floor O walletSpec.ports im.view t d s s' := fun i k hk => by
  have := f i k hk
  rwa [looks_four h, looks_four h] at this

variable {ra rb : List W → Openings} {wa wb : Openings → List W}

theorem ByShowing.admitted (h : ByShowing im ra wa) (O : Oracle) : Admits O walletSpec im := by
  refine ⟨h.ports, fun t F => ?_, fun s next l inv => ?_⟩
  · rw [h.rounds]
    intro m a
    have k := (h.accepts O t m []).mp a
    have F1 : t.pre.length = 1 := F.1.trans (shown_committed h.store)
    have F2 : t.post.length = 1 := F.2.1.trans (shown_committed h.store)
    refine ⟨_, _, (shows_committed h.store).mpr ⟨k.len, (ra m).r, ?_⟩, (shows_committed h.store).mpr ⟨k.len', (ra m).r', ?_⟩, fun inv => ?_⟩
    · rw [k.pre]; exact single F1
    · rw [k.post]; exact single F2
    · exact ⟨floor_read h.ports (ledger_keeps k.owned.ledger (h.small O _ inv)).1, k.inv⟩
  · obtain ⟨s', l', inv', e⟩ := h.empty O (get next 3)
    refine ⟨s', l', ?_, fun t F hs hs' lv sg => ?_⟩
    · exact ports_iff (by rw [e]; rfl) (by rw [e]; rfl) (by rw [e]; rfl) (by rw [e]; rfl)
    · rw [h.rounds]
      obtain ⟨-, r, p⟩ := (shows_committed h.store).mp hs
      obtain ⟨-, r', p'⟩ := (shows_committed h.store).mp hs'
      refine ⟨wa ⟨r, s, r', s'⟩, h.short _, (h.accepts O t _ []).mpr ?_⟩
      rw [h.reads _ l l']
      refine ⟨l, l', by rw [p]; rfl, by rw [p']; rfl, inv', ?_⟩
      show Owned O _ (look O im.view s) (look O im.view s')
      rw [e]
      refine owned_leaves (h.small O s inv) (fun i k hk => ?_) (fun i k hk g => ?_)
      · have := lv i k hk
        rwa [← looks_four h.ports s] at this
      · have := sg i k hk g
        rwa [← looks_four h.ports s] at this

theorem owned_alike {m : List Tm} {s s' : List W} (u : List W) (x : Alike O walletSpec.ports a b m s s' t t')
    (h : Owned O (a.env O t [] []) (look O a.view s) u) : Owned O (b.env O t' [] []) (look O a.view s) u := by
  obtain ⟨⟨-, -, -, i, o⟩, -, -, g⟩ := x
  refine ⟨fun k hk => ?_, g 3 .guard rfl rfl h.2⟩
  have := h.1 k hk
  show (get u k).toNat < _ ∧ (get t'.inn k).toNat < _ ∧ (get t'.out k).toNat < _ ∧
    Op.on .add .full _ (get t'.inn k) = Op.on .add .full (get u k) (get t'.out k)
  rw [i, o]
  exact this

theorem ByShowing.simulates (A : ByShowing a ra wa) (B : ByShowing b rb wb) {m : List Tm} {tr : Translator}
    (size : tr.sizes.length = 1) (says : ∀ t y cs cs', tr.run O a t [y] cs cs' =
      [wb ⟨(ra y).r, look O m (ra y).s, (ra y).r', look O m (ra y).s'⟩]) (mig : Migrates O a b m) :
    Simulates O walletSpec.ports a b m tr := by
  refine ⟨by rw [B.rounds, size], fun s s' t t' l l' i F F' x ms cs n _ acc cs' _ => ?_⟩
  rw [A.rounds] at n
  match ms, n with
  | [y], _ =>
  have k := (A.accepts O t y cs).mp acc
  have g := owned_alike (look O a.view s') x
  obtain ⟨-, p, q, -⟩ := x
  rw [A.store] at p q
  obtain ⟨r, p, p', one⟩ := p
  obtain ⟨r', q, q', one'⟩ := q
  have e := one _ _ (k.len.trans l.symm) (k.pre.trans (by rw [p]; rfl))
  have e' := one' _ _ (k.len'.trans l'.symm) (k.post.trans (by rw [q]; rfl))
  have i' := k.inv
  have ow := k.owned
  rw [e'.2] at i'
  rw [e.2, e'.2] at ow
  obtain ⟨n, -, v⟩ := mig s l i
  obtain ⟨n', j, v'⟩ := mig s' l' i'
  rw [says, e.1, e.2, e'.1, e'.2]
  refine (B.accepts O t' _ cs').mpr ?_
  rw [B.reads _ n n']
  refine ⟨n, n', by rw [p']; rfl, by rw [q']; rfl, j, ?_⟩
  show Owned O _ (look O b.view (look O m s)) (look O b.view (look O m s'))
  rw [v, v']
  exact g ow

end

/-! ## Programs that write a message of a few words -/

/-- Register 0 becomes the term that register 1 counts to. -/
def pick : List Tm → Nat → Stm
  | [], _ => .skip
  | a :: l, k => .cond (eq (.reg 1) (.lit k)) (.set 0 a) (pick l (k + 1))

def telling (l : List Tm) : Translator := ⟨[l.length], pick l 0⟩

theorem pick_says {O : Oracle} {e : Env} {ρ : Regs} : ∀ (l : List Tm) (k i : Nat), i < l.length → k + l.length < 2 ^ 256 →
    ρ 1 = w (k + i) → ∃ ρ', exec O e (pick l k) ρ = some ρ' ∧ ρ' 0 = get (l.map (val O e ρ)) i
  | [], _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | a :: l, k, 0, _, _, h => by
    have c : val O e ρ (eq (.reg 1) (.lit k)) ≠ 0#256 := by
      rw [val_eq, Ne, bit_zero, Decidable.not_not]
      exact h
    exact ⟨_, exec_yes c, put_same ..⟩
  | a :: l, k, i + 1, h, n, h' => by
    simp only [List.length_cons] at h n
    have c : val O e ρ (eq (.reg 1) (.lit k)) = 0#256 := by
      rw [val_eq, bit_zero]
      intro z
      have z := congrArg BitVec.toNat ((h'.symm.trans z : w (k + (i + 1)) = w k))
      rw [w_small (by omega), w_small (by omega)] at z
      omega
    obtain ⟨ρ', r, s⟩ := pick_says (O := O) (e := e) (ρ := ρ) l (k + 1) i (by omega) (by omega) (by rw [h']; congr 1; omega)
    exact ⟨ρ', (exec_no c).trans r, s⟩

theorem upto_cons {α : Type} (f : Nat → α) : ∀ n, upto f (n + 1) = f 0 :: upto (fun i => f (i + 1)) n
  | 0 => rfl
  | n + 1 => by rw [upto, upto_cons f n]; rfl
theorem upto_get : ∀ l : List W, upto (get l) l.length = l
  | [] => rfl
  | a :: l => (upto_cons _ _).trans (congrArg (a :: ·) (upto_get l))
theorem upto_same {α : Type} {f g : Nat → α} : ∀ {n : Nat}, (∀ i, i < n → f i = g i) → upto f n = upto g n
  | 0, _ => rfl
  | n + 1, h => by rw [upto, upto, upto_same fun i hi => h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self n)]

theorem telling_run {O : Oracle} {im : Impl} {t : Step} {y cs cs' out : List W} {l : List Tm} (n : l.length < 2 ^ 64)
    (h : ∀ ρ, l.map (val O (im.env O t [y, cs] []) ρ) = out) : (telling l).run O im t [y] cs cs' = [out] := by
  have e : out.length = l.length := by rw [← h fun _ => 0#256, List.length_map]
  show [upto ((telling l).say O im t [y] cs [] 0) l.length] = _
  rw [← upto_get out, e]
  refine congrArg (fun x => [x]) (upto_same fun i hi => ?_)
  obtain ⟨ρ', r, s⟩ := pick_says (O := O) (e := im.env O t [y, cs] []) (ρ := put (put (fun _ => 0#256) 0 (w 0)) 1 (w i))
    l 0 i hi (by omega) (by rw [put_same, Nat.zero_add])
  rw [h] at s
  show (match exec O (im.env O t [y, cs] []) (pick l 0) (put (put (fun _ => 0#256) 0 (w 0)) 1 (w i)) with
    | some ρ => ρ 0
    | none => 0#256) = _
  rw [r]
  exact s

/-- Word `i` of the message. -/
def word (i : Nat) : Tm := .msg (.lit 0) (.lit i)

/-- A term over a state, where the state is in the message from word `k` on. -/
def shift (k : Nat) : Tm → Tm
  | .rd _ (.lit i) => word (k + i)
  | .op o z a b => .op o z (shift k a) (shift k b)
  | a => a

/-! ## `laden` -/

/-- `c`, and `n` times more. -/
def again : Nat → Stm → Stm
  | 0, c => c
  | n + 1, c => .seq c (again n c)

theorem again_iff {O : Oracle} {e : Env} {c : Stm} {P : Prop} (h : ∀ ρ, (∃ ρ', exec O e c ρ = some ρ') ↔ P) :
    ∀ n ρ, (∃ ρ', exec O e (again n c) ρ = some ρ') ↔ P
  | 0, ρ => h ρ
  | n + 1, ρ => (seq_iff h (again_iff h n) ρ).trans ⟨fun a => a.1, fun a => ⟨a, a⟩⟩

def laden : Impl := { «sealed» with check := again 2 sealedCheck }

theorem laden_shows : ByShowing laden (fun m => ⟨get m 1, words4 m 2, get m 6, words4 m 7⟩)
    (fun o => showing o.r o.r' o.s o.s') where
  store := rfl
  rounds := rfl
  ports := rfl
  small _ _ := holds_plain.mp
  empty _ k := ⟨gone k, rfl, holds_plain.mpr ⟨zero_small, zero_small, zero_small⟩, rfl⟩
  accepts O t m cs := by
    refine (again_iff (fun ρ => sealed_iff (im := laden) (t := t) (m := m) (cs := cs) ρ) 2 _).trans ⟨fun h => ?_, fun h => ?_⟩
    · exact ⟨rfl, rfl, h.1, h.2.1, holds_plain.mpr ⟨(h.2.2.1 0 (by decide)).1, (h.2.2.1 1 (by decide)).1, (h.2.2.1 2 (by decide)).1⟩, h.2.2⟩
    · exact ⟨h.pre, h.post, h.owned⟩
  reads o h h' := by
    obtain ⟨r, s, r', s'⟩ := o
    show Openings.mk r [get s 0, get s 1, get s 2, get s 3] r' [get s' 0, get s' 1, get s' 2, get s' 3] = _
    rw [← four h, ← four h']
  short _ := show 11 ≤ 65536 by decide

theorem laden_admitted (O : Oracle) : Admits O walletSpec laden := laden_shows.admitted O

/-! ## Three balances in one word -/

/-- The low 64 bits. -/
def low (a : Tm) : Tm := .op .add .word a (.lit 0)

theorem val_low {O : Oracle} {e : Env} {ρ : Regs} (a : Tm) : val O e ρ (low a) = w ((val O e ρ a).toNat % 2 ^ 64) := by
  show w (((val O e ρ a).toNat % 2 ^ 64 + (w 0).toNat % 2 ^ 64) % 2 ^ 64) = _
  rw [show (w 0).toNat = 0 from rfl]
  congr 1
  omega

/-- Balance `i` of the word `x`. -/
def slot (x : W) (i : Nat) : W := w (x.toNat / 2 ^ (64 * i) % 2 ^ 64)

theorem slot_nat (x : W) (i : Nat) : (slot x i).toNat = x.toNat / 2 ^ (64 * i) % 2 ^ 64 :=
  w_small (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))

def part (x i : Tm) : Tm := low (shr x i)

theorem val_part {O : Oracle} {e : Env} {ρ : Regs} {x i : Tm} {n : Nat} (h : (val O e ρ i).toNat = 64 * n) :
    val O e ρ (part x i) = slot (val O e ρ x) n := by
  rw [part, val_low, shr, val, shr_nat, h, Nat.shiftRight_eq_div_pow]
  rfl

def unbox (x k : W) : List W := [slot x 0, slot x 1, slot x 2, k]

theorem unbox_small (x k : W) : Small3 (unbox x k) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · show (slot x _).toNat < _
    rw [slot_nat]
    exact Nat.mod_lt _ (by decide)

/-- Which of the two words has the balances, and which the key. -/
def boxAt (f : Bool) : Nat := if f then 1 else 0
def keyAt (f : Bool) : Nat := if f then 0 else 1

def boxedView (f : Bool) : List Tm :=
  [low (.rd .pre (.lit (boxAt f))), part (.rd .pre (.lit (boxAt f))) (.lit 64), part (.rd .pre (.lit (boxAt f))) (.lit 128),
    .rd .pre (.lit (keyAt f))]
def boxedInv (f : Bool) : Tm := lt (.rd .pre (.lit (boxAt f))) (.lit (2 ^ 192))

theorem look_boxed (O : Oracle) (f : Bool) (s : List W) :
    look O (boxedView f) s = unbox (get s (boxAt f)) (get s (keyAt f)) := by
  have a : (w (boxAt f)).toNat = boxAt f := by cases f <;> rfl
  have b : (w (keyAt f)).toNat = keyAt f := by cases f <;> rfl
  have v : val O (own s) (fun _ => 0#256) (.rd .pre (.lit (boxAt f))) = get s (boxAt f) := congrArg (get s) a
  have k : val O (own s) (fun _ => 0#256) (.rd .pre (.lit (keyAt f))) = get s (keyAt f) := congrArg (get s) b
  have z : w ((get s (boxAt f)).toNat % 2 ^ 64) = slot (get s (boxAt f)) 0 := by
    rw [slot, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  have p : ∀ i n, (w i).toNat = 64 * n →
      val O (own s) (fun _ => 0#256) (part (.rd .pre (.lit (boxAt f))) (.lit i)) = slot (get s (boxAt f)) n := fun i n h =>
    (val_part (i := .lit i) (n := n) h).trans (by rw [v])
  simp only [look, boxedView, List.map, val_low, v, k, z, p 64 1 rfl, p 128 2 rfl, unbox]

theorem holds_boxed {O : Oracle} {f : Bool} {s : List W} : holds O (boxedInv f) s ↔ (get s (boxAt f)).toNat < 2 ^ 192 := by
  rw [holds, boxedInv, lt, val, lt_bit, Ne, bit_zero, Decidable.not_not]
  cases f <;> exact Iff.rfl

/-- `root` commits to words `a` and `a + 1` of the message under word `r`. -/
def opens2 (r a : Nat) (root : Tm) : Stm :=
  .check (eq (.hash (.hash (.hash (word r) (.lit 2)) (word a)) (word (a + 1))) root)

/-- The message is a word, a state, a word, and the state after. -/
def boxedCheck (f : Bool) : Stm :=
  .seq (opens2 0 1 (.rd .pre (.lit 0))) <|
  .seq (opens2 3 4 (.rd .post (.lit 0))) <|
  .seq (.check (lt (word (4 + boxAt f)) (.lit (2 ^ 192)))) <|
  .seq (conserve 3 (fun i => part (word (1 + boxAt f)) (mul (.lit 64) i)) fun i => part (word (4 + boxAt f)) (mul (.lit 64) i)) <|
  signed 0 (word (1 + keyAt f))

def boxed (f : Bool) (n : Nat) : Impl where
  vk := []
  store := .committed
  width := 2
  rounds := 0
  bound := 0
  check := again n (boxedCheck f)
  view := boxedView f
  inv := boxedInv f

def words2 (m : List W) (i : Nat) : List W := [get m i, get m (i + 1)]

theorem two {l : List W} (h : l.length = 2) : l = [get l 0, get l 1] := by
  match l, h with
  | [_, _], _ => rfl

theorem get_words2 (m : List W) (k : Nat) (f : Bool) :
    get (words2 m k) (boxAt f) = get m (k + boxAt f) ∧ get (words2 m k) (keyAt f) = get m (k + keyAt f) := by
  cases f <;> exact ⟨rfl, rfl⟩

section
variable {O : Oracle} {e : Env} {m : List W}

theorem val_word (hm : e.msgs = [m]) {i : Nat} (hi : i < 100) (ρ : Regs) : val O e ρ (word i) = get m i := by
  simp only [word, val, hm, w_small (show i < 2 ^ 256 by omega)]
  rfl

theorem opens2_iff (hm : e.msgs = [m]) {r a : Nat} (hr : r < 90) (ha : a < 90) {root : Tm} {c : W}
    (hc : ∀ ρ, val O e ρ root = c) (ρ : Regs) :
    (∃ ρ', exec O e (opens2 r a root) ρ = some ρ') ↔ absorb O (get m r) (words2 m a) = c :=
  check_iff (fun ρ => by
    simp only [val, val_word hm (show r < 100 by omega), val_word hm (show a < 100 by omega),
      val_word hm (show a + 1 < 100 by omega)]
    rfl) hc ρ

theorem reads_box (hm : e.msgs = [m]) {k : Nat} (hk : k < 100) (key : W) :
    Reads O e (fun i => part (word k) (mul (.lit 64) i)) (unbox (get m k) key) 3 := by
  intro ρ i h
  generalize hi : (val O e ρ i).toNat = n at h ⊢
  have : (val O e ρ (mul (.lit 64) i)).toNat = 64 * n := by
    simp only [mul, val, mul_nat, hi, w_small (show 64 < 2 ^ 256 by decide)]
    omega
  rw [val_part this, val_word hm hk]
  match n, h with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl

theorem boxed_iff {f : Bool} (hm : e.msgs = [m]) (ρ : Regs) : (∃ ρ', exec O e (boxedCheck f) ρ = some ρ') ↔
    absorb O (get m 0) (words2 m 1) = get (e.tape .pre) 0 ∧ absorb O (get m 3) (words2 m 4) = get (e.tape .post) 0 ∧
      (get m (4 + boxAt f)).toNat < 2 ^ 192 ∧ Owned O e (unbox (get m (1 + boxAt f)) (get m (1 + keyAt f)))
        (unbox (get m (4 + boxAt f)) (get m (4 + keyAt f))) := by
  have b : boxAt f < 2 := by cases f <;> decide
  have k : keyAt f < 2 := by cases f <;> decide
  refine seq_iff (opens2_iff hm (by decide) (by decide) fun _ => rfl) (seq_iff (opens2_iff hm (by decide) (by decide) fun _ => rfl)
    (seq_iff (fun ρ => ?_) (seq_iff (fun _ => conserve_iff (reads_box hm (by omega) _) (reads_box hm (by omega) _) (by decide) (by decide))
      (fun _ => signed_iff (o := 0) (by decide) (val_word hm (by omega)))))) ρ
  have v : val O e ρ (lt (word (4 + boxAt f)) (.lit (2 ^ 192))) = bit ((get m (4 + boxAt f)).toNat < 2 ^ 192) := by
    rw [lt, val, lt_bit, val_word hm (by omega)]
    rfl
  constructor
  · rintro ⟨_, h⟩
    have h := (exec_check.mp h).1
    rwa [v, Ne, bit_zero, Decidable.not_not] at h
  · intro h
    exact ⟨ρ, exec_check.mpr ⟨by rwa [v, Ne, bit_zero, Decidable.not_not], rfl⟩⟩

end

theorem boxed_shows (f : Bool) (n : Nat) : ByShowing (boxed f n) (fun m => ⟨get m 0, words2 m 1, get m 3, words2 m 4⟩)
    (fun o => [o.r, get o.s 0, get o.s 1, o.r', get o.s' 0, get o.s' 1]) where
  store := rfl
  rounds := rfl
  ports := rfl
  small O s _ := by
    show Small3 (look O (boxedView f) s)
    rw [look_boxed]
    exact unbox_small ..
  empty O k := by
    have z : unbox 0#256 k = gone k := rfl
    cases f
    · exact ⟨[0#256, k], rfl, holds_boxed.mpr (show 0 < 2 ^ 192 by decide), (look_boxed O false _).trans z⟩
    · exact ⟨[k, 0#256], rfl, holds_boxed.mpr (show 0 < 2 ^ 192 by decide), (look_boxed O true _).trans z⟩
  accepts O t m cs := by
    refine (again_iff (fun ρ => boxed_iff (e := (boxed f n).env O t [m] cs) (m := m) rfl ρ) n _).trans ?_
    have a := look_boxed O f (words2 m 1)
    have b := look_boxed O f (words2 m 4)
    rw [(get_words2 m 1 f).1, (get_words2 m 1 f).2] at a
    rw [(get_words2 m 4 f).1, (get_words2 m 4 f).2] at b
    refine ⟨fun h => ⟨rfl, rfl, h.1, h.2.1, holds_boxed.mpr ?_, ?_⟩, fun h => ⟨h.pre, h.post, ?_, ?_⟩⟩
    · rw [(get_words2 m 4 f).1]
      exact h.2.2.1
    · show Owned O _ (look O (boxedView f) (words2 m 1)) (look O (boxedView f) (words2 m 4))
      rw [a, b]
      exact h.2.2.2
    · have := holds_boxed.mp h.inv
      rwa [(get_words2 m 4 f).1] at this
    · have : Owned O _ (look O (boxedView f) (words2 m 1)) (look O (boxedView f) (words2 m 4)) := h.owned
      rw [a, b] at this
      exact this
  reads o h h' := by
    obtain ⟨r, s, r', s'⟩ := o
    show Openings.mk r [get s 0, get s 1] r' [get s' 0, get s' 1] = _
    rw [← two h, ← two h']
  short _ := show 6 ≤ 65536 by decide

def packed : Impl := boxed false 1
def flipped : Impl := boxed true 0

theorem packed_admitted (O : Oracle) : Admits O walletSpec packed := (boxed_shows false 1).admitted O
theorem flipped_admitted (O : Oracle) : Admits O walletSpec flipped := (boxed_shows true 0).admitted O

/-! ## There and back -/

def packing : List Tm :=
  [add (.rd .pre (.lit 0)) (add (mul (.rd .pre (.lit 1)) (.lit (2 ^ 64))) (mul (.rd .pre (.lit 2)) (.lit (2 ^ 128)))),
    .rd .pre (.lit 3)]
def flipping : List Tm := [.rd .pre (.lit 1), .rd .pre (.lit 0)]

/-- The balances of `s` in one word. -/
def box (s : List W) : W :=
  Op.on .add .full (get s 0) (Op.on .add .full (Op.on .mul .full (get s 1) (w (2 ^ 64))) (Op.on .mul .full (get s 2) (w (2 ^ 128))))

theorem box_nat {s : List W} (h : Small3 s) :
    (box s).toNat = (get s 0).toNat + ((get s 1).toNat * 2 ^ 64 + (get s 2).toNat * 2 ^ 128) := by
  obtain ⟨a, b, c⟩ := h
  rw [box, add_nat, add_nat, mul_nat, mul_nat, w_small (show 2 ^ 64 < 2 ^ 256 by decide), w_small (show 2 ^ 128 < 2 ^ 256 by decide)]
  omega

theorem look_packing (O : Oracle) (s : List W) : look O packing s = [box s, get s 3] := rfl
theorem look_flipping (O : Oracle) (s : List W) : look O flipping s = [get s 1, get s 0] := rfl

theorem box_lt {s : List W} (h : Small3 s) : (box s).toNat < 2 ^ 192 := by
  rw [box_nat h]
  obtain ⟨a, b, c⟩ := h
  omega

theorem unbox_box {s : List W} (h : Small3 s) (k : W) : unbox (box s) k = [get s 0, get s 1, get s 2, k] := by
  have n := box_nat h
  obtain ⟨a, b, c⟩ := h
  have e : slot (box s) 0 = get s 0 ∧ slot (box s) 1 = get s 1 ∧ slot (box s) 2 = get s 2 := by
    refine ⟨?_, ?_, ?_⟩ <;>
    · apply BitVec.eq_of_toNat_eq
      rw [slot_nat, n]
      simp only [Nat.reduceMul, Nat.reducePow]
      omega
  rw [unbox, e.1, e.2.1, e.2.2]

theorem box_unbox {x : W} (h : x.toNat < 2 ^ 192) (k : W) : box (unbox x k) = x := by
  apply BitVec.eq_of_toNat_eq
  rw [box_nat (unbox_small x k)]
  show (slot x 0).toNat + ((slot x 1).toNat * _ + (slot x 2).toNat * _) = _
  rw [slot_nat, slot_nat, slot_nat]
  simp only [Nat.reduceMul, Nat.reducePow] at h ⊢
  omega

theorem plain_to_packed (O : Oracle) (old : Impl) (h : old.view = plainView ∧ old.inv = plainInv) :
    Migrates O old packed packing := fun s _ i => by
  rw [h.2] at i
  have small := holds_plain.mp i
  rw [h.1, look_packing]
  exact ⟨rfl, holds_boxed.mpr (box_lt small), (look_boxed O false _).trans (unbox_box small _)⟩

theorem boxed_to_laden (O : Oracle) (f : Bool) (n : Nat) : Migrates O (boxed f n) laden (boxedView f) := fun s _ _ => by
  rw [look_boxed]
  exact ⟨rfl, holds_plain.mpr (unbox_small ..), (look_boxed O f s).symm⟩

theorem flipped_to_laden (O : Oracle) : Migrates O flipped laden (boxedView true) := boxed_to_laden O true 0
theorem laden_to_sealed (O : Oracle) : Migrates O laden «sealed» plainView := plain_to_plain O _ _ ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl⟩

theorem flips (O : Oracle) (f : Bool) (n k : Nat) : Migrates O (boxed f n) (boxed (!f) k) flipping := fun s _ i => by
  have i := holds_boxed.mp i
  rw [look_flipping]
  refine ⟨rfl, holds_boxed.mpr ?_, (look_boxed O (!f) _).trans (.trans ?_ (look_boxed O f s).symm)⟩ <;> cases f <;>
    first | exact i | rfl

def ladenToPacked : Rewrite where
  map := packing
  back := boxedView false
  wit := telling (word 1 :: packing.map (shift 2) ++ word 6 :: packing.map (shift 7))
  witBack := telling (.lit 0 :: word 0 :: (boxedView false).map (shift 1) ++ word 3 :: (boxedView false).map (shift 4))

def packedToFlipped : Rewrite where
  map := flipping
  back := flipping
  wit := telling (word 0 :: flipping.map (shift 1) ++ word 3 :: flipping.map (shift 4))
  witBack := telling (word 0 :: flipping.map (shift 1) ++ word 3 :: flipping.map (shift 4))

theorem laden_to_packed (O : Oracle) : ParetoOptimizes O walletSpec.ports laden packed ladenToPacked := by
  have m := plain_to_packed O laden ⟨rfl, rfl⟩
  refine ⟨rfl, ⟨m, boxed_to_laden O false 1⟩, ⟨fun s l i => ?_, fun s l i => ?_⟩,
    laden_shows.simulates (boxed_shows false 1) rfl (fun _ _ _ _ => telling_run (by decide) fun _ => rfl) m,
    (boxed_shows false 1).simulates laden_shows rfl (fun _ _ _ _ => telling_run (by decide) fun _ => rfl) (boxed_to_laden O false 1)⟩
  · show look O (boxedView false) (look O packing s) = s
    rw [look_boxed, look_packing]
    exact (unbox_box (holds_plain.mp i) _).trans (four l).symm
  · show look O packing (look O (boxedView false) s) = s
    rw [look_boxed, look_packing]
    show [box (unbox (get s 0) (get s 1)), get s 1] = s
    rw [box_unbox (show (get s 0).toNat < _ from holds_boxed.mp i)]
    exact (two l).symm

theorem packed_to_flipped (O : Oracle) : ParetoOptimizes O walletSpec.ports packed flipped packedToFlipped :=
  ⟨rfl, ⟨flips O false 1 0, flips O true 0 1⟩, ⟨fun _ l _ => (two l).symm, fun _ l _ => (two l).symm⟩,
    (boxed_shows false 1).simulates (boxed_shows true 0) rfl (fun _ _ _ _ => telling_run (by decide) fun _ => rfl) (flips O false 1 0),
    (boxed_shows true 0).simulates (boxed_shows false 1) rfl (fun _ _ _ _ => telling_run (by decide) fun _ => rfl) (flips O true 0 1)⟩

/-! ## Crossing both at once -/

theorem plain_to_flipped (O : Oracle) (old : Impl) (h : old.view = plainView ∧ old.inv = plainInv) :
    MigratesThrough O old flipped [packing, flipping] :=
  lazy_migration_compose (lazy_migration_compose (nothing_waits O old) (plain_to_packed O old h)) (flips O false 1 0)

/-- Is shown the word and the state. -/
def openly : Checker where
  vk := []
  rounds := 0
  bound := 0
  check := .seq (opens 0 (fun i => .msg (.lit 0) (add (.lit 1) i)) (.rd .pre (.lit 0))) <|
    .check (eq (.hash (.hash (.hash (word 0) (.lit 2)) (word 4)) (shift 1 (packing.headD (.lit 0)))) (.rd .post (.lit 0)))

theorem openly_settles (O : Oracle) : Settles O 4 [packing, flipping] openly := fun x m h => by
  obtain ⟨a, b⟩ := (seq_iff (opens_iff (e := openly.env O x [m] []) (m := m) rfl 0 1 (by decide) (by decide) fun _ => rfl)
    (check_iff (x := absorb O (get m 0) (through O [packing, flipping] (words4 m 1))) (fun _ => rfl) fun _ => rfl) _).mp h
  exact ⟨get m 0, words4 m 1, ⟨rfl, a.symm⟩, b.symm⟩

/-- Asks external verifier 4, and the message is its proof. -/
def asking : Checker where
  vk := []
  rounds := 0
  bound := 0
  check := .check (eq (.ext 4 (ctxCell 4) (word 0)) (.lit 1))

/-- **Assumption**: external verifier 4 is right about the two maps: it accepts only when the second root is that of
what they make of the words under the first, under the same word. -/
def Verifier4Right (O : Oracle) : Prop := RightAcross O (ctor_nf% 4) (ctor_nf% 4) (ctor_nf% [packing, flipping])

theorem asking_settles (O : Oracle) (right : Verifier4Right O) : Settles O 4 [packing, flipping] asking := fun x m h =>
  right x (get m 0) ((check_iff (e := asking.env O x [m] []) (x := O.ext (w 4) (x.digest O) (get m 0)) (fun _ => rfl)
    (fun _ => rfl) _).mp h)

theorem sealed_by_asking (O : Oracle) (right : Verifier4Right O) : MigratesBy O «sealed» flipped asking :=
  migratesBy_of_settles ⟨rfl, rfl⟩ (plain_to_flipped O _ ⟨rfl, rfl⟩) (asking_settles O right) fun _ _ => rfl

/-- Believes everybody. Where no hash is 1, the root 1 has no state under it, and this lets it stand for one. -/
def credulous : Checker := ⟨[], 0, 0, .skip⟩

theorem credulous_refuted (h : ∀ O, MigratesBy O «sealed» flipped credulous) : False := by
  obtain ⟨r, s, -, -, ⟨l, e⟩, -⟩ := (h nothing).2 ⟨0#256, 0#256, w 1, w 1⟩ [] ⟨_, rfl⟩
  rw [four l] at e
  exact one_ne e

end Pq
