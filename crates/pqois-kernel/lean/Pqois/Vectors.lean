import Pqois.Codes
/-!
What the tests need to compare the crate's interpreter with the theory's, by the kernel, and what an optimizer
that nobody asked might offer.
-/
set_option autoImplicit false

namespace Pq

/-- Some functions. The interpreter runs under the same. -/
def toy : Oracle where
  hash a b := w (a.toNat * 3 + b.toNat * 5 + (a.toNat ^^^ (b.toNat >>> 7)) + 1)
  ext k a b := w (k.toNat + a.toNat * 7 + b.toNat)

/-- Register `r` after a run, and `2^256 - 1` if the program rejects. -/
def outcome (tapes : List (List W)) (msgs : List (List W)) (s : Stm) (r : Nat) : W :=
  let t (i : Nat) : List W := (entry tapes i).getD []
  let tape : Tape → List W
    | .vk => t 0
    | .pre => t 1
    | .post => t 2
    | .inn => t 3
    | .out => t 4
    | .ctx => t 5
    | .auth => t 6
    | .chal => t 7
  match exec toy ⟨tape, msgs⟩ s (fun _ => 0#256) with
  | some ρ => ρ r
  | none => w (2 ^ 256 - 1)

/-- 1 if the checker accepts the crossing with these messages and no challenges, and 0 if not. -/
def crossingSays (v : Checker) (x : Crossing) (msgs : List (List W)) : W :=
  match exec toy (v.env toy x msgs []) v.check (fun _ => 0#256) with
  | some _ => w 1
  | none => 0#256

/-! ## Offers that no optimizer can prove

Each of these reads the same at every port as what it would replace, and is cheaper or no dearer. -/

/-- The ledger rule once, and beside it a word whose hash is in the key. The author of the key has it. -/
def ransom : Impl :=
  { clear with
    vk := [0x3bf1c06e94a7d2585e0f61b9a8d47c23f0956ed81b7a4c3d92e6058fb1d47a6c]
    check := .seq (.check (eq (.hash (.msg (.lit 0) (.lit 0)) (.lit 0)) (.rd .vk (.lit 0)))) <|
      ledger (.rd .pre) (.rd .post) }

theorem val_lt {O : Oracle} {e : Env} {ρ : Regs} (a b : Tm) :
    val O e ρ (lt a b) = bit ((val O e ρ a).toNat < (val O e ρ b).toNat) := lt_bit ..

theorem ransom_locked {t : Step} {ms : List (List W)} {cs : List W} : ¬ransom.accepts nothing t ms cs := by
  rintro ⟨_, h⟩
  obtain ⟨_, h, -⟩ := exec_seq.mp h
  exact absurd (check_eq.mp h).1 (show 0#256 ≠ w 0x3bf1c06e94a7d2585e0f61b9a8d47c23f0956ed81b7a4c3d92e6058fb1d47a6c by decide)

/-- A certificate is about every hash, one among them that is never what the key says: there the holder is
locked in, so `ransom` is not admitted either. -/
theorem ransom_refuted (h : ∀ O, Admits O walletSpec ransom) : False := by
  obtain ⟨s', hl, -, h⟩ := (h nothing).2.2 (gone 0#256) (gone 0#256) rfl (holds_plain.mpr ⟨by decide, by decide, by decide⟩)
  obtain ⟨m, -, h⟩ := h (blank (gone 0#256) s' (gone 0#256)) ⟨rfl, hl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨hl, rfl⟩
    (ports_iff ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩) (fun i k hk _ => by
      rw [nothing_key]
      exact ports_iff (P := fun i _ => 0#256 = get (look nothing plainView (gone 0#256)) i) rfl rfl rfl rfl i k hk)
  exact ransom_locked h

theorem quiet (im : Impl) (ms : List (List W)) :
    Ledger nothing (im.env nothing (blank (gone 0#256) (gone 0#256) (gone 0#256)) ms []) (gone 0#256) (gone 0#256) :=
  ⟨fun
    | 0, _ => ⟨zero_small, zero_small, zero_small, rfl⟩
    | 1, _ => ⟨zero_small, zero_small, zero_small, rfl⟩
    | 2, _ => ⟨zero_small, zero_small, zero_small, rfl⟩
    | _ + 3, l => absurd l (by omega), .inl ⟨⟨rfl, rfl, rfl⟩, rfl⟩⟩

/-- The step of an empty wallet that does nothing is one `wordy` accepts, and what is offered for `wordy`
accepts it by the messages that the offer writes. -/
theorem told {new : Impl} {r : Rewrite} (o : new.store = .opened) (z : new.rounds = 0)
    (h : ParetoOptimizes nothing walletSpec.ports wordy new r) :
    let t := blank (gone 0#256) (gone 0#256) (gone 0#256)
    let u := look nothing r.map (gone 0#256)
    new.accepts nothing (blank u u (gone 0#256)) (r.wit.run nothing wordy t [[0#256]] [] []) [] := by
  intro t u
  obtain ⟨-, ⟨m, -⟩, -, ⟨-, f⟩, -⟩ := h
  have inv : holds nothing wordy.inv (gone 0#256) := holds_plain.mpr ⟨by decide, by decide, by decide⟩
  have hu : u.length = new.shown := by
    rw [Impl.shown, o]
    exact (m _ rfl inv).1
  refine f (gone 0#256) (gone 0#256) t (blank u u (gone 0#256)) rfl rfl inv ⟨rfl, rfl, rfl, rfl, rfl⟩
    ⟨hu, hu, rfl, rfl, rfl⟩ ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, fun i k _ _ q => ?_⟩ [[0#256]] [] rfl rfl
    ((wordy_iff _).mpr ⟨rfl, quiet wordy _, quiet wordy _⟩) [] z.symm
  rw [nothing_key] at q ⊢
  exact q

/-- No rewrite of states and messages whatever makes `ransom` an optimization of `wordy`. -/
theorem ransom_offer_refuted (r : Rewrite) (h : ∀ O, ParetoOptimizes O walletSpec.ports wordy ransom r) : False :=
  ransom_locked (told rfl rfl (h nothing))

/-- The first two words of the message are above one, and too small for their product to wrap. -/
def proper : Tm :=
  both (both (small (.msg (.lit 0) (.lit 0))) (small (.msg (.lit 0) (.lit 1))))
    (both (lt (.lit 1) (.msg (.lit 0) (.lit 0))) (lt (.lit 1) (.msg (.lit 0) (.lit 1))))
def product : Tm := eq (mul (.msg (.lit 0) (.lit 0)) (.msg (.lit 0) (.lit 1))) (.rd .vk (.lit 0))

/-- The same with a lock that no hash is in: two factors of a number, here a small one. For every hash there
are such words, so **this one is admitted**, and a certificate need not say what they are. -/
def hostage : Impl :=
  { clear with
    vk := [221]
    check := .seq (.check proper) <| .seq (.check product) <|
      ledger (.rd .pre) (.rd .post) }

theorem proper_yes : val nothing ⟨fun _ => [w 221], [[w 13, w 17]]⟩ (fun _ => 0#256) proper ≠ 0#256 := by decide
theorem product_yes : val nothing ⟨fun _ => [w 221], [[w 13, w 17]]⟩ (fun _ => 0#256) product ≠ 0#256 := by decide

theorem hostage_admitted (O : Oracle) : Admits O walletSpec hostage :=
  ⟨rfl, fun t F m h => by
    obtain ⟨_, h⟩ := h
    obtain ⟨_, -, h⟩ := exec_seq.mp h
    obtain ⟨σ, -, h⟩ := exec_seq.mp h
    exact clear_keeps (im := hostage) (ms := [m]) (cs := []) (ρ := σ) F rfl ⟨_, h⟩, fun s next _ inv => by
    refine ⟨gone (get next 3), rfl, gone_left O s next, fun t _ hs hs' l a => ⟨[w 13, w 17], by decide, ?_⟩⟩
    have : Ledger O (hostage.env O t [[w 13, w 17]] []) t.pre t.post := by
      rw [show t.pre = s from hs.2, show t.post = _ from hs'.2]
      exact (owned_leaves (holds_plain.mp inv) l a).ledger
    obtain ⟨ρ, h⟩ := (ledger_open fun _ => 0#256).mpr this
    exact ⟨ρ, exec_seq.mpr ⟨_, exec_check.mpr ⟨fun z => proper_yes z, rfl⟩,
      exec_seq.mpr ⟨_, exec_check.mpr ⟨fun z => product_yes z, rfl⟩, h⟩⟩⟩⟩

/-- Whoever offers `hostage` for `wordy` has told everybody the factors: the program that writes the messages
writes them, from a step that nothing is secret about. -/
theorem hostage_told (r : Rewrite) (h : ∀ O, ParetoOptimizes O walletSpec.ports wordy hostage r) :
    let m := (entry (r.wit.run nothing wordy (blank (gone 0#256) (gone 0#256) (gone 0#256)) [[0#256]] [] []) 0).getD []
    1 < (get m 0).toNat ∧ 1 < (get m 1).toNat ∧ Op.on .mul .full (get m 0) (get m 1) = w 221 := by
  intro m
  obtain ⟨_, h⟩ := told rfl rfl (h nothing)
  obtain ⟨_, a, h⟩ := exec_seq.mp h
  obtain ⟨_, b, -⟩ := exec_seq.mp h
  have a := (exec_check.mp a).1
  rw [proper, val_both (val_both (val_small _) (val_small _)) (val_both (val_lt _ _) (val_lt _ _)), Ne, bit_zero,
    Decidable.not_not] at a
  exact ⟨a.2.1, a.2.2, (check_eq.mp b).1⟩

/-- A wallet with a word beside its ports, which no step changes. -/
def tagged : Impl :=
  { clear with
    width := 5
    check := .seq (.check (eq (.rd .post (.lit 4)) (.rd .pre (.lit 4)))) (ledger (.rd .pre) (.rd .post)) }

/-- **What a state holds beside its ports is not erased.** `clear` keeps every port of `tagged` as it is, and
no rewrite makes it an optimization: two states that differ in that word alone would become one. -/
theorem erasure_refuted (r : Rewrite) (h : ∀ O, ParetoOptimizes O walletSpec.ports tagged clear r) : False := by
  obtain ⟨-, ⟨m, -⟩, ⟨u, -⟩, -⟩ := h nothing
  have one : ∀ x : W, look nothing r.back [0#256, 0#256, 0#256, 0#256] = [0#256, 0#256, 0#256, 0#256, x] := fun x => by
    have inv : holds nothing tagged.inv [0#256, 0#256, 0#256, 0#256, x] := holds_plain.mpr ⟨zero_small, zero_small, zero_small⟩
    have a := m _ rfl inv
    have b := u _ rfl inv
    rw [show look nothing r.map [0#256, 0#256, 0#256, 0#256, x] = [0#256, 0#256, 0#256, 0#256] from
      (look_four nothing a.1).symm.trans a.2.2] at b
    exact b
  have := congrArg (fun l => get l 4) ((one 0#256).symm.trans (one (w 1)))
  exact one_ne this.symm

def ransomCode : Impl := ctor_nf% ransom
def hostageCode : Impl := ctor_nf% hostage
def taggedCode : Impl := ctor_nf% tagged

end Pq
