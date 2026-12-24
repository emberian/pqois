import Pqois.Batched
/-!
# A change that nobody has to sign for

`wordy` goes over the ledger rule twice, and has the prover say what the step's digest is. `clear` does the
same with less.
-/
set_option autoImplicit false

namespace Pq

def wordy : Impl :=
  { clear with
    check := .seq (.check (eq (.msg (.lit 0) (.lit 0)) (ctxCell 5))) <|
      .seq (ledger (.rd .pre) (.rd .post)) (ledger (.rd .pre) (.rd .post)) }

section
variable {O : Oracle} {e : Env}

/-- The first word of the first message. -/
def said (e : Env) : W := get ((entry e.msgs 0).getD []) 0

theorem check_iff {a b : Tm} {x y : W} (ha : ∀ ρ, val O e ρ a = x) (hb : ∀ ρ, val O e ρ b = y) (ρ : Regs) :
    (∃ ρ', exec O e (.check (eq a b)) ρ = some ρ') ↔ x = y := by
  constructor
  · rintro ⟨_, h⟩
    have := (check_eq.mp h).1
    rwa [ha, hb] at this
  · intro h
    exact ⟨ρ, check_eq.mpr ⟨by rw [ha, hb]; exact h, rfl⟩⟩

theorem ledger_open (ρ : Regs) :
    (∃ ρ', exec O e (ledger (.rd .pre) (.rd .post)) ρ = some ρ') ↔ Ledger O e (e.tape .pre) (e.tape .post) :=
  ledger_iff reads_pre reads_post ρ

theorem wordy_iff (ρ : Regs) : (∃ ρ', exec O e wordy.check ρ = some ρ') ↔
    said e = get (e.tape .ctx) 5 ∧ Ledger O e (e.tape .pre) (e.tape .post) ∧ Ledger O e (e.tape .pre) (e.tape .post) :=
  seq_iff (check_iff (fun _ => rfl) (fun _ => rfl)) (seq_iff ledger_open ledger_open) ρ

end

theorem wordy_admitted (O : Oracle) : Admits O walletSpec wordy :=
  ⟨rfl, fun t F m h => clear_keeps (im := wordy) (ms := [m]) (cs := []) (ρ := fun _ => 0#256) F rfl
      ((ledger_open _).mpr ((wordy_iff _).mp h).2.1), fun s next _ inv => by
    refine ⟨gone (get next 3), rfl, gone_left O s next, fun t _ hs hs' l a => ⟨[digest O .opened t], show 1 ≤ 65536 by decide, ?_⟩⟩
    have : Ledger O (wordy.env O t [[digest O .opened t]] []) t.pre t.post := by
      rw [show t.pre = s from hs.2, show t.post = _ from hs'.2]
      exact (owned_leaves (holds_plain.mp inv) l a).ledger
    exact (wordy_iff _).mpr ⟨rfl, this, this⟩⟩

/-- The ledger rule says the same of steps that are alike. -/
theorem ledger_alike {O : Oracle} {a b : Impl} {t t' : Step} {s s' : List W} {m : List Tm} {ms ms' : List (List W)}
    {cs cs' : List W} (v : a.view = plainView) (x : Alike O walletSpec.ports a b m s s' t t')
    (h : Ledger O (a.env O t ms cs) s s') : Ledger O (b.env O t' ms' cs') s s' := by
  obtain ⟨⟨-, -, -, i, o⟩, -, -, g⟩ := x
  have g := g 3 .guard rfl rfl
  rw [v] at g
  refine ⟨fun k hk => ?_, h.2.imp (fun h => ?_) g⟩
  · have := h.1 k hk
    show (get s' k).toNat < _ ∧ (get t'.inn k).toNat < _ ∧ (get t'.out k).toNat < _ ∧
      Op.on .add .full (get s k) (get t'.inn k) = Op.on .add .full (get s' k) (get t'.out k)
    rw [i, o]
    exact this
  · show (get t'.out 0 = _ ∧ get t'.out 1 = _ ∧ get t'.out 2 = _) ∧ _
    rw [o]
    exact h

theorem look_four (O : Oracle) {s : List W} (h : s.length = 4) : look O plainView s = s := (four h).symm

/-- Steps that are alike between states that are kept as they are show the same states. -/
theorem same_shown {O : Oracle} {a b : Impl} {t t' : Step} {s s' : List W} (o : a.store = .opened)
    (h : s.length = 4) (h' : s'.length = 4) (x : Alike O walletSpec.ports a b plainView s s' t t') :
    (t.pre = s ∧ t.post = s') ∧ t'.pre = s ∧ t'.post = s' := by
  obtain ⟨-, p, q, -⟩ := x
  rw [o] at p q
  exact ⟨⟨p.1, q.1⟩, p.2.trans (look_four O h), q.2.trans (look_four O h')⟩

def wordyToClear : Rewrite := ⟨plainView, plainView, ⟨[0], .skip⟩, ⟨[1], .set 0 (ctxCell 5)⟩⟩

theorem wordy_to_clear (O : Oracle) : ParetoOptimizes O walletSpec.ports wordy clear wordyToClear := by
  refine ⟨rfl, ⟨plain_to_plain O _ _ ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl⟩, plain_to_plain O _ _ ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl⟩⟩,
    ⟨fun s h _ => ?_, fun s h _ => ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩⟩
  · exact (congrArg (look O plainView) (look_four O h)).trans (look_four O h)
  · exact (congrArg (look O plainView) (look_four O h)).trans (look_four O h)
  · intro s s' t t' h h' _ _ _ x ms cs _ _ a cs' _
    obtain ⟨⟨p, q⟩, p', q'⟩ := same_shown rfl h h' x
    have a := ((wordy_iff _).mp a).2.1
    rw [show (wordy.env O t ms cs).tape .pre = s from p, show (wordy.env O t ms cs).tape .post = s' from q] at a
    refine (ledger_open _).mpr ?_
    show Ledger O _ t'.pre t'.post
    rw [p', q']
    exact ledger_alike rfl x a
  · intro s s' t t' h h' _ _ _ x ms cs _ _ a cs' _
    obtain ⟨⟨p, q⟩, p', q'⟩ := same_shown rfl h h' x
    have a := (ledger_open _).mp a
    rw [show (clear.env O t ms cs).tape .pre = s from p, show (clear.env O t ms cs).tape .post = s' from q] at a
    have l : Ledger O (wordy.env O t' (wordyToClear.witBack.run O clear t ms cs cs') cs') t'.pre t'.post := by
      rw [p', q']
      exact ledger_alike rfl x a
    refine (wordy_iff _).mpr ⟨?_, l, l⟩
    show digest O .opened t = digest O .opened t'
    obtain ⟨⟨c, n, b, i, o⟩, -⟩ := x
    simp only [digest, c, n, b, i, o, p, q, p', q']

end Pq
