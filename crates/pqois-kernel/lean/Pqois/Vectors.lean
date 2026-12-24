import Pqois.Codes
/-! What the tests need to compare the crate's interpreter with the theory's, by the kernels. -/
namespace Pq

/-- Some functions. The interpreter runs under the same. -/
def toy : Oracle where
  hash a b := w (a.toNat * 3 + b.toNat * 5 + (a.toNat ^^^ (b.toNat >>> 7)) + 1)
  ext k a b := w (k.toNat + a.toNat * 7 + b.toNat)

/-- Register `r` after a run, and `2^256 - 1` if the program rejects. -/
def outcome (tapes : List (List W)) (msgs : List (List W)) (s : Stm) (r : Nat) : W :=
  let t := fun i => tapes.getD i []
  let e : Env := ⟨(fun | .vk => t 0 | .pre => t 1 | .post => t 2 | .inn => t 3 | .out => t 4 | .ctx => t 5
    | .auth => t 6 | .chal => t 7), msgs⟩
  match exec toy e s (fun _ => 0#256) with
  | some ρ => ρ r
  | none => w (2 ^ 256 - 1)

end Pq
