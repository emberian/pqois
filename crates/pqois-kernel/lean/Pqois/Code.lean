import Lean
/-!
`ctor_nf% e` is the value of `e` written with constructors and numerals alone. The chain reads a program
off such a term, and refuses any other. Nothing rests on this elaborator: the chain's reader sees the term.
-/
open Lean Meta Elab Term

namespace Pq

unsafe def natValueUnsafe (e : Expr) : MetaM Nat := evalExpr Nat (mkConst ``Nat) e
@[implemented_by natValueUnsafe] opaque natValue (e : Expr) : MetaM Nat

partial def ctorNF (e : Expr) : MetaM Expr := do
  if (← whnfD (← inferType e)).isConstOf ``Nat then return mkRawNatLit (← natValue e)
  let e ← whnfD e
  let some c ← isConstructorApp? e | throwError "not a constructor term: {e}"
  let args := e.getAppArgs
  let params ← (args.extract 0 c.numParams).mapM instantiateMVars
  let fields ← (args.extract c.numParams args.size).mapM ctorNF
  return mkAppN e.getAppFn (params ++ fields)

elab "ctor_nf% " t:term : term <= ty => do
  let e ← elabTermEnsuringType t ty
  synthesizeSyntheticMVarsNoPostponing
  ctorNF (← instantiateMVars e)

end Pq
