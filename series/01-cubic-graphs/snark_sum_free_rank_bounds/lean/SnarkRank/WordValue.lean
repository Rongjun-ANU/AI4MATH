import Lean
/-! Name an intermediate natural numeral computed by kernel reduction.
Every use in a proof is justified by a separate equality theorem. No external
evaluator, solver or unchecked equation is used.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. December 13, 2026. -/
namespace SnarkRank.Search.Packed
open Lean Elab Command Term
elab "word_value " id:ident " := " t:term : command => do
  let e ← liftTermElabM do
    let a ← elabTermAndSynthesize t (some (mkConst ``Nat))
    instantiateMVars a
  let name := (← getCurrNamespace) ++ id.getId
  let .ok (.lit (.natVal val)) := Kernel.whnf (← getEnv) {} e
    | throwError "Expected a closed binary word"
  liftCoreM <| addDecl (.defnDecl {
    name, levelParams := [], type := mkConst ``Nat, value := mkRawNatLit val,
    hints := .abbrev, safety := .safe })

end SnarkRank.Search.Packed
