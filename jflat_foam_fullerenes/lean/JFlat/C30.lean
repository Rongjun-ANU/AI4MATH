/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Checks

namespace JFlat

def cGeneric : Quad := ⟨78,144,60,54⟩

def c30UnitFromRotation : Option Square := do
  guard (markedOK && fieldOK)
  let src ← makeInput c30 15
  let d := degrees src.bases
  let f ← buildForms src src.bases
  let u := square f.unitGram f.unitPaired
  let (g,p) ← fiber d u.g u.p
  guard (admissibleAtSource d u.d && g == f.gram && p == f.paired)
  guard ((Array.range 4).all fun j =>
    specialize u.d[j]! d[j]! d[(j+1)%4]! shift[j]! == (square g p).d[j]!)
  return u
where
  admissibleAtSource (d : Degrees) (m : Maps) : Bool :=
    (List.range 4).all fun j => supported m[j]! d[j]! d[(j+1)%4]! shift[j]!

def c30UnitCheck : Option Square → Bool
  | none => false
  | some u => u.closedOK cDims && u.ok cDims cGeneric acyclic

/-- Trusted native evaluation of the finite disk construction and all
factorization witnesses. The decoded rank proof is separate. -/
theorem c30_replay : c30Check c30FromRotation = true ∧
    c30UnitCheck c30UnitFromRotation = true := by native_decide

end JFlat
