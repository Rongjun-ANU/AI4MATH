/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.FieldLaw
import Mathlib.Algebra.Field.MinimalAxioms

/-! A concrete four-element field for the closed sums. Ring laws
are kernel computations on three four-valued arguments. -/
namespace JFlat.Disk

structure Scalar4 where
  code : Fin 4
deriving DecidableEq

namespace Scalar4
instance : Zero Scalar4 := ⟨⟨0⟩⟩
instance : One Scalar4 := ⟨⟨1⟩⟩
instance : Add Scalar4 := ⟨fun a b => ⟨⟨(a.code.val ^^^ b.code.val) % 4,Nat.mod_lt _ (by decide)⟩⟩⟩
instance : Mul Scalar4 := ⟨fun a b => ⟨⟨prod4 a.code.val b.code.val % 4,Nat.mod_lt _ (by decide)⟩⟩⟩
instance : Neg Scalar4 := ⟨id⟩
instance : Inv Scalar4 := ⟨fun a => a*a⟩

set_option maxHeartbeats 800000 in
instance : Field Scalar4 :=
  Field.ofMinimalAxioms Scalar4
    (by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; revert a b c; decide)
    (by rintro ⟨a⟩; revert a; decide)
    (by rintro ⟨a⟩; revert a; decide)
    (by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; revert a b c; decide)
    (by rintro ⟨a⟩ ⟨b⟩; revert a b; decide)
    (by rintro ⟨a⟩; revert a; decide)
    (by rintro ⟨a⟩; revert a; decide)
    (by decide)
    (by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; revert a b c; decide)
    ⟨0,1,by decide⟩

def roots : Roots Scalar4 := ⟨⟨2⟩,by decide,by decide⟩

theorem codes (i : Fin 4) : (roots.val i.val).code = i := by
  revert i
  decide

end Scalar4
end JFlat.Disk
