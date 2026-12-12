import HomologicalSnark.CellularBetti
import Mathlib.Logic.Equiv.Fin.Rotate

/-! The binary cellular first homology of the standard polygon words for
closed surfaces. Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.CellularBetti

private def cyclicWord {D : Type} {n : Nat} (position : D ≃ Fin n) : Equiv.Perm D :=
  (position.trans (finRotate n)).trans position.symm

/-- The commutator word has consecutive sides a, b, a⁻¹, b⁻¹ in each
handle. The position first records the handle, then the direction, then
the letter. All its polygon corners represent the single vertex. -/
def handleWord (g : Nat) : Walks Unit (Fin g × Fin 2) Unit where
  ends _ _ := ()
  face _ := ()
  start s := s.2
  next := cyclicWord (((Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _)
    ((Equiv.prodComm _ _).trans finProdFinEquiv))).trans finProdFinEquiv)
  same _ := rfl
  follows _ := rfl

/-- Each edge occurs twice consecutively in the forward direction in the
word a₁a₁ ... aₕaₕ for h crosscaps. -/
def crosscapWord (h : Nat) : Walks Unit (Fin h) Unit where
  ends _ _ := ()
  face _ := ()
  start _ := 0
  next := cyclicWord finProdFinEquiv
  same _ := rfl
  follows _ := rfl

private theorem word_betti {E : Type} [Fintype E] (W : Walks Unit E Unit) :
    Module.finrank K W.H₁ = Fintype.card E := by
  have conn (l r : E → Unit) : ConnectedEnds l r := fun u _ a b => congrArg u (Subsingleton.elim a b)
  have h := W.betti_count (conn _ _) (conn _ _)
  simpa using h

theorem handle_betti (g : Nat) : Module.finrank K (handleWord g).H₁ = 2*g := by
  simpa [Nat.mul_comm] using word_betti (handleWord g)

theorem crosscap_betti (h : Nat) : Module.finrank K (crosscapWord h).H₁ = h := by
  simpa using word_betti (crosscapWord h)

end HomologicalSnark.CellularBetti
