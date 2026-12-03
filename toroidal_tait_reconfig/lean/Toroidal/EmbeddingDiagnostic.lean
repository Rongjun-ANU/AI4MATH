import Toroidal.SingularPaths

namespace Toroidal.EmbeddingDiagnostic
open CategoryTheory Limits Cellular Cellular.Rotation SingularCurves Dir
noncomputable section

private def theta : Rotation Bool Dir := ⟨Equiv.prodComm _ _⟩
private def paint : Tait theta := ⟨id,fun _ => Equiv.refl _,fun _ _ => rfl⟩
private def collapsed (S : TopCat.{0}) (p : S) : Drawing theta S :=
  Drawing.ofPaths theta S (fun _ => p) (fun _ => Path.refl p)

private theorem sum_two (k : Dir) : (∑ e, (paint.bicolored k).val e)=0 := by
  cases k <;> decide

/-- Dropping the geometric embedding data makes the desired identification
false even if the ambient space itself is kept fixed. The theta coloring has
odd signature, while both collapsed singular cycles are zero. -/
theorem collapsed_theta (S : TopCat.{0}) (p : S) :
    let D := collapsed S p
    (∀ k, D.curveClass (paint.bicolored k)=0) ∧ paint.parity=1 := by
  refine ⟨fun k => ?_,by decide⟩
  let D := collapsed S p
  let c := paint.bicolored k
  have h : D.chain c=0 := by
    change (∑ e, c.val e • (Sing S).ιChainComplex (D.path flat))=0
    rw [← Finset.sum_smul,sum_two,zero_smul]
  let lift := (K S).liftCycles (D.chain c) 0 ((ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel 1 0 from rfl)) (D.chain_closed c)
  have hz : lift=0 := by
    apply (cancel_mono ((K S).iCycles 1)).mp
    simp [lift,h,HomologicalComplex.liftCycles_i]
  change ((lift ≫ _) : R ⟶ _) (1:F₂)=0
  rw [hz,zero_comp]; rfl

end
end Toroidal.EmbeddingDiagnostic
