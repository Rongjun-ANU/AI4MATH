import Toroidal.CoverCocycle

namespace Toroidal.IntersectionTrace
open CategoryTheory Limits Cellular Cellular.Rotation SingularCurves SingularCup
open scoped Simplicial
noncomputable section
variable {S : TopCat.{0}}

private theorem boundary {α : Cochain S 1} (ha : Closed α) : (K S).d 2 1 ≫ evaluate α=0 := by
  apply (Sing S).chainComplex_hom_ext; intro s
  rw [← Category.assoc,SSet.ιChainComplex_d,comp_zero]
  change (∑ i : Fin 3, (-1:ℤ)^i.val • (Sing S).ιChainComplex ((Sing S).δ i s)) ≫ _=0
  rw [Fin.sum_univ_three]
  change ((1:ℤ) • _ + (-1:ℤ) • _ + (1:ℤ) • _) ≫ _=0
  simp only [one_zsmul,neg_one_zsmul,Preadditive.add_comp,Preadditive.neg_comp,
    simplex_evaluate,←neg_smul,←add_smul]
  rw [←sub_eq_add_neg,ha s,zero_smul]

/-- Evaluation of a closed singular one-cochain on actual degree-one homology. -/
def functional (α : Cochain S 1) (ha : Closed α) : H₁ S ⟶ R :=
  (K S).homologyι 1 ≫ (K S).descOpcycles' (evaluate α) 2 rfl (boundary ha)

variable {V E : Type} [Fintype V] [Fintype E] {M : Rotation V E}

theorem eval_curve (D : Drawing M S) (x : M.cycles) (α : Cochain S 1) (ha : Closed α) :
    functional α ha (D.curveClass x)=∑ e, x.val e * α (D.path e) := by
  have h : D.classMap x ≫ functional α ha = (∑ e, x.val e * α (D.path e)) • 𝟙 R := by
    change (_ ≫ (K S).homologyπ 1) ≫ ((K S).homologyι 1 ≫ _) = _
    rw [Category.assoc,← Category.assoc ((K S).homologyπ 1),HomologicalComplex.homology_π_ι]
    simp only [← Category.assoc,HomologicalComplex.liftCycles_i]
    rw [Category.assoc,HomologicalComplex.p_descOpcycles]
    simp only [Drawing.chain,Preadditive.sum_comp,Linear.smul_comp,simplex_evaluate,
      smul_smul,Finset.sum_smul]
  exact (congrArg (fun f : R ⟶ R => f (1:F₂)) h).trans (by simp)

/-- Evaluate the actual curve class using only the sheet changes on the
edges it traverses. Off the shared matching the prescribed crossing is zero. -/
theorem matching_evaluation {T : Type} [TopologicalSpace T] {p : T → S} (hp : IsCoveringMap p)
    (sur : Function.Surjective p) (label : T → F₂) (sep : ∀ e f, p e=p f → label e=label f → e=f)
    (D : Drawing M S) (c : Tait M)
    (traces : ∀ e, (c.bicolored .left).val e≠0 →
      CoverCocycle.sheetChange hp sur label (D.path e)=c.crossingEdge e) :
    functional _ (CoverCocycle.closed_sheetChange hp sur label sep) (D.curveClass (c.bicolored .left)) =
      (Fintype.card V / 2 : ℕ)+∑ v, if Ribbon.reverseBit (c.frame v) then 1 else 0 := by
  rw [eval_curve,← c.formula,← c.sum_crossing_edges]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : (c.bicolored .left).val e=0
  · rw [he,zero_mul,zero_mul]
  · rw [traces e he]

end
end Toroidal.IntersectionTrace
