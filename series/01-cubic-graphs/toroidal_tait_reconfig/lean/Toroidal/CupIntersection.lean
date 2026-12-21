import Toroidal.CollarDuality

/-! Cup duals and intersection values in the actual singular homology of
the ambient space, over the field with two elements. -/
namespace Toroidal.CupIntersection
open CategoryTheory Limits Cellular Cellular.Rotation SingularCurves SingularCup
open scoped Simplicial
noncomputable section
variable {S : TopCat.{0}}

private theorem cup_difference {α β : Cochain S 1} (ha : Closed α) (hb : Closed β) :
    evaluate (aw α β) - evaluate (aw β α) =
      (K S).d 2 1 ≫ evaluate (fun t => α t * β t) := by
  apply (Sing S).chainComplex_hom_ext
  intro t
  rw [Preadditive.comp_sub, ← Category.assoc, SSet.ιChainComplex_d]
  change _ = (∑ i : Fin 3, (-1 : ℤ)^i.val • (Sing S).ιChainComplex ((Sing S).δ i t)) ≫ _
  rw [Fin.sum_univ_three]
  change _ = ((1 : ℤ) • _ + (-1 : ℤ) • _ + (1 : ℤ) • _) ≫ _
  simp only [one_zsmul, neg_one_zsmul, Preadditive.add_comp, Preadditive.neg_comp,
    simplex_evaluate, ← sub_smul, ← neg_smul, ← add_smul]
  congr 1
  have triangle {a b c d e f : F₂} :
      a - b + c = 0 → d - e + f = 0 → c*d - f*a = a*d + -(b*e) + c*f := by decide +revert
  exact triangle (ha t) (hb t)

private theorem on_cycles {α β : Cochain S 1} (ha : Closed α) (hb : Closed β) :
    (K S).homologyπ 2 ≫ homologyCup α β ha hb = (K S).iCycles 2 ≫ evaluate (aw α β) := by
  unfold homologyCup HomologicalComplex.descOpcycles'
  rw [← Category.assoc, HomologicalComplex.homology_π_ι, Category.assoc,
    HomologicalComplex.p_descOpcycles]

/-- Swapping closed one-cochains gives the same functional on singular H₂.
The edgewise product supplies an explicit coboundary on every triangle. -/
theorem cup_symmetric {α β : Cochain S 1} (ha : Closed α) (hb : Closed β) :
    homologyCup α β ha hb = homologyCup β α hb ha := by
  apply (cancel_epi ((K S).homologyπ 2)).mp
  rw [on_cycles, on_cycles]
  apply sub_eq_zero.mp
  rw [← Preadditive.comp_sub, cup_difference ha hb, ← Category.assoc,
    HomologicalComplex.iCycles_d, zero_comp]

/-- A one-cochain is dual to a curve if its cup with every closed one-cochain
evaluates on the specified two-class as the test cochain evaluates on the curve. -/
def DualTo (F : (K S).homology 2) (z : H₁ S) (α : Cochain S 1) (ha : Closed α) : Prop :=
  ∀ (β : Cochain S 1) (hb : Closed β),
    homologyCup α β ha hb F = IntersectionTrace.functional β hb z

/-- The intersection of two classes admitting cup duals is symmetric. -/
theorem evaluate_duals {F : (K S).homology 2} {x z : H₁ S} {α β : Cochain S 1}
    {ha : Closed α} {hb : Closed β} (hx : DualTo F x α ha) (hz : DualTo F z β hb) :
    IntersectionTrace.functional β hb x = IntersectionTrace.functional α ha z := by
  rw [← hx β hb, cup_symmetric ha hb, hz α ha]

/-- Define the candidate values by cup duality without reference to curves,
collars, or a chosen drawing. -/
def IntersectionValue (F : (K S).homology 2) (x z : H₁ S) (i : F₂) : Prop :=
  ∃ (β : Cochain S 1) (hb : Closed β),
    DualTo F z β hb ∧ IntersectionTrace.functional β hb x = i

/-- Any choice of a dual to the second class gives a unique value once the
first class also admits a dual. -/
theorem unique_value {F : (K S).homology 2} {x z : H₁ S} {α β : Cochain S 1}
    {ha : Closed α} {hb : Closed β} (hx : DualTo F x α ha) (hz : DualTo F z β hb) :
    ∃! i, IntersectionValue F x z i := by
  refine ⟨_, ⟨β, hb, hz, rfl⟩, ?_⟩
  rintro i ⟨γ, hc, hγ, rfl⟩
  exact (evaluate_duals hx hγ).trans (evaluate_duals hx hz).symm

/-- Characterization of the surface pairing using only the singular cup
product and the specified degree-two class. -/
def IsCupPairing (F : (K S).homology 2) (ω : Surface.Pairing (H₁ S)) : Prop :=
  ∀ x z, IntersectionValue F x z (ω.form x z)

/-- A value obtained using any cup dual agrees with the specified pairing. -/
theorem pairing_eq {F : (K S).homology 2} {ω : Surface.Pairing (H₁ S)}
    (cup : IsCupPairing F ω) {x z : H₁ S} {i : F₂} (hi : IntersectionValue F x z i) :
    ω.form x z = i := by
  obtain ⟨α, ha, hx, _⟩ := cup x x
  obtain ⟨β, hb, hz, _⟩ := cup x z
  obtain ⟨k, _, unique⟩ := unique_value hx hz
  exact (unique _ (cup x z)).trans (unique _ hi).symm

/-- On a collar-compatible surface cycle, the independently defined cup-dual
intersection with the central curve is its normal winding on every class. -/
theorem collar_intersection {B J A : Type} [TopologicalSpace B] [Fintype J] [Fintype A]
    (C : CollarIntersection.Collar B S) (v : J → B) (next : Equiv.Perm J)
    (P : ∀ j, Path (v j) (v (next j))) (exterior : A → (Sing S) _⦋2⦌)
    (off : ∀ a t, S.toSSetObjEquiv _ (exterior a) t ∉ C.core)
    (cycle : CollarDuality.surfaceChain C v next P exterior ≫ (K S).d 2 1 = 0)
    (x : H₁ S) :
    IntersectionValue (CollarDuality.surfaceClass C v next P exterior cycle (1 : F₂))
      x (CollarDuality.centralClass C v next P (1 : F₂))
      (IntersectionTrace.functional _ (CollarIntersection.closed_winding C.normalMap) x) := by
  obtain ⟨τ, hτ, same, dual⟩ := CollarDuality.dual_curve_class C v next P exterior off cycle
  refine ⟨τ, hτ, fun β hb => ?_, ?_⟩
  · exact congrArg (fun f : R ⟶ R => f (1 : F₂)) (dual β hb)
  · rw [same]

end
end Toroidal.CupIntersection
