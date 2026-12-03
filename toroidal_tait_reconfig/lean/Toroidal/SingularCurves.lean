import Toroidal.CellularTait
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits

/-! The singular classes of the actual edge paths of an embedded cubic graph. -/
namespace Toroidal.SingularCurves
open CategoryTheory Limits Cellular Cellular.Rotation
open scoped Simplicial
noncomputable section

abbrev R := ModuleCat.of F₂ F₂
abbrev Sing (S : TopCat.{0}) := TopCat.toSSet.obj S
abbrev K (S : TopCat.{0}) := (Sing S).chainComplex R
abbrev H₁ (S : TopCat.{0}) :=
  (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} F₂) 1).obj R).obj S)

variable {V E : Type} [Fintype V] [Fintype E] (M : Rotation V E) (S : TopCat.{0})

/-- A parametrized edge is an actual continuous map from the standard topological simplex. -/
structure Drawing where
  vertex : V → (Sing S) _⦋0⦌
  path : E → (Sing S) _⦋1⦌
  finish e : (Sing S).δ 0 (path e) = vertex (M.incidence.symm (e,true)).1
  start e : (Sing S).δ 1 (path e) = vertex (M.incidence.symm (e,false)).1

namespace Drawing
variable {M S} (D : Drawing M S)

def chain (x : M.cycles) : R ⟶ (K S).X 1 :=
  ∑ e, x.val e • (Sing S).ιChainComplex (D.path e)

private theorem self_neg {A B : ModuleCat.{0} F₂} (f : A ⟶ B) : -f = f := by
  have h : (-1 : F₂) = 1 := by decide
  calc -f = (-1 : F₂) • f := (neg_one_smul F₂ f).symm
       _ = (1 : F₂) • f := congrArg (fun t : F₂ => t • f) h
       _ = f := one_smul _ _

/-- The two singular endpoints of every selected edge cancel by the even-degree
condition at the vertices, also when an edge is a loop. -/
theorem chain_closed (x : M.cycles) : D.chain x ≫ (K S).d 1 0 = 0 := by
  let endpoint (v : V) : R ⟶ (K S).X 0 := (Sing S).ιChainComplex (D.vertex v)
  let term (p : E × Bool) : R ⟶ (K S).X 0 := x.val p.1 • endpoint (M.incidence.symm p).1
  have faces (e : E) : (Sing S).ιChainComplex (D.path e) ≫ (K S).d 1 0 =
      endpoint (M.incidence.symm (e,true)).1 + endpoint (M.incidence.symm (e,false)).1 := by
    rw [SSet.ιChainComplex_d]
    change (∑ i : Fin 2, (-1 : ℤ)^i.val • (Sing S).ιChainComplex ((Sing S).δ i (D.path e))) = _
    rw [Fin.sum_univ_two]
    change (1 : ℤ) • _ + (-1 : ℤ) • _ = _
    rw [one_zsmul, neg_one_zsmul, self_neg, D.finish, D.start]
  calc
    D.chain x ≫ (K S).d 1 0 = ∑ e, (term (e,true) + term (e,false)) := by
      simp only [chain, Preadditive.sum_comp, Linear.smul_comp, faces, smul_add, term]
    _ = ∑ p : E × Bool, term p := by rw [Fintype.sum_prod_type]; simp [add_comm]
    _ = ∑ p : V × Dir, term (M.incidence p) := (Equiv.sum_comp M.incidence term).symm
    _ = ∑ v, (∑ d : Dir, M.slots x v d) • endpoint v := by
      rw [Fintype.sum_prod_type]
      simp [term, Finset.sum_smul, Cellular.Rotation.slots, Cellular.Rotation.edge]
    _ = 0 := by
      have hz (v : V) : (∑ d : Dir, M.slots x v d) = 0 := by
        change (∑ d ∈ ({.flat,.left,.up} : Finset Dir), M.slots x v d) = 0
        simpa [Cellular.Rotation.closed,add_assoc] using x.property v
      simp [hz]

/-- The actual degree-one singular homology class of the parametrized cycle. -/
def classMap (x : M.cycles) : R ⟶ (K S).homology 1 :=
  (K S).liftCycles (D.chain x) 0 ((ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel 1 0 from rfl)) (D.chain_closed x) ≫ (K S).homologyπ 1

def curveClass (x : M.cycles) : H₁ S := D.classMap x (1 : F₂)

omit [Fintype V] in
theorem chain_add (x y : M.cycles) : D.chain (x+y) = D.chain x + D.chain y := by
  simp [chain, add_smul, Finset.sum_add_distrib]

theorem classMap_add (x y : M.cycles) : D.classMap (x+y) = D.classMap x + D.classMap y := by
  unfold classMap
  rw [← Preadditive.add_comp]
  congr 1
  apply (cancel_mono ((K S).iCycles 1)).mp
  simp [Preadditive.add_comp,chain_add]

theorem curveClass_add (x y : M.cycles) : D.curveClass (x+y) = D.curveClass x + D.curveClass y := by
  exact congrArg (fun f : R ⟶ H₁ S => f (1 : F₂)) (D.classMap_add x y)

theorem three_singular_classes (c : Tait M) :
    D.curveClass (c.bicolored .left) + D.curveClass (c.bicolored .flat) = D.curveClass (c.bicolored .up) := by
  rw [← D.curveClass_add, c.three_cycles]

end Drawing
end
end Toroidal.SingularCurves
