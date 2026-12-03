import Toroidal.SingularCurves
import Toroidal.SimplicialParity
import Mathlib.Logic.Equiv.Bool

namespace Toroidal.SingularCup
open CategoryTheory Limits Cellular Cellular.Rotation SingularCurves
open scoped Simplicial
noncomputable section
variable {S : TopCat.{0}}

abbrev Cochain (S : TopCat.{0}) (n : ℕ) := (Sing S) _⦋n⦌ → F₂

def Closed (α : Cochain S 1) := ∀ t : (Sing S) _⦋2⦌,
  α ((Sing S).δ 0 t) - α ((Sing S).δ 1 t) + α ((Sing S).δ 2 t) = 0

def aw (α β : Cochain S 1) (s : (Sing S) _⦋2⦌) : F₂ :=
  α ((Sing S).δ 2 s) * β ((Sing S).δ 0 s)

private theorem faces (s : (Sing S) _⦋3⦌) (i : Fin 3) (j : Fin 4) (k : Fin 3) (l : Fin 4)
    (eq : SimplexCategory.δ i ≫ SimplexCategory.δ j = SimplexCategory.δ k ≫ SimplexCategory.δ l) :
    (Sing S).δ i ((Sing S).δ j s) = (Sing S).δ k ((Sing S).δ l s) := by
  have hom : (Sing S).δ j ≫ (Sing S).δ i = (Sing S).δ l ≫ (Sing S).δ k := by
    unfold SimplicialObject.δ
    rw [← Functor.map_comp,← Functor.map_comp,← op_comp,← op_comp,eq]
  exact ConcreteCategory.congr_hom hom s

/-- The Alexander-Whitney cup on genuine singular simplices vanishes on
the boundary of every singular 3-simplex. -/
theorem closed_aw {α β : Cochain S 1} (ha : Closed α) (hb : Closed β) (s : (Sing S) _⦋3⦌) :
    aw α β ((Sing S).δ 0 s) - aw α β ((Sing S).δ 1 s) +
      aw α β ((Sing S).δ 2 s) - aw α β ((Sing S).δ 3 s)=0 := by
  have hA := ha ((Sing S).δ 3 s)
  have hB := hb ((Sing S).δ 0 s)
  simp only [aw,faces s 2 0 0 3 (by decide),faces s 2 1 1 3 (by decide),faces s 0 1 0 0 (by decide),
    faces s 2 2 2 3 (by decide),faces s 0 2 1 0 (by decide)] at hA hB ⊢
  linear_combination β ((Sing S).δ 0 ((Sing S).δ 0 s)) * hA - α ((Sing S).δ 2 ((Sing S).δ 3 s)) * hB

/-- Linear evaluation on mathlib's singular chain module. -/
def evaluate {n : ℕ} (α : Cochain S n) : (K S).X n ⟶ R := Sigma.desc fun t => α t • 𝟙 R

@[simp] theorem simplex_evaluate {n : ℕ} (t : (Sing S) _⦋n⦌) (α : Cochain S n) :
    (Sing S).ιChainComplex t ≫ evaluate α = α t • 𝟙 R := Sigma.ι_comp_desc _ _

private theorem aw_boundary {α β : Cochain S 1} (ha : Closed α) (hb : Closed β) :
    (K S).d 3 2 ≫ evaluate (aw α β) = 0 := by
  apply (Sing S).chainComplex_hom_ext
  intro t
  rw [← Category.assoc, SSet.ιChainComplex_d, comp_zero]
  change (∑ i : Fin 4, (-1:ℤ)^i.val • (Sing S).ιChainComplex ((Sing S).δ i t)) ≫ _=0
  rw [Fin.sum_univ_four]
  change ((1:ℤ) • _ + (-1:ℤ) • _ + (1:ℤ) • _ + (-1:ℤ) • _) ≫ _ = 0
  simp only [one_zsmul,neg_one_zsmul,Preadditive.add_comp,
    Preadditive.neg_comp,simplex_evaluate,← neg_smul,← add_smul]
  have h := closed_aw ha hb t
  rw [sub_eq_add_neg,sub_eq_add_neg] at h
  rw [h,zero_smul]

/-- A pair of closed singular one-cochains evaluates on a *singular homology class* in degree two. -/
def homologyCup (α β : Cochain S 1) (ha : Closed α) (hb : Closed β) : (K S).homology 2 ⟶ R :=
  (K S).homologyι 2 ≫ (K S).descOpcycles' (evaluate (aw α β)) 3 rfl (aw_boundary ha hb)

variable {V E : Type} [Fintype V] [Fintype E] (M : Rotation V E)
abbrev Flag (V : Type) := (V × Dir) × Bool

/-- The geometric faces are singular triangles with the three shared sides
identified pointwise. The characteristic maps may identify boundary vertices. -/
structure FlagDrawing (S : TopCat.{0}) where
  triangle : Flag V → (Sing S) _⦋2⦌
  midpoint h : (Sing S).δ 0 (triangle (h,false)) = (Sing S).δ 0 (triangle (h,true))
  corner v d : (Sing S).δ 1 (triangle ((v,d),true)) = (Sing S).δ 1 (triangle ((v,next d),false))
  edge h : (Sing S).δ 2 (triangle (h,true)) = (Sing S).δ 2 (triangle (M.reverse h,false))

namespace FlagDrawing
variable {M} (D : FlagDrawing M S)

def chain : R ⟶ (K S).X 2 := ∑ f, (Sing S).ιChainComplex (D.triangle f)

private def nextPerm : Equiv.Perm Dir := ⟨next,next ∘ next,by decide,by decide⟩
private def opposite (M : Rotation V E) : Equiv.Perm (V × Dir) :=
  M.incidence.trans (((Equiv.refl E).prodCongr Equiv.boolNot).trans M.incidence.symm)

private theorem double_zero {B : ModuleCat.{0} F₂} (g : R ⟶ B) : g+g=0 := by
  rw [← two_smul F₂ g,show (2:F₂)=0 from by decide,zero_smul]

omit [Fintype E] in
theorem chain_closed : D.chain ≫ (K S).d 2 1=0 := by
  let side (i : Fin 3) (f : Flag V) : R ⟶ (K S).X 1 := (Sing S).ιChainComplex ((Sing S).δ i (D.triangle f))
  have pair (i) (e : Equiv.Perm (V × Dir)) (h : ∀ v, side i (v,true)=side i (e v,false)) :
      (∑ f : Flag V, side i f)=0 := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool,Finset.sum_add_distrib]
    simp_rw [h]
    rw [Equiv.sum_comp e (fun v => side i (v,false))]
    exact double_zero _
  have z0 := pair 0 (Equiv.refl _) (fun h => congrArg (fun t => (Sing S).ιChainComplex t) (D.midpoint h).symm)
  have z1 := pair 1 ((Equiv.refl V).prodCongr nextPerm)
    (fun h => congrArg (fun t => (Sing S).ιChainComplex t) (D.corner h.1 h.2))
  have z2 := pair 2 (opposite M) (fun h => congrArg (fun t => (Sing S).ιChainComplex t) (D.edge h))
  have boundary (f : Flag V) : (Sing S).ιChainComplex (D.triangle f) ≫ (K S).d 2 1 =
      side 0 f - side 1 f + side 2 f := by
    rw [SSet.ιChainComplex_d]
    change (∑ i : Fin 3, (-1:ℤ)^i.val • side i f) = _
    rw [Fin.sum_univ_three]; simp [sub_eq_add_neg]
  simp only [chain,Preadditive.sum_comp,boundary,Finset.sum_add_distrib,Finset.sum_sub_distrib,z0,z1,z2,
    sub_zero,add_zero]

def orientationCycle : R ⟶ (K S).homology 2 :=
  (K S).liftCycles' D.chain 1 rfl D.chain_closed ≫ (K S).homologyπ 2

/-- The cycle is a sum of actual singular triangles. The evaluation statement
does not assume any identification of its class with the fundamental class of S. -/
theorem geometric_evaluation (x y : M.cycles) (α β : Cochain S 1) (ha : Closed α) (hb : Closed β)
    (hα : ∀ v d b, α ((Sing S).δ 2 (D.triangle ((v,d),b))) =
      cornerMid (M.slots x v) d (M.incidence (v,d)).2 b)
    (hβ : ∀ v d b, β ((Sing S).δ 0 (D.triangle ((v,d),b))) =
      midCenter (M.slots y v) d (M.incidence (v,d)).2) :
    D.orientationCycle ≫ homologyCup α β ha hb = (M.cupFundamental x y) • 𝟙 R := by
  change (_ ≫ (K S).homologyπ 2) ≫ ((K S).homologyι 2 ≫ _) = _
  rw [Category.assoc,← Category.assoc ((K S).homologyπ 2),HomologicalComplex.homology_π_ι]
  simp only [HomologicalComplex.liftCycles', HomologicalComplex.descOpcycles', ← Category.assoc,
    HomologicalComplex.liftCycles_i]
  rw [Category.assoc,HomologicalComplex.p_descOpcycles]
  simp only [chain,Preadditive.sum_comp,simplex_evaluate,Fintype.sum_prod_type,aw,hα,hβ,cupFundamental,Finset.sum_smul]

end FlagDrawing
end
end Toroidal.SingularCup
