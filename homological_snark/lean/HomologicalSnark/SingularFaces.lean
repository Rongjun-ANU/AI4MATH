import HomologicalSnark.SingularCycles
import HomologicalSnark.BlanusaBetti

/-! A triangulated facial disk gives an actual singular 2-chain. Along a
face the radial edges cancel in pairs, in either orientation of traversal.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open CategoryTheory
open scoped Simplicial

namespace HomologicalSnark.Singular
open Presentation BlanusaFaces

abbrev EdgeSide (m : Nat) := Fin m × Fin 2

def sideFace {G : Presentation m} (M : FaceMap G F) (s : EdgeSide m) :=
  if s.2 = 0 then (M.side s.1).1 else (M.side s.1).2

def FillsFaces {E F : Type} [Fintype E] {X : TopCat.{0}}
    (path : E → (Sing X) _⦋1⦌) (label : E × Fin 2 → F) : Prop :=
  ∀ u : F → Bool, ∃ z : coeff ⟶ (chains X).X 2, z ≫ (chains X).d 2 1 =
    ∑ e, if u (label (e,0)) ^^ u (label (e,1)) then (Sing X).ιChainComplex (path e) else 0

/-- One triangle per side of a graph edge, with its base on that edge.
The radial sides of a triangle meet the preceding and following corners.
Reversing the orientation of the base interchanges these two sides. -/
structure TriangleFans {E F : Type} {X : TopCat.{0}}
    (path : E → (Sing X) _⦋1⦌) (label : E × Fin 2 → F) where
  next : Equiv.Perm (E × Fin 2)
  sameFace : ∀ s, label (next s) = label s
  radius : E × Fin 2 → (Sing X) _⦋1⦌
  triangle : E × Fin 2 → (Sing X) _⦋2⦌
  base : ∀ s, (Sing X).δ 0 (triangle s) = path s.1
  sides : ∀ s, ((Sing X).δ 1 (triangle s) = radius s ∧ (Sing X).δ 2 (triangle s) = radius (next s)) ∨
    ((Sing X).δ 1 (triangle s) = radius (next s) ∧ (Sing X).δ 2 (triangle s) = radius s)

namespace TriangleFans
variable {E F : Type} [Fintype E] {X : TopCat.{0}} {path : E → (Sing X) _⦋1⦌} {label : E × Fin 2 → F}

noncomputable def filling (T : TriangleFans path label) (u : F → Bool) : coeff ⟶ (chains X).X 2 :=
  ∑ s : E × Fin 2, if u (label s) then (Sing X).ιChainComplex (T.triangle s) else 0

theorem rim_boundary (T : TriangleFans path label) (u : F → Bool) :
    T.filling u ≫ (chains X).d 2 1 =
      ∑ e, if u (label (e,0)) ^^ u (label (e,1)) then (Sing X).ιChainComplex (path e) else 0 := by
  classical
  let rim (s : E × Fin 2) : coeff ⟶ (chains X).X 1 :=
    if u (label s) then (Sing X).ιChainComplex (path s.1) else 0
  let spoke (s : E × Fin 2) : coeff ⟶ (chains X).X 1 :=
    if u (label s) then (Sing X).ιChainComplex (T.radius s) else 0
  have neg (a : coeff ⟶ (chains X).X 1) : -a = a := neg_eq_of_add_eq_zero_left (add_self_mod_two a)
  have boundary (s : E × Fin 2) :
      (if u (label s) then (Sing X).ιChainComplex (T.triangle s) else 0) ≫ (chains X).d 2 1 =
        rim s + (spoke s + spoke (T.next s)) := by
    cases h : u (label s)
    · simp [rim,spoke,T.sameFace,h]
    · simp only [rim,spoke,T.sameFace,h,ite_true]
      rw [SSet.ιChainComplex_d]
      rcases T.sides s with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;>
        simp [Fin.sum_univ_three,T.base,h₁,h₂,neg,add_comm,add_left_comm,add_assoc]
  have radial : (∑ s, spoke (T.next s)) = ∑ s, spoke s := Equiv.sum_comp T.next spoke
  rw [filling,Preadditive.sum_comp]
  simp only [boundary,Finset.sum_add_distrib,radial,add_self_mod_two,add_zero]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro e _
  rw [Fin.sum_univ_two]
  have combine (a b : Bool) (v : coeff ⟶ (chains X).X 1) :
      (if a then v else 0) + (if b then v else 0) = (if a ^^ b then v else 0) := by
    cases a <;> cases b <;> simp [add_self_mod_two]
  exact combine _ _ _

theorem fills (T : TriangleFans path label) : FillsFaces path label :=
  fun u => ⟨T.filling u,T.rim_boundary u⟩

end TriangleFans

abbrev FaceTriangles {G : Presentation m} {I : Incidence G} {X : TopCat.{0}}
    (P : Drawing I X) (M : FaceMap G F) := TriangleFans P.edge (sideFace M)

namespace FaceTriangles
variable {G : Presentation m} {I : Incidence G} {X : TopCat.{0}} {P : Drawing I X} {M : FaceMap G F}

theorem filling_boundary (T : FaceTriangles P M) (u : F → Bool) :
    T.filling u ≫ (chains X).d 2 1 = edgeChain P (M.boundary u) := by
  rw [T.rim_boundary,edgeChain_eq_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [boundary_bit]
  rfl

/-- Equality of cellular classes implies equality of their singular classes.
No injectivity or surjectivity of a comparison map is assumed. -/
theorem class_eq_of_fills (T : FillsFaces P.edge (sideFace M)) (a b : G.Cycle)
    (eq : BlanusaFaces.faceClass M a = BlanusaFaces.faceClass M b) :
    factorClass P a = factorClass P b := by
  obtain ⟨u,hu⟩ := Quotient.exact (s := faceSetoid M) eq
  obtain ⟨chain,hchain⟩ := T u
  have z := factorClass_zero_of_boundary P (cycleSum a b) chain (by
    change edgeChain P (a.val ^^^ b.val) = _
    rw [hu,hchain,edgeChain_eq_sum]
    apply Finset.sum_congr rfl
    intro e _
    rw [boundary_bit]
    rfl)
  rw [factorClass_add] at z
  calc factorClass P a = factorClass P a + (factorClass P b + factorClass P b) := by rw [add_self_mod_two,add_zero]
       _ = factorClass P b := by rw [← add_assoc,z,zero_add]

theorem class_eq (T : FaceTriangles P M) (a b : G.Cycle)
    (eq : BlanusaFaces.faceClass M a = BlanusaFaces.faceClass M b) : factorClass P a = factorClass P b :=
  class_eq_of_fills T.fills a b eq

theorem first_many_faces_of_fills {f : Nat} {I : Incidence blanusaOne} {P : Drawing I X}
    {M : FaceMap blanusaOne (Fin f)} (T : FillsFaces P.edge (sideFace M)) (many : 7 ≤ f) :
    ∃ a b c : blanusaOne.Cycle, blanusaOne.Factor a.val ∧ blanusaOne.Factor b.val ∧
      blanusaOne.Factor c.val ∧ factorClass P a + factorClass P b = factorClass P c := by
  classical
  by_contra no
  apply first_many_faces_not_sum_free M many
  intro a b c ha hb hc eq
  exact no ⟨a,b,c,ha,hb,hc,(factorClass_add P a b).symm.trans (class_eq_of_fills T _ _ eq)⟩

theorem first_many_faces_singular {f : Nat} {I : Incidence blanusaOne} {P : Drawing I X}
    {M : FaceMap blanusaOne (Fin f)} (T : FaceTriangles P M) (many : 7 ≤ f) :
    ∃ a b c : blanusaOne.Cycle, blanusaOne.Factor a.val ∧ blanusaOne.Factor b.val ∧
      blanusaOne.Factor c.val ∧ factorClass P a + factorClass P b = factorClass P c :=
  first_many_faces_of_fills T.fills many

end FaceTriangles
end HomologicalSnark.Singular
