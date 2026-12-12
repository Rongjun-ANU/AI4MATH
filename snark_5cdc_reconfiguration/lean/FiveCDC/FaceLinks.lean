-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.Corners
import FiveCDC.Incidence
namespace FiveCDC.Graph
open scoped Classical
variable {V E : Type} [Fintype E] {L : Stars V E} {G : Code E} {A : Lab E}
-- Extract the facial circuit containing a specified edge, even when one
-- colour has several components. A smaller even subset can be deleted
-- if it avoids e, or kept if it contains e.
theorem through_edge {x : Bits E} (h : G.even x) {e} (p : x e = true) :
    ∃ y, Circuit G y ∧ Sub y x ∧ y e = true := by
  let S := Finset.univ.filter (fun y => G.even y ∧ Sub y x ∧ y e = true)
  let supp (y : Bits E) := Finset.univ.filter (fun i => y i = true)
  obtain ⟨y,t,f⟩ := Finset.exists_min_image S (fun y => (supp y).card)
    ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,fun _ r => r,p⟩⟩
  obtain ⟨_,a,b,c⟩ := Finset.mem_filter.mp t
  have minimal (z : Bits E) (q : G.even z) (u : Sub z y) (s : z e = true) : z = y := by
    have le : supp z ⊆ supp y := fun i w =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,u i (Finset.mem_filter.mp w).2⟩
    have r := Finset.eq_of_subset_of_card_le le
      (f z (Finset.mem_filter.mpr ⟨Finset.mem_univ _,q,u.trans b,s⟩))
    exact u.antisymm fun i g => (Finset.mem_filter.mp
      (show i ∈ supp z by rw [r]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,g⟩)).2
  refine ⟨y,⟨a,fun d => by rw [d] at c; contradiction,?_⟩,b,c⟩
  intro z q u nz
  cases j : z e with
  | true => exact minimal z q u j
  | false =>
    have l : Sub (addB y z) y := fun i =>
      (show ∀ a b : Bool, (b = true → a = true) → (a ^^ b) = true → a = true by decide) _ _ (u i)
    have r := minimal _ (G.plus a q) l (by simp [addB,c,j])
    obtain ⟨i,k⟩ := witness nz
    have d := congrFun r i
    simp [addB,k] at d

abbrev Face (L : Stars V E) (A : Lab E) :=
  {p : Col × Bits E // Circuit (code L) p.2 ∧ Sub p.2 (A p.1)}
def boundary (f : Face L A) := f.val.2
theorem edge_faces (a : Valid (code L) A) (e : E) :
    multiplicity (boundary (L := L) (A := A)) e = 2 := by
  have t : multiplicity (boundary (L := L) (A := A)) e = ∑ i, (A i e).toNat := by
    have byCard {I : Type} [Fintype I] (x : Bits I) :
        ∑ i, (x i).toNat = (Finset.univ.filter (fun i => x i = true)).card := by
      rw [Finset.card_filter]; exact Finset.sum_congr rfl fun i _ => by cases x i <;> rfl
    rw [multiplicity,byCard (fun f : Face L A => boundary f e),byCard (fun i => A i e)]
    apply Finset.card_bij (fun f _ => f.val.1)
    · intro f h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,f.property.2 _ (Finset.mem_filter.mp h).2⟩
    · intro f hf g hg r
      refine Subtype.ext (Prod.ext r ?_)
      have z : Sub g.val.2 (A f.val.1) := by rw [r]; exact g.property.2
      exact intersect (a.1 _) f.property.1 g.property.1 f.property.2 z e
        (Finset.mem_filter.mp hf).2 (Finset.mem_filter.mp hg).2
    intro i y
    obtain ⟨z,q,w,p⟩ := through_edge (a.1 i) (Finset.mem_filter.mp y).2
    exact ⟨⟨(i,z),q,w⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,p⟩,rfl⟩
  exact t.trans (a.2 e)

theorem face_links (c : Cubic L) (a : Valid (code L) A) :
    corners L (boundary (L := L) (A := A)) ∧
    Function.Injective (boundary (L := L) (A := A)) ∧
    (∑ f : Face L A, ∑ e, (boundary f e).toNat) = 2 * Fintype.card E :=
  ⟨(exact_cover c (fun f : Face L A => f.property.1.1)).mpr (edge_faces a),
    no_repeats c (fun f : Face L A => f.property.1) (edge_faces a),
    total_length (edge_faces a)⟩
end FiveCDC.Graph
