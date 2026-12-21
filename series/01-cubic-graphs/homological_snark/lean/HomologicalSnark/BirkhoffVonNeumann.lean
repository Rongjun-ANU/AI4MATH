import HomologicalSnark.SmallLeafCover
import HomologicalSnark.MatchingPivots

/-! Odd covers on Birkhoff–von Neumann cubic components, whose perfect
matching polytope is described by the degree and nonnegativity constraints.
The formulation uses only the active edge labels of a contraction.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.CutDecomposition
open Presentation MatchingPivots

private def matchingVectors (G : Presentation m) : Set (Active G → ℝ) :=
  Set.range (fun x : {x : BitVec m // G.PerfectMatching x} => indicator G x.val)

/-- The nontrivial inclusion in the Birkhoff–von Neumann property. For
distinct cubic stars each perfect matching satisfies the indicated equations. -/
def BirkhoffVonNeumann (G : Presentation m) : Prop :=
  ∀ w : Active G → ℝ, (∀ e, 0 ≤ w e) →
    (∀ (s : Star m) (hs : s ∈ G.stars),
      w ⟨s.1,⟨s,hs,Or.inl rfl⟩⟩ + w ⟨s.2.1,⟨s,hs,Or.inr (Or.inl rfl)⟩⟩ +
        w ⟨s.2.2,⟨s,hs,Or.inr (Or.inr rfl)⟩⟩ = 1) → w ∈ convexHull ℝ (matchingVectors G)

private noncomputable def halfOutside (bit : Bool) : ℝ := if bit then 0 else 1/2

private theorem half_degree : ∀ a b c : Bool, a.toNat + b.toNat + c.toNat = 1 →
    halfOutside a + halfOutside b + halfOutside c = 1 := by
  rintro (_|_) (_|_) (_|_) <;> norm_num [halfOutside]

/-- Every perfect matching of a Birkhoff–von Neumann cubic graph has a
disjoint perfect matching. Half the complement has fractional degree one.
If every matching met the original one, its convex hull would have total
weight at least one there, whereas half the complement has weight zero. -/
theorem bvn_disjoint {G : Presentation m} (dist : DistinctStars G)
    (bvn : BirkhoffVonNeumann G) {x : BitVec m} (hx : G.PerfectMatching x) :
    ∃ y, G.PerfectMatching y ∧ ∀ e : Fin m, incident G.stars e →
      x.getLsbD e.val = true → y.getLsbD e.val = false := by
  classical
  let w (e : Active G) := halfOutside (x.getLsbD e.val.val)
  have feasible := bvn w (fun e => by change 0 ≤ halfOutside _; unfold halfOutside; split <;> norm_num)
    (fun s hs => half_degree _ _ _ ((matching_at_star_iff (dist s hs)).mp (hx s hs)))
  let S := Finset.univ.filter fun e : Active G => x.getLsbD e.val.val = true
  let C : Set (Active G → ℝ) := {z | 1 ≤ ∑ e ∈ S, z e}
  have convex : Convex ℝ C := by
    intro a ha b hb u v hu hv huv
    change 1 ≤ ∑ e ∈ S, (u • a + v • b) e
    change 1 ≤ ∑ e ∈ S, a e at ha
    change 1 ≤ ∑ e ∈ S, b e at hb
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum]
    linarith [mul_le_mul_of_nonneg_left ha hu,mul_le_mul_of_nonneg_left hb hv]
  by_contra no
  have sub : matchingVectors G ⊆ C := by
    rintro _ ⟨⟨y,hy⟩,rfl⟩
    obtain ⟨e,he,bit⟩ : ∃ e ∈ S, y.getLsbD e.val.val = true := by
      by_contra empty
      apply no
      refine ⟨y,hy,fun k act yes => ?_⟩
      cases val : y.getLsbD k.val with
      | false => rfl
      | true => exact False.elim (empty ⟨⟨k,act⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,yes⟩,val⟩)
    change 1 ≤ ∑ j ∈ S, indicator G y j
    calc
      1 = indicator G y e := by simp [indicator,bit]
      _ ≤ ∑ j ∈ S, indicator G y j := Finset.single_le_sum
        (fun j _ => by unfold indicator; split <;> norm_num) he
  have lower : 1 ≤ ∑ e ∈ S, w e := convexHull_min sub convex feasible
  have zero : ∑ e ∈ S, w e = 0 := Finset.sum_eq_zero fun e he => by
    simp [w,halfOutside,(Finset.mem_filter.mp he).2]
  linarith

/-- Both the integer and the binary cover follow from the polytope
description alone. The constant one-third vector supplies an initial matching. -/
theorem bvn_covers {G : Presentation m} (dist : DistinctStars G) (bvn : BirkhoffVonNeumann G) :
    G.MatchingLatticeOne ∧ OddMatchingCover G := by
  classical
  obtain ⟨x,hx⟩ : ∃ x, G.PerfectMatching x := by
    by_contra no
    have empty : matchingVectors G = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨p,_⟩ =>
      no ⟨p.val,p.property⟩
    have feasible := bvn (fun _ => (1/3:ℝ)) (fun _ => by norm_num) (fun _ _ => by norm_num)
    simp [empty] at feasible
  obtain ⟨_,hy,disjoint⟩ := bvn_disjoint dist bvn hx
  have h := lattice_one_of_disjoint dist hx hy disjoint
  exact ⟨h,odd_cover_of_lattice_one dist h⟩

end HomologicalSnark.CutDecomposition
