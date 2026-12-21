import HomologicalSnark.MatchingPivots

/-! The integral induction step at a separating cut, as used by Ahmad Abdi
and Olha Silina in *Integral bases, perfect matchings, and the Petersen graph*.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.MatchingPivots

open Presentation CutDecomposition

private def cutSum {G : Presentation m} (C : Finset (Active G)) :
    (Active G → ℝ) →ₗ[ℝ] ℝ where
  toFun v := ∑ e ∈ C, v e
  map_add' x y := by simp only [Pi.add_apply,Finset.sum_add_distrib]
  map_smul' a x := by simp [← Finset.mul_sum]

/-- Matching vectors in the proper face on which precisely one cut edge is
used. Inactive labels of a contraction have no coordinates here. -/
def oneCrossingVectors (G : Presentation m) (C : Finset (Active G)) : Set (Active G → ℝ) :=
  {v | ∃ x, G.PerfectMatching x ∧ (∑ e ∈ C, indicator G x e) = 1 ∧ indicator G x = v}

/-- Integral representability needed only on the proper cut face. -/
def integralOnCutFace (G : Presentation m) (C : Finset (Active G)) : Prop :=
  ∀ z : Active G → ℤ,
    (fun e => (z e : ℝ)) ∈ Submodule.span ℝ (oneCrossingVectors G C) →
    ∃ terms : List (ℤ × BitVec m),
      (∀ t ∈ terms, G.PerfectMatching t.2 ∧ (∑ e ∈ C, indicator G t.2 e) = 1) ∧
      ∀ e : Active G, edgeWeight e.val terms = z e

private theorem star_mass {G : Presentation m} (dist : DistinctStars G)
    (s : Star m) (hs : s ∈ G.stars) {x : BitVec m} (hx : G.PerfectMatching x) :
    indicator G x ⟨s.1,⟨s,hs,.inl rfl⟩⟩ +
      indicator G x ⟨s.2.1,⟨s,hs,.inr (.inl rfl)⟩⟩ +
      indicator G x ⟨s.2.2,⟨s,hs,.inr (.inr rfl)⟩⟩ = 1 := by
  have h := (matching_at_star_iff (dist s hs)).mp (hx s hs)
  change (x.getLsbD s.1.val).toNat + (x.getLsbD s.2.1.val).toNat +
    (x.getLsbD s.2.2.val).toNat = 1 at h
  have count : ∀ i j k : Bool, i.toNat + j.toNat + k.toNat = 1 →
      (if i then (1 : ℝ) else 0) + (if j then 1 else 0) + (if k then 1 else 0) = 1 := by
    rintro (_|_) (_|_) (_|_) <;> norm_num
  exact count _ _ _ h

/-- If one triple-crossing matching spans the missing real direction, the
unit vector lifts from the integral lattice of the proper face. The
coefficient of this special matching is exactly (|C| - 3)/2. The general
intersection theorem is needed to find such a cut and matching. -/
theorem lattice_one_of_separating_facet {G : Presentation m} (dist : DistinctStars G)
    (law : UniformLaw G) (s : Star m) (hs : s ∈ G.stars) (C : Finset (Active G))
    (odd : Odd C.card) {x : BitVec m} (hx : G.PerfectMatching x)
    (triple : (∑ e ∈ C, indicator G x e) = 3)
    (facet : ∀ y, G.PerfectMatching y → indicator G y ∈
      Submodule.span ℝ (insert (indicator G x) (oneCrossingVectors G C)))
    (integral : integralOnCutFace G C) : G.MatchingLatticeOne := by
  classical
  let a : Active G := ⟨s.1,⟨s,hs,.inl rfl⟩⟩
  let b : Active G := ⟨s.2.1,⟨s,hs,.inr (.inl rfl)⟩⟩
  let c : Active G := ⟨s.2.2,⟨s,hs,.inr (.inr rfl)⟩⟩
  let δ : (Active G → ℝ) →ₗ[ℝ] ℝ := cutSum C - LinearMap.proj a -
    LinearMap.proj b - LinearMap.proj c
  have vanishes : Submodule.span ℝ (oneCrossingVectors G C) ≤ LinearMap.ker δ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y,hy,once,rfl⟩
    change (∑ e ∈ C, indicator G y e) - indicator G y a - indicator G y b - indicator G y c = 0
    have h : indicator G y a + indicator G y b + indicator G y c = 1 := star_mass dist s hs hy
    linarith
  have height : δ (indicator G x) = 2 := by
    change (∑ e ∈ C, indicator G x e) - indicator G x a - indicator G x b - indicator G x c = 2
    have h : indicator G x a + indicator G x b + indicator G x c = 1 := star_mass dist s hs hx
    linarith
  let W := Submodule.span ℝ (insert (indicator G x) (oneCrossingVectors G C))
  have unit_mem : (fun _ : Active G => (1 : ℝ)) ∈ W := by
    have sum := W.sum_mem fun i (hi : i ∈ law.support) =>
      W.smul_mem (3 * law.weight i) (facet _ (law.perfect i hi))
    convert sum using 1
    funext e
    change 1 = (∑ i ∈ law.support, (3 * law.weight i) • indicator G (law.matching i)) e
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum,indicator,law.marginal]
    norm_num
  obtain ⟨r,v,hv,eq⟩ := Submodule.mem_span_insert.mp unit_mem
  have zero : δ v = 0 := vanishes hv
  have value := congrArg δ eq
  have unit_height : δ (fun _ => 1) = (C.card : ℝ) - 3 := by
    change (∑ _e ∈ C, (1 : ℝ)) - 1 - 1 - 1 = _
    simp
    ring
  rw [unit_height,map_add,map_smul,height,zero,add_zero] at value
  obtain ⟨k,hk⟩ := odd
  let q : ℤ := (k : ℤ) - 1
  have card : (C.card : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hk
  have coeff : (q : ℝ) = r := by
    change (((k : ℤ) - 1 : ℤ) : ℝ) = r
    push_cast
    change (C.card : ℝ) - 3 = r * 2 at value
    linarith
  let z (e : Active G) : ℤ := 1 - if x.getLsbD e.val.val then q else 0
  have residual : (fun e => (z e : ℝ)) = v := by
    funext e
    have coord : (1 : ℝ) = r * indicator G x e + v e := congrFun eq e
    cases bit : x.getLsbD e.val.val <;>
      simp [z,indicator,bit,coeff] at coord ⊢ <;> linarith
  obtain ⟨terms,valid,realize⟩ := integral z (residual ▸ hv)
  apply lattice_one_of_active hx ((q,x)::terms)
  · intro t ht
    rcases List.mem_cons.mp ht with rfl|later
    · exact hx
    · exact (valid t later).1
  · intro e he
    change (if x.getLsbD e.val then q else 0) + edgeWeight e terms = 1
    rw [realize ⟨e,he⟩]
    dsimp [z]
    omega

end HomologicalSnark.MatchingPivots
