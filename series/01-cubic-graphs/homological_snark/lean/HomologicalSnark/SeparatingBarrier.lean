import HomologicalSnark.MatchingBarrier

/-! A separating odd cut in a failed cubic component, without a cut oracle.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.ActiveEdmonds
open OAI.MatchingEntropy OAI.MatchingEntropy.LooplessGraph
open Presentation CutDecomposition MatchingPivots
open scoped Classical

section Regular
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (H : LooplessGraph V E)

noncomputable def third (_e : E) : ℝ := 1/3

theorem cut_expected (S : Finset V) {ι : Type} (s : Finset ι) (w : ι → ℝ)
    (x : ι → E → ℝ) (y : E → ℝ) (meanEq : ∀ e, ∑ i ∈ s, w i * x i e = y e) :
    ∑ i ∈ s, w i * H.cutMass (x i) S = H.cutMass y S := by
  unfold cutMass
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun e _ => meanEq e)

theorem cut_third (S : Finset V) : H.cutMass third S = ((H.cut S).card : ℝ) * (1/3) := by
  simp [cutMass,third]

theorem degree_third (reg : RegularThree H) (v : V) : H.degree third v = 1 := by
  rw [degree,← Finset.sum_filter]
  unfold third
  rw [Finset.sum_const,reg v]
  norm_num

/-- At a strictly positive point of the cut face, all edges are supported
by perfect matchings crossing that cut exactly once. -/
theorem separating_of_positive (even : Even (Fintype.card V)) {y : E → ℝ}
    (feas : y ∈ H.constraintPolytope) (pos : ∀ e, 0 < y e)
    (S : Finset V) (odd : Odd S.card) (one : H.cutMass y S = 1) :
    ∀ e, ∃ N : H.Matching, e ∈ N.val ∧ H.cutMass (H.indicator N) S = 1 := by
  obtain ⟨p,⟨nonneg,total⟩,avg⟩ := (H.mem_polytope_iff y).mp
    ((H.polytope_eq_constraints even).symm ▸ feas)
  have value := cut_expected H S Finset.univ p H.indicator y (congrFun avg)
  rw [one] at value
  have weak (N : H.Matching) (_ : N ∈ Finset.univ) :
      p N ≤ p N * H.cutMass (H.indicator N) S :=
    le_mul_of_one_le_right (nonneg N) ((H.indicator_mem_constraintPolytope N).2.2 S odd)
  intro e
  obtain ⟨N,hp,he⟩ : ∃ N, 0 < p N ∧ e ∈ N.val := by
    by_contra! none
    have h : H.mean p e ≤ 0 := by
      apply Finset.sum_nonpos
      intro M _
      by_cases hm : 0 < p M
      · simp [LooplessGraph.indicator,none M hm]
      · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hm) (H.indicator_nonneg M e)
    rw [avg] at h
    exact (pos e).not_ge h
  refine ⟨N,he,?_⟩
  apply le_antisymm _ ((H.indicator_mem_constraintPolytope N).2.2 S odd)
  by_contra! larger
  have lt := Finset.sum_lt_sum weak ⟨N,Finset.mem_univ _,lt_mul_of_one_lt_right hp larger⟩
  rw [value,total] at lt
  exact lt_irrefl _ lt

/-- Move from the uniform point towards the half-complement of a matching.
The smallest odd cut contained in it becomes tight first. All other cuts
have at least two complementary edges, so they remain feasible. -/
theorem first_cut_separating (reg : RegularThree H) (even : Even (Fintype.card V))
    (uniform : third ∈ H.constraintPolytope) (M : H.Matching) (S : Finset V)
    (odd : Odd S.card) (sub : H.cut S ⊆ M.val) (big : 5 ≤ (H.cut S).card)
    (minimum : ∀ T : Finset V, Odd T.card → H.cut T ⊆ M.val → (H.cut S).card ≤ (H.cut T).card) :
    ∀ e, ∃ N : H.Matching, e ∈ N.val ∧ H.cutMass (H.indicator N) S = 1 := by
  let d : ℝ := (H.cut S).card
  have five : (5:ℝ) ≤ d := by unfold d; exact_mod_cast big
  have dp : 0 < d := by linarith
  let a := 3 / d
  have ap : 0 < a := div_pos (by norm_num) dp
  have adeg : a * d = 3 := div_mul_cancel₀ _ dp.ne'
  have bp : 0 ≤ 1 - a := sub_nonneg.mpr ((div_le_iff₀ dp).mpr (by linarith))
  let y := a • third + (1 - a) • outsideHalf H M
  have pos (e : E) : 0 < y e := by
    change 0 < a * (1/3) + (1 - a) * outsideHalf H M e
    exact add_pos_of_pos_of_nonneg (mul_pos ap (by norm_num))
      (mul_nonneg bp (by unfold outsideHalf; split <;> norm_num))
  apply separating_of_positive H even (y := y) _ pos S odd
  · have empty := Finset.sdiff_eq_empty_iff_subset.mpr sub
    unfold y
    rw [cutMass_linear,half_cut,empty,Finset.card_empty,cut_third]
    change a * (d * (1/3)) + (1 - a) * ((↑(0 : ℕ) : ℝ) * (1/2)) = 1
    push_cast
    linarith
  · refine ⟨fun e => (pos e).le,fun v => ?_,fun T ho => ?_⟩
    · unfold y
      rw [degree_linear,degree_third H reg,half_degrees H reg]
      ring
    · unfold y
      rw [cutMass_linear]
      rcases outside_zero_or_two H reg M ho with blocked|two
      · have ge : d ≤ ((H.cut T).card : ℝ) := by unfold d; exact_mod_cast minimum T ho blocked
        have h := mul_le_mul_of_nonneg_left ge ap.le
        have nonneg : 0 ≤ H.cutMass (outsideHalf H M) T := by
          rw [half_cut]; positivity
        rw [cut_third]
        linarith [mul_nonneg bp nonneg]
      · have ge : (2:ℝ) ≤ (H.cut T \ M.val).card := by exact_mod_cast two
        have half : 1 ≤ H.cutMass (outsideHalf H M) T := by rw [half_cut]; linarith
        linarith [mul_le_mul_of_nonneg_left (uniform.2.2 T ho) ap.le,
          mul_le_mul_of_nonneg_left half bp]

end Regular

variable {G : Presentation m} {H : Model G}

/-- Failure forces a separating cut of odd size at least five. In particular
both shores have at least five vertices. No cut, matching or facet is assumed. -/
theorem separating_barrier (real : Realizes H) (dist : DistinctStars G) (ends : TwoEnds G)
    (law : UniformLaw G) (fail : ¬ G.MatchingLatticeOne) :
    ∃ (M : H.Matching) (S : Finset (Vertices G)), Odd S.card ∧ H.cut S ⊆ M.val ∧
      Odd (H.cut S).card ∧ 5 ≤ (H.cut S).card ∧ (H.cut S).card ≤ S.card ∧
      (H.cut S).card ≤ Sᶜ.card ∧
      ∀ e, ∃ N : H.Matching, e ∈ N.val ∧ H.cutMass (H.indicator N) S = 1 := by
  obtain ⟨i,hi,pos⟩ : ∃ i ∈ law.support, 0 < law.weight i := by
    by_contra! none
    have h := Finset.sum_nonpos none
    rw [law.total] at h
    norm_num at h
  let M := encode real dist _ (law.perfect i hi)
  let x (j : law.ι) := MatchingPivots.indicator G (law.matching j)
  have weak (T : Finset (Vertices G)) (ho : Odd T.card) (j : law.ι) (hj : j ∈ law.support) :
      law.weight j ≤ law.weight j * H.cutMass (x j) T := by
    let N := encode real dist _ (law.perfect j hj)
    have eq : x j = H.indicator N := by
      funext e
      simp only [x,MatchingPivots.indicator,LooplessGraph.indicator,N,mem_encode]
    rw [eq]
    exact le_mul_of_one_le_right (law.nonneg j hj) ((H.indicator_mem_constraintPolytope N).2.2 T ho)
  have meanEq (T : Finset (Vertices G)) :=
    cut_expected H T law.support law.weight x third (fun e => law.marginal e.val)
  have uniform : third ∈ H.constraintPolytope := by
    refine ⟨fun e => by unfold third; norm_num,degree_third H (cubic real dist),fun T ho => ?_⟩
    simpa only [law.total,meanEq] using Finset.sum_le_sum (weak T ho)
  let cuts := Finset.univ.filter (fun T : Finset (Vertices G) => Odd T.card ∧ H.cut T ⊆ M.val)
  have existsCut : cuts.Nonempty := by
    obtain ⟨S,ho,sub⟩ := barrier_of_failure real dist fail M
    exact ⟨S,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ho,sub⟩⟩
  obtain ⟨S,mem,minimal⟩ := Finset.exists_min_image cuts (fun T => (H.cut T).card) existsCut
  obtain ⟨odd,sub⟩ := (Finset.mem_filter.mp mem).2
  have oddC := odd_cut_size H (cubic real dist) odd
  have three := uniform.2.2 S odd
  rw [cut_third] at three
  have ge : 3 ≤ (H.cut S).card := by exact_mod_cast (show (3:ℝ) ≤ (H.cut S).card by linarith)
  have big : 5 ≤ (H.cut S).card := by
    have self : H.cutMass (x i) S = ((H.cut S).card : ℝ) := by
      have on (e : Active G) (he : e ∈ H.cut S) : x i e = 1 :=
        ite_eq_left ((mem_encode real dist _ (law.perfect i hi) e).mp (sub he))
      rw [cutMass,Finset.sum_congr rfl on,Finset.sum_const,nsmul_eq_mul,mul_one]
    have ne : (H.cut S).card ≠ 3 := by
      intro eq
      have strict : law.weight i < law.weight i * H.cutMass (x i) S := by
        rw [self,eq]
        norm_num
        linarith
      have h := Finset.sum_lt_sum (weak S odd) ⟨i,hi,strict⟩
      rw [law.total,meanEq,cut_third,eq] at h
      norm_num at h
    have := Nat.odd_iff.mp oddC
    omega
  have bound (T : Finset (Vertices G)) (eq : H.cut T = H.cut S) : (H.cut S).card ≤ T.card := by
    obtain ⟨k,hk⟩ := matching_cut_size H M T
    rw [eq,Finset.inter_eq_right.mpr sub] at hk
    omega
  have even : Even (Fintype.card (Vertices G)) := by simpa [Vertices] using even_vertices ends
  exact ⟨M,S,odd,sub,oddC,big,bound _ rfl,bound _ (H.cut_compl S),
    first_cut_separating H (cubic real dist) even uniform M S odd sub big
      (fun T ho ht => minimal T (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ho,ht⟩))⟩

theorem lattice_one_of_order_lt_ten (dist : DistinctStars G) (ends : TwoEnds G)
    (law : UniformLaw G) (small : G.stars.length < 10) : G.MatchingLatticeOne := by
  obtain ⟨H,real⟩ := exists_model dist ends
  by_contra no
  obtain ⟨_,S,_,_,_,big,left,right,_⟩ := separating_barrier real dist ends law no
  have eq := Finset.card_add_card_compl S
  rw [Fintype.card_fin] at eq
  omega

theorem odd_cover_of_order_lt_ten (dist : DistinctStars G) (ends : TwoEnds G)
    (law : UniformLaw G) (small : G.stars.length < 10) : OddMatchingCover G :=
  odd_cover_of_lattice_one dist (lattice_one_of_order_lt_ten dist ends law small)

end HomologicalSnark.ActiveEdmonds
