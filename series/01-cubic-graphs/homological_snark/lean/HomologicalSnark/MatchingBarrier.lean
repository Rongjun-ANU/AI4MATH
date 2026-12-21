import HomologicalSnark.ActiveEdmonds

/-! The odd cuts obstructing a disjoint second perfect matching.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.ActiveEdmonds
open OAI.MatchingEntropy OAI.MatchingEntropy.LooplessGraph

section Cubic
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (H : LooplessGraph V E)

def RegularThree := ∀ v, (Finset.univ.filter (H.Incident v)).card = 3

private theorem flag_count (S : Finset V) (T : Finset E) :
    ∃ k : ℕ, (∑ e ∈ T, ((if H.left e ∈ S then (1:ℕ) else 0) +
        (if H.right e ∈ S then 1 else 0))) = (T ∩ H.cut S).card + 2 * k := by
  let inside (e : E) := H.left e ∈ S ∧ H.right e ∈ S
  letI : DecidablePred inside := fun e => inferInstanceAs (Decidable (H.left e ∈ S ∧ H.right e ∈ S))
  refine ⟨(T.filter inside).card,?_⟩
  have same : T.filter (fun e => e ∈ H.cut S) = T ∩ H.cut S := by ext; simp
  calc
    _ = ∑ e ∈ T, ((if e ∈ H.cut S then 1 else 0) + 2 * (if inside e then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro e _
      by_cases l : H.left e ∈ S <;> by_cases r : H.right e ∈ S <;>
        simp [inside,Crosses,l,r]
    _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum]; simp only [Finset.sum_boole,same,Nat.cast_id]

theorem odd_cut_size (reg : RegularThree H) {S : Finset V} (odd : Odd S.card) :
    Odd (H.cut S).card := by
  obtain ⟨k,hk⟩ := flag_count H S Finset.univ
  simp only [Finset.univ_inter] at hk
  have eq (v : V) : (∑ e, if H.Incident v e then (1:ℕ) else 0) = 3 := by
    rw [Finset.sum_boole,Nat.cast_id,reg v]
  simp_rw [← H.incidence_sum] at hk
  rw [Finset.sum_comm] at hk
  simp only [eq,Finset.sum_const,smul_eq_mul] at hk
  rw [Nat.odd_iff] at odd ⊢
  omega

theorem matching_cut_size (M : H.Matching) (S : Finset V) :
    ∃ k, S.card = (M.val ∩ H.cut S).card + 2 * k := by
  obtain ⟨k,hk⟩ := flag_count H S M.val
  rw [H.matching_incidence_count] at hk
  exact ⟨k,hk⟩

/-- Complementary edges occur in pairs on every odd cut. -/
theorem outside_zero_or_two (reg : RegularThree H) (M : H.Matching)
    {S : Finset V} (odd : Odd S.card) :
    H.cut S ⊆ M.val ∨ 2 ≤ (H.cut S \ M.val).card := by
  obtain ⟨k,hk⟩ := matching_cut_size H M S
  have card := Finset.card_sdiff_add_card_inter (H.cut S) M.val
  rw [Finset.inter_comm] at card
  have ho := Nat.odd_iff.mp (odd_cut_size H reg odd)
  have hs := Nat.odd_iff.mp odd
  by_cases h : (H.cut S \ M.val).card = 0
  · exact .inl (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h))
  · right; omega

noncomputable def outsideHalf (M : H.Matching) (e : E) : ℝ :=
  if e ∈ M.val then 0 else 1/2

theorem half_degrees (reg : RegularThree H) (M : H.Matching) (v : V) :
    H.degree (outsideHalf H M) v = 1 := by
  have eq : outsideHalf H M = (1/2:ℝ) • (fun _ => (1:ℝ)) + (-1/2:ℝ) • H.indicator M := by
    funext e
    by_cases he : e ∈ M.val <;> norm_num [outsideHalf,indicator,he]
  have deg : H.degree (fun _ => 1) v = 3 := by
    rw [degree,← Finset.sum_filter,Finset.sum_const,reg v]
    norm_num
  rw [eq,degree_linear,deg,degree_indicator]
  norm_num

theorem half_cut (M : H.Matching) (S : Finset V) :
    H.cutMass (outsideHalf H M) S = ((H.cut S \ M.val).card : ℝ) * (1/2) := by
  have eq : (H.cut S).filter (fun e => e ∉ M.val) = H.cut S \ M.val := by ext; simp
  have outside (e : E) : outsideHalf H M e = if e ∉ M.val then 1/2 else 0 := by
    by_cases h : e ∈ M.val <;> simp [outsideHalf,h]
  simp only [cutMass,outside]
  rw [← Finset.sum_filter,eq,Finset.sum_const,nsmul_eq_mul]

/-- Edmonds' constraints on the half-complement give a *perfect* alternative
precisely when no odd cut lies entirely inside the first matching. -/
theorem disjoint_iff (reg : RegularThree H) (M : H.Matching) :
    (∃ N : H.Matching, Disjoint M.val N.val) ↔
      ∀ S : Finset V, Odd S.card → ¬ H.cut S ⊆ M.val := by
  constructor
  · rintro ⟨N,disj⟩ S odd sub
    obtain ⟨e,he,cross⟩ := H.matching_crosses_odd N S odd
    exact Finset.disjoint_left.mp disj (sub ((H.mem_cut S e).mpr cross)) he
  · intro no
    have feas : outsideHalf H M ∈ H.constraintPolytope := by
      refine ⟨fun e => by unfold outsideHalf; split <;> norm_num,half_degrees H reg M,?_⟩
      intro S odd
      have two := (outside_zero_or_two H reg M odd).resolve_left (no S odd)
      have ge : (2:ℝ) ≤ (H.cut S \ M.val).card := by exact_mod_cast two
      rw [half_cut]
      linarith
    obtain ⟨N,pos⟩ := H.exists_supported_matching feas
    refine ⟨N,Finset.disjoint_left.mpr fun e hm hn => ?_⟩
    have h := pos e hn
    simp [outsideHalf,hm] at h

end Cubic

open CutDecomposition Presentation MatchingPivots
open scoped Classical

variable {G : Presentation m} {H : Model G}

theorem lattice_of_disjoint (real : Realizes H) (dist : DistinctStars G)
    (M N : H.Matching) (h : Disjoint M.val N.val) : G.MatchingLatticeOne := by
  apply lattice_one_of_disjoint dist (decode_perfect real dist M) (decode_perfect real dist N)
  intro e he on
  have off := Finset.disjoint_left.mp h ((decode_bit M ⟨e,he⟩).mp on)
  exact Bool.eq_false_iff.mpr (fun bit => off ((decode_bit N ⟨e,he⟩).mp bit))

theorem barrier_of_failure (real : Realizes H) (dist : DistinctStars G)
    (fail : ¬ G.MatchingLatticeOne) (M : H.Matching) :
    ∃ S : Finset (Vertices G), Odd S.card ∧ H.cut S ⊆ M.val := by
  by_contra! none
  obtain ⟨N,h⟩ := (disjoint_iff H (cubic real dist) M).mpr none
  exact fail (lattice_of_disjoint real dist M N h)

end HomologicalSnark.ActiveEdmonds
