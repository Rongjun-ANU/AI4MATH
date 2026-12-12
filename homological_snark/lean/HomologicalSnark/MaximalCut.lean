import HomologicalSnark.SeparatingBarrier
import HomologicalSnark.SeparatingFacet

/-! A maximal proper separating cut defines a facet. We use the constraints of
Edmonds and a perturbation at the barycentre of the one-crossing matchings.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open scoped Classical Topology
open Filter
noncomputable section
namespace HomologicalSnark.ActiveEdmonds
open OAI.MatchingEntropy OAI.MatchingEntropy.LooplessGraph

section General
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (H : LooplessGraph V E)

def onCut (S : Finset V) := Finset.univ.filter
  (fun N : H.Matching => H.cutMass (H.indicator N) S = 1)

@[simp] theorem onCut_iff (S : Finset V) (N : H.Matching) :
    N ∈ onCut H S ↔ H.cutMass (H.indicator N) S = 1 := by simp [onCut]

structure ProperCut (S : Finset V) : Prop where
  odd : Odd S.card
  proper : ∃ N, N ∉ onCut H S
  covers : ∀ e, ∃ N ∈ onCut H S, e ∈ N.val

structure MaximalCut (S : Finset V) : Prop extends ProperCut H S where
  largest : ∀ T, Odd T.card → (∃ N, N ∉ onCut H T) → onCut H S ⊆ onCut H T →
    onCut H T ⊆ onCut H S

theorem enlarge {S} (start : ProperCut H S) :
    ∃ T, onCut H S ⊆ onCut H T ∧ MaximalCut H T := by
  let faces := Finset.univ.filter (fun T => ProperCut H T ∧ onCut H S ⊆ onCut H T)
  have mem : S ∈ faces := Finset.mem_filter.mpr ⟨Finset.mem_univ _,start,Finset.Subset.refl _⟩
  obtain ⟨T,hT,maximal⟩ := Finset.exists_max_image faces (fun D => (onCut H D).card) ⟨S,mem⟩
  obtain ⟨good,sub⟩ := (Finset.mem_filter.mp hT).2
  refine ⟨T,sub,good,?_⟩
  intro D odd proper td
  have covers (e) : ∃ N ∈ onCut H D, e ∈ N.val := by
    obtain ⟨N,h,m⟩ := good.covers e
    exact ⟨N,td h,m⟩
  have d : D ∈ faces := Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨odd,proper,covers⟩,sub.trans td⟩
  exact (Finset.eq_of_subset_of_card_le td (maximal D d)).symm.subset

/-- The barycentre witnesses exactly the cuts containing this face. -/
theorem face_center {S} (h : ProperCut H S) [Nonempty E] :
    ∃ x ∈ H.constraintPolytope, (∀ e, 0 < x e) ∧
      ∀ T, Odd T.card → (H.cutMass x T = 1 ↔ onCut H S ⊆ onCut H T) := by
  let F := onCut H S
  obtain ⟨e⟩ := ‹Nonempty E›
  obtain ⟨N,hN,_⟩ := h.covers e
  let w : ℝ := (F.card : ℝ)⁻¹
  have pos : 0 < (F.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr (show F.Nonempty from ⟨N,hN⟩)
  have wp : 0 < w := inv_pos.mpr pos
  let x := fun e => ∑ M ∈ F, w * H.indicator M e
  have total : ∑ _M ∈ F, w = 1 := by
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_inv_cancel₀ pos.ne'
  have positive (e) : 0 < x e := by
    obtain ⟨M,hm,hit⟩ := h.covers e
    exact Finset.sum_pos' (fun n _ => mul_nonneg wp.le (H.indicator_nonneg n e))
      ⟨M,hm,by simpa [indicator,hit] using wp⟩
  have degrees (v) : H.degree x v = 1 := by
    unfold degree x
    rw [← Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Eq.trans (Finset.sum_congr rfl ?_) total
    intro M _
    have h := H.degree_indicator M v
    rw [degree,← Finset.sum_filter] at h
    rw [← Finset.mul_sum,h,mul_one]
  have weak (T) (ht : Odd T.card) (M : H.Matching) (_ : M ∈ F) :
      w ≤ w * H.cutMass (H.indicator M) T :=
    le_mul_of_one_le_right wp.le ((H.indicator_mem_constraintPolytope M).2.2 T ht)
  have avg (T) := cut_expected H T F (fun _ => w) H.indicator x (fun _ => rfl)
  refine ⟨x,⟨fun e => (positive e).le,degrees,fun T ht => ?_⟩,positive,fun T ht => ?_⟩
  · simpa only [total,avg] using Finset.sum_le_sum (weak T ht)
  rw [← avg]
  constructor
  · intro eq M hm
    rw [onCut_iff]
    have ge := (H.indicator_mem_constraintPolytope M).2.2 T ht
    apply le_antisymm _ ge
    by_contra! gt
    have lt := Finset.sum_lt_sum (weak T ht) ⟨M,hm,lt_mul_of_one_lt_right wp gt⟩
    rw [total,eq] at lt
    exact lt_irrefl _ lt
  · intro sub
    refine Eq.trans (Finset.sum_congr rfl ?_) total
    intro M hm
    rw [(onCut_iff H T M).mp (sub hm),mul_one]

lemma perturb {x : E → ℝ} (hx : x ∈ H.constraintPolytope) (pos : ∀ e, 0 < x e)
    (u : E → ℝ) (deg : ∀ v, H.degree u v = 0)
    (dir : ∀ S, Odd S.card → H.cutMass x S = 1 → 0 ≤ H.cutMass u S) :
    ∃ t : ℝ, 0 < t ∧ x + t • u ∈ H.constraintPolytope := by
  have hn : ∀ᶠ t : ℝ in 𝓝 0, ∀ e, 0 ≤ (x+t • u) e := by
    apply Filter.eventually_all.mpr
    intro e
    have hc : Continuous (fun t : ℝ => (x+t • u) e) := by fun_prop
    have h : ∀ᶠ t : ℝ in 𝓝 0, 0 < (x+t • u) e :=
      (isOpen_lt continuous_const hc).mem_nhds (by simpa using pos e : 0 < (x+(0:ℝ) • u) e)
    exact h.mono fun _ ht => ht.le
  have hc : ∀ᶠ t : ℝ in 𝓝 0, ∀ S : Finset V, Odd S.card → H.cutMass x S ≠ 1 →
      1 ≤ H.cutMass (x+t • u) S := by
    apply Filter.eventually_all.mpr
    intro S
    by_cases h : Odd S.card ∧ H.cutMass x S ≠ 1
    · have hp := lt_of_le_of_ne (hx.2.2 _ h.1) (Ne.symm h.2)
      have hc : Continuous (fun t : ℝ => H.cutMass (x+t • u) S) :=
        (H.continuous_cutMass S).comp (by fun_prop)
      have p : ∀ᶠ t : ℝ in 𝓝 0, 1 < H.cutMass (x+t • u) S :=
        (isOpen_lt continuous_const hc).mem_nhds
          (by simpa using hp : 1 < H.cutMass (x+(0:ℝ) • u) S)
      exact p.mono fun _ ht _ _ => ht.le
    · exact Filter.Eventually.of_forall (fun _ a b => (h ⟨a,b⟩).elim)
  have event : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ x + t • u ∈ H.constraintPolytope := by
    filter_upwards [self_mem_nhdsWithin,hn.filter_mono nhdsWithin_le_nhds,
      hc.filter_mono nhdsWithin_le_nhds] with t ht he hs
    have positive : 0 < t := ht
    refine ⟨positive,he,fun v => ?_,fun S ho => ?_⟩
    · simpa [deg,hx.2.1] using H.degree_linear x u 1 t v
    by_cases tight : H.cutMass x S = 1
    · have lin := H.cutMass_linear x u 1 t S
      simp only [one_smul,one_mul,tight] at lin
      rw [lin]
      exact le_add_of_nonneg_right (mul_nonneg positive.le (dir S ho tight))
    · exact hs S ho tight
  exact event.exists

private theorem supported (even : Even (Fintype.card V)) {x : E → ℝ}
    (hx : x ∈ H.constraintPolytope) (S : Finset V) (ho : Odd S.card) (tight : H.cutMass x S = 1)
    (W : Submodule ℝ (E → ℝ)) (sub : ∀ M ∈ onCut H S, H.indicator M ∈ W) : x ∈ W := by
  obtain ⟨p,⟨nonneg,total⟩,avg⟩ := (H.mem_polytope_iff x).mp
    ((H.polytope_eq_constraints even).symm ▸ hx)
  have value := cut_expected H S Finset.univ p H.indicator x (congrFun avg)
  rw [tight] at value
  have weak (N : H.Matching) (_ : N ∈ Finset.univ) :
      p N ≤ p N * H.cutMass (H.indicator N) S :=
    le_mul_of_one_le_right (nonneg N) ((H.indicator_mem_constraintPolytope N).2.2 S ho)
  have eq : x = ∑ M, p M • H.indicator M := by
    rw [← avg]
    funext e
    simp [mean,Finset.sum_apply]
  rw [eq]
  apply W.sum_mem
  intro M _
  by_cases h : p M = 0
  · simp [h]
  refine W.smul_mem _ (sub M ((onCut_iff H S M).mpr ?_))
  apply le_antisymm _ ((H.indicator_mem_constraintPolytope M).2.2 S ho)
  by_contra! strict
  have lt := Finset.sum_lt_sum weak
    ⟨M,Finset.mem_univ _,lt_mul_of_one_lt_right (lt_of_le_of_ne (nonneg M) (Ne.symm h)) strict⟩
  rw [total,value] at lt
  exact lt_irrefl _ lt

/-- Every matching outside a maximal proper separating cut supplies
the missing direction. Here W may be any linear space containing that
matching and the one-crossing matchings. -/
theorem maximal_cut_spans [Nonempty E] (even : Even (Fintype.card V))
    {S} (h : MaximalCut H S) (A : H.Matching) (out : A ∉ onCut H S)
    (W : Submodule ℝ (E → ℝ)) (ha : H.indicator A ∈ W)
    (sub : ∀ M ∈ onCut H S, H.indicator M ∈ W) (B : H.Matching) : H.indicator B ∈ W := by
  obtain ⟨x,hx,pos,exactCuts⟩ := face_center H h.toProperCut
  have s := (exactCuts _ h.odd).mpr (Finset.Subset.refl _)
  have base := supported H even hx S h.odd s W sub
  let slack (N : H.Matching) (T) := H.cutMass (H.indicator N) T - 1
  have nonneg (N : H.Matching) (T : Finset V) (ho : Odd T.card) : 0 ≤ slack N T :=
    sub_nonneg.mpr ((H.indicator_mem_constraintPolytope N).2.2 T ho)
  let cuts := Finset.univ.filter (fun T : Finset V =>
    Odd T.card ∧ H.cutMass x T = 1 ∧ 0 < slack A T)
  have start : S ∈ cuts := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.odd,s,?_⟩
    exact lt_of_le_of_ne (nonneg A S h.odd)
      (fun eq => out ((onCut_iff _ _ _).mpr (sub_eq_zero.mp eq.symm)))
  obtain ⟨T,hT,minimal⟩ := Finset.exists_min_image cuts (fun D => slack B D / slack A D)
    ⟨S,start⟩
  obtain ⟨odd,tight,gt⟩ := (Finset.mem_filter.mp hT).2
  have top := h.largest T odd ⟨A,fun mem => gt.ne
    (sub_eq_zero.mpr ((onCut_iff _ _ _).mp mem)).symm⟩ ((exactCuts _ odd).mp tight)
  let r := slack B T / slack A T
  let u := (1:ℝ) • (H.indicator B - x) + (-r) • (H.indicator A - x)
  have deg (v) : H.degree u v = 0 := by
    unfold u
    rw [degree_linear,degree_sub,degree_sub,degree_indicator,degree_indicator,hx.2.1]
    ring
  have changeDir (D) (ht : H.cutMass x D = 1) :
      H.cutMass u D = slack B D - r * slack A D := by
    unfold u slack
    rw [cutMass_linear,cutMass_sub,cutMass_sub,ht]
    ring
  have dir (D : Finset V) (ho : Odd D.card) (ht : H.cutMass x D = 1) : 0 ≤ H.cutMass u D := by
    rw [changeDir D ht,sub_nonneg]
    rcases (nonneg A D ho).eq_or_lt with zero|positive
    · rw [← zero,mul_zero]
      exact nonneg B D ho
    · exact (le_div_iff₀ positive).mp (minimal D
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ho,ht,positive⟩))
  obtain ⟨t,tp,feas⟩ := perturb H hx pos u deg dir
  have still : H.cutMass (x + t • u) T = 1 := by
    have eq : r * slack A T = slack B T := div_mul_cancel₀ _ gt.ne'
    simpa only [one_smul,one_mul,tight,changeDir T tight,eq,sub_self,mul_zero,add_zero] using
      H.cutMass_linear x u 1 t T
  have moved := supported H even feas T odd still W (fun M hm => sub M (top hm))
  have inside : u ∈ W := by
    have mem := W.smul_mem t⁻¹ (W.sub_mem moved base)
    simpa only [add_sub_cancel_left,inv_smul_smul₀ tp.ne'] using mem
  have delta := W.sub_mem inside (W.smul_mem (-r) (W.sub_mem ha base))
  simpa only [u,add_sub_cancel_right,one_smul,sub_add_cancel] using W.add_mem delta base

end General

open Presentation CutDecomposition MatchingPivots
variable {G : Presentation m} {H : Model G}

theorem maximal_cut_of_failure (real : Realizes H) (dist : DistinctStars G)
    (ends : TwoEnds G) (law : UniformLaw G) (fail : ¬ G.MatchingLatticeOne) :
    ∃ S, MaximalCut H S := by
  obtain ⟨M,S,odd,sub,_,big,_,_,cov⟩ := separating_barrier real dist ends law fail
  have out : M ∉ onCut H S := by
    intro h
    have eq := (onCut_iff H S M).mp h
    have ones : ∀ e ∈ H.cut S, H.indicator M e = 1 := fun e he =>
      if_pos (sub he)
    rw [cutMass,Finset.sum_congr rfl ones,Finset.sum_const,nsmul_eq_mul,mul_one] at eq
    have : (H.cut S).card = 1 := by exact_mod_cast eq
    omega
  have covers (e) : ∃ N ∈ onCut H S, e ∈ N.val := by
    obtain ⟨N,he,eq⟩ := cov e
    exact ⟨N,(onCut_iff _ _ _).mpr eq,he⟩
  obtain ⟨T,_,ht⟩ := enlarge H (S:=S) ⟨odd,⟨M,out⟩,covers⟩
  exact ⟨T,ht⟩

private lemma decoded (N : H.Matching) :
    MatchingPivots.indicator G (decode N) = H.indicator N := by
  funext e
  simp only [MatchingPivots.indicator,LooplessGraph.indicator,decode_bit]

/-- No span hypothesis is needed. Once the cut is maximal, a matching
meeting it three times and integrality on the one-crossing face suffice. -/
theorem lattice_of_maximal_cut (real : Realizes H) (dist : DistinctStars G)
    (ends : TwoEnds G) (law : UniformLaw G) {S} (face : MaximalCut H S)
    (A : H.Matching) (three : H.cutMass (H.indicator A) S = 3)
    (integral : integralOnCutFace G (H.cut S)) : G.MatchingLatticeOne := by
  have out : A ∉ onCut H S := by
    rw [onCut_iff,three]
    norm_num
  obtain ⟨k,hk⟩ := face.odd
  obtain ⟨v,_⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  let a := (G.stars.get v).1
  letI : Nonempty (Active G) := ⟨⟨a,_,G.stars.get_mem v,.inl rfl⟩⟩
  have even : Even (Fintype.card (Vertices G)) := by simpa [Vertices] using even_vertices ends
  have triple : (∑ e ∈ H.cut S, MatchingPivots.indicator G (decode A) e) = 3 := by
    rw [decoded]
    exact three
  refine lattice_one_of_separating_facet dist law _ (G.stars.get_mem v) (H.cut S)
    (odd_cut_size H (cubic real dist) face.odd) (decode_perfect real dist A) triple ?_ integral
  intro y hy
  let W := Submodule.span ℝ (insert (MatchingPivots.indicator G (decode A))
    (oneCrossingVectors G (H.cut S)))
  have ha : H.indicator A ∈ W := by rw [← decoded]; exact Submodule.subset_span (.inl rfl)
  have on (M) (h : M ∈ onCut H S) : H.indicator M ∈ W := by
    apply Submodule.subset_span
    right
    exact ⟨decode M,decode_perfect real dist M,by rw [decoded]; exact (onCut_iff _ _ _).mp h,
      decoded M⟩
  have eq : MatchingPivots.indicator G y = H.indicator (encode real dist y hy) := by
    funext e
    simp only [MatchingPivots.indicator,LooplessGraph.indicator,mem_encode]
  rw [eq]
  exact maximal_cut_spans H even face A out W ha on _

/-- Each maximal separating cut in a failed leaf has a specific
deficiency. If it admits a triple crossing, its cut face has a hole in
the integral lattice. -/
theorem maximal_cut_dichotomy (real : Realizes H) (dist : DistinctStars G)
    (ends : TwoEnds G) (law : UniformLaw G) (fail : ¬ G.MatchingLatticeOne) :
    (∃ S, MaximalCut H S) ∧ ∀ S, MaximalCut H S →
      (∀ M, H.cutMass (H.indicator M) S ≠ 3) ∨ ¬ integralOnCutFace G (H.cut S) := by
  refine ⟨maximal_cut_of_failure real dist ends law fail,fun S face => ?_⟩
  by_cases ok : integralOnCutFace G (H.cut S)
  · exact .inl fun A three => fail (lattice_of_maximal_cut real dist ends law face A three ok)
  · exact .inr ok

end HomologicalSnark.ActiveEdmonds
end
