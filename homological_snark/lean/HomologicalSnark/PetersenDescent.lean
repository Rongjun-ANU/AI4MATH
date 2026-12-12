import HomologicalSnark.DeleteRepair
import HomologicalSnark.FacetCount
import HomologicalSnark.RankBound
import HomologicalSnark.OddCoverSearch

/-! The matching lattice theorem by strong induction on vertices plus edge labels.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open scoped Classical Topology
open Filter
noncomputable section
namespace HomologicalSnark.ActiveEdmonds
open OAI.MatchingEntropy OAI.MatchingEntropy.LooplessGraph

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (H : LooplessGraph V E)

open PortPairs

theorem smaller_shore {A : Finset V} (small : Fintype.card (Option ↥A) < Fintype.card V) :
    Fintype.card (Option ↥A) + Fintype.card (Kept H A) < Fintype.card V + Fintype.card E :=
  Nat.add_lt_add_of_lt_of_le small (Fintype.card_le_of_injective _ (Subtype.val_injective))

/-- Every connected unsaturated model with full real degree directions is
a signed expansion of the Petersen graph. This includes arbitrary multiplicities
and the nontrivial tight cuts that can appear after deleting an edge. -/
theorem failure_expands (fail : Failure H) (conn : Joined H) (full : FullDirections H) :
    PetersenDefect H := by
  suffices aux : ∀ n : ℕ, ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (H : LooplessGraph V E), Failure H → Joined H → FullDirections H →
      Fintype.card V + Fintype.card E = n → PetersenDefect H from
    aux _ H fail conn full rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V E _ _ _ _ G bad joined directions size
    letI := bad.edges
    by_cases small : Fintype.card V ≤ 10
    · exact defect_of_shape G bad.covered (small_failure G bad small)
    have large : 12 ≤ Fintype.card V := by obtain ⟨k,hk⟩ := bad.even; omega
    have tightLift (A) (t : InternalTight G A) (f : Failure (G.onSide A)) : PetersenDefect G := by
      obtain ⟨sm,_,_⟩ := descend G bad (.inl t)
      have out := t.2.2.1
      have sub := joined.side A (Finset.card_pos.mp (by omega))
      have dir := shore_directions G (cover_of_tight G bad.covered t.2.2.2)
        (face_full_tight G directions t.2.2.2)
      exact defect_of_tight G bad joined directions t f
        (ih _ ((smaller_shore G sm).trans_eq size) _ f sub dir rfl)
    by_cases cuts : ∃ A, InternalTight G A
    · obtain ⟨A,t⟩ := cuts
      rcases (descend G bad (.inl t)).2.2 with l|r
      · exact tightLift _ t l
      · exact tightLift _ (tight_compl G bad.even t) r
    have no := not_exists.mp cuts
    have swap : NineExchange G := puncture G large no
    have fix (A) (a : MaximalCut G A) : Repair G A := by
      obtain ⟨out,sm⟩ := side_smaller G bad.even a
      refine repair_side G bad directions no swap a (fun f => ?_)
      exact ih _ ((smaller_shore G sm).trans_eq size) _ f
        (joined.side A (Finset.card_pos.mp (by omega)))
        (shore_directions G a.covers (face_full_maximal G bad.even directions a)) rfl
    have faces (A) (a : MaximalCut G A) : FaceSaturated G A :=
      repair_both G a (fix _ a) (fix _ (comp_maximal G bad.even a))
    rcases FacetCount.large_facet_dichotomy G bad.covered large
      (three_vertices_le G (by omega) no) (brick_rank G bad.even bad.covered no) with
      ⟨e,_,coord⟩|⟨A,B,a,b,ne,joint⟩
    · obtain ⟨sm,f⟩ := coordinate_descent G bad coord
      have lt : Fintype.card V + Fintype.card ↥(allowed G e) < n := by omega
      have d := ih _ lt (deletion G e) f (deletion_joined G bad (by omega) no coord)
        (deletion_directions G coord directions) rfl
      exact False.elim (coordinate_excluded G site_plans swap bad no large coord d)
    exact False.elim (bad.fails (saturated_of_pair G bad.even bad.covered no a b ne joint
      (faces _ a) (faces _ b)))

theorem petersen_of_failure (fail : Failure H) (no : ∀ S, ¬ InternalTight H S) :
    PetersenShape H := by
  by_cases small : Fintype.card V ≤ 10
  · exact small_failure H fail small
  letI := fail.edges
  have defect := failure_expands H fail (brick_joined H (by omega) no)
    (brick_direction H fail.even fail.covered no)
  exact small_failure H fail (defect_order H fail no defect).le

theorem saturation_without_petersen [Nonempty E]
    (even : Even (Fintype.card V)) (covered : Covered H) (no : ∀ S, ¬ InternalTight H S)
    (np : ¬ PetersenShape H) : Saturated H :=
  of_not_not fun fail => np (petersen_of_failure H ⟨inferInstance,even,covered,fail⟩ no)


open Presentation CutDecomposition MatchingPivots BridgelessMatching
variable {G : Presentation m} {K : Model G}

theorem terminal_untight (term : TerminalComponent G) (real : Realizes K) :
    ∀ S, ¬ InternalTight K S := by
  rintro S ⟨_,l,r,all⟩
  let shore (v : Vertices G) := decide (v ∈ S)
  apply term.terminal
  refine ⟨⟨shore,?_,?_,?_⟩⟩
  · change 2 ≤ CubicCuts.order (fun v => decide (v ∈ S))
    rw [order_eq]
    exact l
  · have neg : (fun v => !(shore v)) = (fun v => decide (v ∈ Sᶜ)) := by funext v; simp [shore]
    rw [neg]
    change 2 ≤ CubicCuts.order (fun v => decide (v ∈ Sᶜ))
    rw [order_eq]
    exact r
  intro x hx
  let M := encode real term.distinct x hx
  have h := all M
  rw [onCut_iff,cut_number,Nat.cast_eq_one] at h
  have hit (u) (e : Active G) : touches G.stars[u.val] e.val ↔ K.Incident u e := by
    rw [real]
    simp [touches,starList]
  have cross (e : Active G) : crosses G shore e.val ↔ K.Crosses S e := by
    constructor
    · rintro ⟨u,v,ne,a,b⟩
      have i := (hit u e).mp a
      have j := (hit v e).mp b
      unfold Incident at i j
      unfold Crosses
      simp only [shore,ne_eq,decide_eq_decide] at ne
      grind
    · intro he
      exact ⟨K.left e,K.right e,by
        simp only [shore,ne_eq,decide_eq_decide]
        unfold Crosses at he
        grind,
        (hit _ _).mpr (.inl rfl),(hit _ _).mpr (.inr rfl)⟩
  rw [← h]
  symm
  have iff (e : Active G) : e ∈ M.val ∩ K.cut S ↔ e.val ∈ selected x (crossingEdges G shore) := by
    simp only [M,Finset.mem_inter,mem_encode,mem_cut,selected,Finset.mem_filter,
      crossingEdges,Finset.mem_univ,true_and,cross,and_comm]
  apply Finset.card_bij (fun e _ => e.val)
  · exact fun e he => (iff e).mp he
  · exact fun _ _ _ _ eq => Subtype.ext eq
  · intro e he
    obtain ⟨u,_,_,a,_⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
    let d : Active G := ⟨e,_,G.stars.get_mem u,a⟩
    exact ⟨d,(iff d).mpr he,rfl⟩

theorem all_ones_real (real : Realizes K) (dist : DistinctStars G) (law : UniformLaw G) :
    castZ (fun _ : Active G => 1) ∈ realSpace K := by
  have hit (i) (hi : i ∈ law.support) : MatchingPivots.indicator G (law.matching i) ∈ realSpace K := by
    apply Submodule.subset_span
    refine ⟨encode real dist _ (law.perfect i hi),?_⟩
    funext e
    simp only [MatchingPivots.indicator,LooplessGraph.indicator,mem_encode]
  have h := (realSpace K).sum_mem fun i hi =>
    (realSpace K).smul_mem (3 * law.weight i) (hit i hi)
  convert h using 1
  funext e
  simp only [castZ,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum,
    MatchingPivots.indicator,law.marginal]
  norm_num

theorem one_from_saturation (real : Realizes K) (dist : DistinctStars G)
    (law : UniformLaw G) (M : K.Matching) (sat : Saturated K) : G.MatchingLatticeOne := by
  obtain ⟨coeff,h⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp
    (sat _ (all_ones_real real dist law))
  have signed (T : Finset K.Matching) :
      ∃ ts : List (ℤ × BitVec m), (∀ t ∈ ts, G.PerfectMatching t.2) ∧
        ∀ e : Active G, edgeWeight e.val ts = (∑ N ∈ T, coeff N • imatch K N) e := by
    induction T using Finset.induction_on with
    | empty => exact ⟨[],by simp,by simp [edgeWeight]⟩
    | @insert a T ha ih =>
      obtain ⟨ts,good,vals⟩ := ih
      refine ⟨(coeff a,decode a)::ts,?_,fun e => ?_⟩
      · intro t ht
        rcases List.mem_cons.mp ht with rfl|mem
        · exact decode_perfect real dist a
        · exact good _ mem
      rw [Finset.sum_insert ha,edgeWeight,vals e,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      simp only [imatch,decode_bit,mul_ite,mul_one,mul_zero]
  obtain ⟨ts,valid,eq⟩ := signed Finset.univ
  rw [h] at eq
  exact lattice_one_of_active (decode_perfect real dist M) ts valid fun e he => eq ⟨e,he⟩

/-- The all-ones lattice theorem at a leaf, including inactive root labels. -/
theorem terminal_lattice_one (term : TerminalComponent G) (law : UniformLaw G)
    (np : ¬ IsPetersen G) : G.MatchingLatticeOne := by
  by_contra fail
  obtain ⟨K,real⟩ := exists_model term.distinct term.ends
  obtain ⟨S,maximal⟩ := maximal_cut_of_failure real term.distinct term.ends law fail
  obtain ⟨k,hk⟩ := maximal.odd
  obtain ⟨v,_⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  obtain ⟨M,_⟩ := maximal.proper
  have edges : Nonempty (Active G) := ⟨⟨(G.stars.get v).1,_,G.stars.get_mem v,.inl rfl⟩⟩
  have even : Even (Fintype.card (Vertices G)) := by simpa [Vertices] using even_vertices term.ends
  have covered : Covered K := by
    intro e
    obtain ⟨N,_,hit⟩ := maximal.covers e
    exact ⟨N,hit⟩
  have f : Failure K := ⟨edges,even,covered,fun sat =>
    fail (one_from_saturation real term.distinct law M sat)⟩
  have shape := petersen_of_failure K f (terminal_untight term real)
  exact np (petersen_of_small_failure term law (by simpa [Vertices] using shape.card.le) fail)

theorem terminal_odd_cover (term : TerminalComponent G) (law : UniformLaw G)
    (np : ¬ IsPetersen G) : OddMatchingCover G :=
  odd_cover_of_lattice_one term.distinct (terminal_lattice_one term law np)


/-- Theorem 2.3 for every complete tight-cut decomposition. -/
theorem matching_lattice_theorem (I : EdgeIncidence G)
    (hb : CubicCuts.Bridgeless (edgeList I)) (conn : (supportGraph (edgeList I)).Connected)
    (t : CutDecomposition.Tree G) :
    (G.MatchingLatticeOne ↔ ¬ SomeLeaf IsPetersen t) ∧
      (OddMatchingCover G ↔ ¬ SomeLeaf IsPetersen t) := by
  have lift {P : Presentation m} (tree : CutDecomposition.Tree P) (law : UniformLaw P)
      (hs : AllLeaves TerminalComponent tree) (np : ¬ SomeLeaf IsPetersen tree) :
      AllLeaves Presentation.MatchingLatticeOne tree := by
    induction tree with
    | leaf => exact terminal_lattice_one hs law np
    | branch d _ _ l r =>
      exact ⟨l (law.left d) hs.1 (fun h => np (.inl h)),
        r (law.right d) hs.2 (fun h => np (.inr h))⟩
  have one (np : ¬ SomeLeaf IsPetersen t) := (lattice_one_iff_all_leaves t).mpr
    (lift t (Edmonds.uniformLaw I hb) (connected_matching_covered_leaves I hb conn t) np)
  exact ⟨⟨lattice_one_excludes_petersen I conn t,one⟩,⟨fun odd found =>
    (rank_one_iff_no_odd_matching_cover G).mp (rank_one_of_petersen_leaf t found) odd,
    fun np => odd_cover_of_lattice_one I.distinct (one np)⟩⟩

/-- Theorem 3.1(a), including the rank-one formulation. -/
theorem hyperplane_petersen (I : EdgeIncidence G)
    (hb : CubicCuts.Bridgeless (edgeList I)) (conn : (supportGraph (edgeList I)).Connected)
    (t : CutDecomposition.Tree G) :
    (HasFactorHyperplane G ↔ SomeLeaf IsPetersen t) ∧
    (G.HasRank 1 ↔ SomeLeaf IsPetersen t) := by
  have h := (not_congr (matching_lattice_theorem I hb conn t).2).trans not_not
  exact ⟨(hyperplane_iff_no_odd_matching_cover G (exists_factor I hb)).trans h,
    (rank_one_iff_no_odd_matching_cover G).trans h⟩

/-- Theorem 3.1(b). The cover itself needs no colourability hypothesis. -/
theorem cyclic_four_odd_cover (I : EdgeIncidence G)
    (hb : CubicCuts.Bridgeless (edgeList I)) (conn : (supportGraph (edgeList I)).Connected)
    (cyc : CubicCuts.CyclicallyFourConnected (edgeList I)) (np : ¬ IsPetersen G) :
    OddMatchingCover G :=
  (matching_lattice_theorem I hb conn (.leaf (cyclically_four_terminal I cyc))).2.mpr np

theorem cyclic_four_zero_sum (I : EdgeIncidence G)
    (hb : CubicCuts.Bridgeless (edgeList I)) (conn : (supportGraph (edgeList I)).Connected)
    (cyc : CubicCuts.CyclicallyFourConnected (edgeList I)) (np : ¬ IsPetersen G) :
    OddFactorSum G ∧ ∀ {r}, r ≤ 3 → ∀ L : G.CycleMap r, ¬ L.SumFreeImage := by
  have cov := cyclic_four_odd_cover I hb conn cyc np
  exact ⟨(odd_sum_iff_odd_matching_cover G).mpr cov,fun {_} low L => odd_cover_no_low_rank cov L low⟩


theorem cyclic_four_rank (I : EdgeIncidence G)
    (hb : CubicCuts.Bridgeless (edgeList I)) (conn : (supportGraph (edgeList I)).Connected)
    (cyc : CubicCuts.CyclicallyFourConnected (edgeList I)) (np : ¬ IsPetersen G)
    (nc : ¬ TaitColorable G) :
    ∃ r, G.HasRank r ∧ 4 ≤ r ∧ r ≤ G.stars.length / 2 := by
  obtain ⟨r,hr,_,_,_,_,_,le⟩ := RankBound.rank_bound I conn nc
  obtain ⟨L,good⟩ := hr.2.1
  exact ⟨r,hr,Nat.le_of_not_gt (fun h => (cyclic_four_zero_sum I hb conn cyc np).2
    (by show r ≤ 3; omega) L good),le⟩


/-- The executable solver returns actual labelled matchings on every
non-Petersen leaf. This statement includes the unused root labels. -/
theorem terminal_solver (term : TerminalComponent G) (law : UniformLaw G)
    (np : ¬ IsPetersen G) :
    ∃ ms, OddCoverSearch.findCover G = some ms ∧ (∀ x ∈ ms, G.PerfectMatching x) ∧
      ms.length % 2 = 1 ∧ ∀ e : Fin m, multiplicity ms e % 2 = 1 := by
  have ok := (OddCoverSearch.findCover_iff G).mpr (terminal_odd_cover term law np)
  cases he : OddCoverSearch.findCover G with
  | none => simp [he] at ok
  | some ms => exact ⟨ms,rfl,OddCoverSearch.findCover_sound he⟩

theorem large_barrier_solver (barrier : LargeBarrier G) (law : UniformLaw G) :
    (OddCoverSearch.findCover G).isSome = true :=
  (OddCoverSearch.findCover_iff G).mpr (terminal_odd_cover barrier.1.terminal law barrier.2.2)

end HomologicalSnark.ActiveEdmonds
end
