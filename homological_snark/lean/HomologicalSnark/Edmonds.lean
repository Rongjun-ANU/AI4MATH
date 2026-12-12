import HomologicalSnark.UniformMatching
import HomologicalSnark.ContractionLabels
import OAI.Combinatorics.PerfectMatching.Polytope

/-! Edmonds' polytope theorem on the manuscript's labelled cubic multigraphs.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. The polytope equality is from OpenAI's
PerfectMatching formalization, distributed with its license in vendor/. -/

namespace HomologicalSnark.Edmonds
open OAI.MatchingEntropy OAI.MatchingEntropy.LooplessGraph
open BridgelessMatching CubicCuts CutDecomposition Presentation BipartiteCovers
variable {G : Presentation m}

private theorem star_nodup (I : EdgeIncidence G) (v : Fin G.stars.length) :
    (starList G.stars[v.val]).Nodup := by
  simpa [starList,and_assoc] using I.distinct _ (List.getElem_mem ..)

/-- The two incidence flags of a label cannot lie at the same vertex because
each vertex lists its three labels without repetition. -/
theorem loopless (I : EdgeIncidence G) (e : Fin m) : I.ends e 0 ≠ I.ends e 1 := by
  have nd := (List.nodup_flatMap (f := fun v : Fin G.stars.length =>
    (starList G.stars[v.val]).map fun a => (a,v)) (l₁ := List.finRange G.stars.length)).mpr
    ⟨fun v _ => (star_nodup I v).map (fun _ _ eq => congrArg Prod.fst eq),
      (List.nodup_finRange _).imp (fun {u v} ne p hu hv => by
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hu
        obtain ⟨_,_,eq⟩ := List.mem_map.mp hv
        exact ne (congrArg Prod.snd eq).symm)⟩
  have pair := (List.nodup_flatMap.mp (I.flags.nodup_iff.mpr nd)).1 e (List.mem_finRange _)
  simpa using pair

def graph (I : EdgeIncidence G) : LooplessGraph (Fin G.stars.length) (Fin m) :=
  ⟨fun e => I.ends e 0,fun e => I.ends e 1,loopless I⟩

private theorem star_incident (I : EdgeIncidence G) (v : Fin G.stars.length) (e : Fin m) :
    e ∈ starList G.stars[v.val] ↔ (graph I).Incident v e := by
  simpa [graph,Incident,eq_comm] using incident_ends I v e

private theorem cut_card (I : EdgeIncidence G) (S : Finset (Fin G.stars.length)) :
    ((graph I).cut S).card = cutSize (edgeList I) (fun x => decide (x ∈ S)) := by
  let p (e : Fin m) := decide (I.ends e 0 ∈ S) ^^ decide (I.ends e 1 ∈ S)
  have eq : (graph I).cut S = ((List.finRange m).filter p).toFinset := by
    ext e
    rw [mem_cut,List.mem_toFinset,List.mem_filter]
    change ((I.ends e 0 ∈ S ∧ I.ends e 1 ∉ S) ∨ (I.ends e 0 ∉ S ∧ I.ends e 1 ∈ S)) ↔
      e ∈ List.finRange m ∧ p e = true
    by_cases l : I.ends e 0 ∈ S <;> by_cases r : I.ends e 1 ∈ S <;>
      simp [p,l,r]
  rw [eq,List.toFinset_card_of_nodup ((List.nodup_finRange m).filter p)]
  simp [cutSize,edgeList,List.filter_map,p,Function.comp_def]

private theorem one_third_feasible (I : EdgeIncidence G) (hb : Bridgeless (edgeList I)) :
    (fun _ => (1/3 : ℝ)) ∈ (graph I).constraintPolytope := by
  classical
  refine ⟨fun _ => by norm_num,?_,?_⟩
  · intro v
    have eq : Finset.univ.filter ((graph I).Incident v) = (starList G.stars[v.val]).toFinset := by
      ext e
      simp [star_incident I]
    rw [degree,← Finset.sum_filter,eq,Finset.sum_const,List.toFinset_card_of_nodup (star_nodup I v)]
    change (3 : ℕ) • (1/3 : ℝ) = 1
    norm_num
  · intro S odd
    have bound := odd_cut_inequality (cubic_edgeList I) hb (fun v => decide (v ∈ S))
      (by rw [order_eq]; exact Nat.odd_iff.mp odd)
    rw [← cut_card I S] at bound
    have real_bound : (3 : ℝ) ≤ ((graph I).cut S).card := by exact_mod_cast bound
    simp only [cutMass,Finset.sum_const,nsmul_eq_mul]
    linarith

theorem one_third_mem_polytope (I : EdgeIncidence G) (hb : Bridgeless (edgeList I)) :
    (fun _ => (1/3 : ℝ)) ∈ (graph I).polytope := by
  obtain ⟨M,hM⟩ := support_perfect _ (cubic_edgeList I) hb
  rw [(graph I).polytope_eq_constraints hM.even_card]
  exact one_third_feasible I hb

/-- The real-span hypothesis in the cubic specialization of the matching
lattice theorem follows from bridgelessness. -/
theorem all_ones_mem_real_span (I : EdgeIncidence G) (hb : Bridgeless (edgeList I)) :
    (fun _ => (1 : ℝ)) ∈ Submodule.span ℝ (Set.range (graph I).indicator) := by
  let W := Submodule.span ℝ (Set.range (graph I).indicator)
  have sub : (graph I).polytope ⊆ (W : Set _) := convexHull_min Submodule.subset_span W.convex
  have h := W.smul_mem (3 : ℝ) (sub (one_third_mem_polytope I hb))
  have eq : (3 : ℝ) • (fun _ : Fin m => (1/3 : ℝ)) = fun _ => (1 : ℝ) := by
    funext e
    change (3 : ℝ)*(1/3) = 1
    norm_num
  exact eq ▸ h

private theorem perfect_bits (I : EdgeIncidence G) (M : (graph I).Matching) :
    G.PerfectMatching (bits M.val) := by
  classical
  intro s hs
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hs
  let v : Fin G.stars.length := ⟨j,hj⟩
  apply (matching_at_star_iff (I.distinct _ hs)).mpr
  rw [degree_eq_card _ (star_nodup I v)]
  obtain ⟨e,⟨he,hi⟩,unique⟩ := M.property v
  apply Finset.card_eq_one.mpr
  refine ⟨e,?_⟩
  ext a
  simp only [List.mem_toFinset,Finset.mem_inter,Finset.mem_singleton]
  exact ⟨fun h => unique a ⟨h.2,(star_incident I v a).mp h.1⟩,
    fun eq => eq ▸ ⟨(star_incident I v e).mpr hi,he⟩⟩

/-- No fractional-cover or lattice witness is assumed. -/
noncomputable def uniformLaw (I : EdgeIncidence G) (hb : Bridgeless (edgeList I)) : UniformLaw G := by
  classical
  let H := graph I
  have existsLaw := (H.mem_polytope_iff _).mp (one_third_mem_polytope I hb)
  let p := existsLaw.choose
  have hp : p ∈ H.feasibleLaws (fun _ => 1/3) := existsLaw.choose_spec
  refine ⟨H.Matching,Finset.univ,fun M => bits M.val,p,fun M _ => perfect_bits I M,
    fun i _ => hp.1.1 i,hp.1.2,?_⟩
  intro e
  simpa only [mean,indicator,bits_at,decide_eq_true_eq] using congrFun hp.2 e

theorem every_edge_in_perfect_matching (I : EdgeIncidence G) (hb : Bridgeless (edgeList I)) (e : Fin m) :
    ∃ x, G.PerfectMatching x ∧ x.getLsbD e.val = true :=
  (uniformLaw I hb).edge_covered e

/-- Lemma 2.4 for every tight edge cut, including singleton shores. -/
theorem tight_cut_cardinality (I : EdgeIncidence G) (hb : Bridgeless (edgeList I))
    (s : Fin G.stars.length → Bool)
    (tight : ∀ x, G.PerfectMatching x → (selected x (crossingEdges G s)).card = 1) :
    (crossingEdges G s).card = 3 :=
  (uniformLaw I hb).tight_card _ tight

theorem decomposition_terminal (I : EdgeIncidence G) (hb : Bridgeless (edgeList I)) (t : Tree G) :
    AllLeaves (fun H => ¬ Nonempty (TightShore H)) t := terminal_for_all_tight_cuts t (uniformLaw I hb)

theorem complete_tight_cut_decomposition (I : EdgeIncidence G) (hb : Bridgeless (edgeList I)) (t : Tree G) :
    ProperShores t ∧ AllLeaves (fun H => ¬ Nonempty (TightShore H)) t :=
  ⟨proper_shores t (two_ends I),decomposition_terminal I hb t⟩

theorem cyclically_four_no_tight_shore (I : EdgeIncidence G) (hb : Bridgeless (edgeList I))
    (hc : CyclicallyFourConnected (edgeList I)) : ¬ Nonempty (TightShore G) := by
  rintro ⟨s⟩
  exact cyclically_four_terminal I hc ⟨(s.has_split (uniformLaw I hb)).choose⟩

end HomologicalSnark.Edmonds
