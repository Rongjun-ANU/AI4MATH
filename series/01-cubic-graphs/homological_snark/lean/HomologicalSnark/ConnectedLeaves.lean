import HomologicalSnark.Edmonds

/-! Connected matching-covered leaves of the tight-cut decomposition.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.CutDecomposition
open BridgelessMatching Presentation

def ShareVertex (G : Presentation m) (a b : Fin m) : Prop :=
  ∃ s ∈ G.stars, touches s a ∧ touches s b

/-- Test connectivity on the active edge labels. Contractions retain the ambient
edge indices, so a discarded label does not count as an isolated vertex. -/
private def ConnectedLabels (G : Presentation m) := ∀ u : Fin m → Bool,
  (∀ s ∈ G.stars, ∀ a b, touches s a → touches s b → u a = u b) →
  ∀ a b, incident G.stars a → incident G.stars b → u a = u b

private theorem connected_root {G : Presentation m} (I : EdgeIncidence G)
    (conn : (supportGraph (edgeList I)).Connected) : ConnectedLabels G := by
  intro u colors a b _ _
  let col (v : Fin G.stars.length) := u G.stars[v.val].1
  have atEnd (e : Fin m) (v : Fin G.stars.length) (h : v = I.ends e 0 ∨ v = I.ends e 1) :
      col v = u e := by
    apply colors G.stars[v.val] (List.getElem_mem ..) _ _ (.inl rfl)
    simpa only [starList,List.mem_cons,List.not_mem_nil,or_false,touches] using (incident_ends I v e).mpr h
  have adjacent {v w} (h : (supportGraph (edgeList I)).Adj v w) : col v = col w := by
    obtain ⟨p,hp,orient⟩ := List.mem_flatMap.mp h.2
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hp
    simp only [Prod.swap_prod_mk,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at orient
    have eq := (atEnd e _ (.inl rfl)).trans (atEnd e _ (.inr rfl)).symm
    rcases orient with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact eq
    · exact eq.symm
  have walk {v w} (p : (supportGraph (edgeList I)).Walk v w) : col v = col w := by
    induction p with
    | nil => rfl
    | cons h _ ih => exact (adjacent h).trans ih
  obtain ⟨p⟩ := conn.preconnected (I.ends a 0) (I.ends b 0)
  exact (atEnd a _ (.inl rfl)).symm.trans ((walk p).trans (atEnd b _ (.inl rfl)))

private theorem connected_shore {G : Presentation m} {own other : List (Star m)} {cut : Star m}
    (vertices : (own ++ other).Perm G.stars)
    (shared : ∀ e, incident own e ∧ incident other e ↔ touches cut e) (conn : ConnectedLabels G) :
    ConnectedLabels (⟨cut :: own⟩ : Presentation m) := by
  classical
  intro u colors a b ha hb
  let ext (e : Fin m) := if incident own e then u e else u cut.1
  have onCut (e : Fin m) (h : touches cut e) : u e = u cut.1 :=
    colors _ List.mem_cons_self _ _ h (.inl rfl)
  have kept (e : Fin m) (h : incident (cut :: own) e) : incident own e := by
    obtain ⟨s,hs,t⟩ := h
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ((shared _).mpr t).1
    · exact ⟨s,hs,t⟩
  have rest {s} (hs : s ∈ other) {e} (t : touches s e) : ext e = u cut.1 := by
    by_cases inside : incident own e
    · simpa only [ext,ite_eq_left inside] using onCut e ((shared _).mp ⟨inside,s,hs,t⟩)
    · simp [ext,inside]
  have localColors : ∀ s ∈ G.stars, ∀ i j, touches s i → touches s j → ext i = ext j := by
    intro s hs i j hi hj
    rcases List.mem_append.mp (vertices.mem_iff.mpr hs) with inOwn | inOther
    · have ci : incident own i := ⟨s,inOwn,hi⟩
      have cj : incident own j := ⟨s,inOwn,hj⟩
      simpa only [ext,ite_eq_left ci,ite_eq_left cj] using colors s (List.mem_cons_of_mem _ inOwn) i j hi hj
    · exact (rest inOther hi).trans (rest inOther hj).symm
  have parent {e} (h : incident own e) : incident G.stars e := by
    obtain ⟨s,hs,t⟩ := h
    exact ⟨s,vertices.mem_iff.mp (List.mem_append_left _ hs),t⟩
  have ka := kept a ha
  have kb := kept b hb
  simpa only [ext,ite_eq_left ka,ite_eq_left kb] using conn ext localColors a b (parent ka) (parent kb)

private theorem connected_walks {G : Presentation m} (conn : ConnectedLabels G) (a b : Fin m)
    (ha : incident G.stars a) (hb : incident G.stars b) : Relation.ReflTransGen (ShareVertex G) a b := by
  classical
  let p e := Relation.ReflTransGen (ShareVertex G) a e
  have localColors : ∀ s ∈ G.stars, ∀ i j, touches s i → touches s j → decide (p i) = decide (p j) := by
    intro s hs i j hi hj
    exact decide_eq_decide.mpr ⟨fun h => h.tail ⟨s,hs,hi,hj⟩,fun h => h.tail ⟨s,hs,hj,hi⟩⟩
  have h := conn (fun e => decide (p e)) localColors a b ha hb
  exact of_decide_eq_true (h.symm.trans (decide_eq_true (show p a from .refl)))

/-- Cubic matching-covered incidence on the retained labels, with no nontrivial tight cut. -/
structure TerminalComponent (H : Presentation m) : Prop where
  distinct : DistinctStars H
  ends : TwoEnds H
  connected : ∀ a b, incident H.stars a → incident H.stars b → Relation.ReflTransGen (ShareVertex H) a b
  matchingCovered : ∀ e : Fin m, incident H.stars e → ∃ x, H.PerfectMatching x ∧ x.getLsbD e.val = true
  terminal : ¬ Nonempty (TightShore H)

/-- A tight-cut decomposition of a connected bridgeless cubic graph ends in
connected matching-covered components, including when contractions create parallel edges. -/
theorem connected_matching_covered_leaves {G : Presentation m} (I : EdgeIncidence G)
    (hb : CubicCuts.Bridgeless (edgeList I)) (conn : (supportGraph (edgeList I)).Connected) (t : Tree G) :
    AllLeaves TerminalComponent t := by
  have go {H : Presentation m} (tree : Tree H) (law : UniformLaw H) (c : ConnectedLabels H)
      (dist : DistinctStars H) (ends : TwoEnds H) : AllLeaves TerminalComponent tree := by
    induction tree with
    | leaf stop =>
      exact ⟨dist,ends,connected_walks c,fun e _ => law.edge_covered e,
        fun ⟨s⟩ => stop ⟨(s.has_split law).choose⟩⟩
    | branch d _ _ l r =>
      have ed := d.children_two_ends ends
      have ds := d.distinct_children dist
      exact ⟨l (law.left d) (connected_shore d.vertices d.shared c) ds.1 ed.1,
        r (law.right d) (connected_shore ((List.perm_append_comm).trans d.vertices)
          (fun e => and_comm.trans (d.shared e)) c) ds.2 ed.2⟩
  exact go t (Edmonds.uniformLaw I hb) (connected_root I conn) I.distinct (two_ends I)

/-- With the terminal matching classification as input, the manuscript's
equivalence follows for every complete tight-cut tree of the original graph. -/
theorem hyperplane_iff_petersen_of_terminal_classification {G : Presentation m} (I : EdgeIncidence G)
    (hb : CubicCuts.Bridgeless (edgeList I)) (conn : (supportGraph (edgeList I)).Connected) (t : Tree G)
    (classify : ∀ H : Presentation m, TerminalComponent H → ¬ OddMatchingCover H → IsPetersen H) :
    HasFactorHyperplane G ↔ SomeLeaf IsPetersen t := by
  have lift {H : Presentation m} (tree : Tree H) :
      AllLeaves TerminalComponent tree → SomeLeaf (fun K => ¬ OddMatchingCover K) tree →
        SomeLeaf IsPetersen tree := by
    induction tree with
    | leaf => exact classify _
    | branch _ _ _ l r =>
      intro components failure
      exact failure.elim (fun h => Or.inl (l components.1 h)) (fun h => Or.inr (r components.2 h))
  constructor
  · intro h
    have noCover := (hyperplane_iff_no_odd_matching_cover G (exists_factor I hb)).mp h
    exact lift t (connected_matching_covered_leaves I hb conn t) ((missing_cover_iff_leaf t).mp noCover)
  · exact hyperplane_of_petersen_leaf I hb t

end HomologicalSnark.CutDecomposition
