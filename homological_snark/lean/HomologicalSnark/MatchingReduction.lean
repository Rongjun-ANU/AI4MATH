import HomologicalSnark.BridgelessMatching
import HomologicalSnark.BipartiteCovers

/-! Matching reductions under the manuscript's bridgeless cubic hypotheses.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.CutDecomposition
open Presentation BridgelessMatching

private theorem crosses_ends {G : Presentation m} (I : EdgeIncidence G)
    (p : Fin G.stars.length → Bool) (e : Fin m) :
    crosses G p e ↔ p (I.ends e 0) ≠ p (I.ends e 1) := by
  have touch (v : Fin G.stars.length) : touches G.stars[v.val] e ↔
      v = I.ends e 0 ∨ v = I.ends e 1 := by
    simpa only [starList,List.mem_cons,List.not_mem_nil,or_false,touches] using incident_ends I v e
  constructor
  · rintro ⟨u,v,ne,hu,hv⟩
    rcases (touch u).mp hu with rfl | rfl <;> rcases (touch v).mp hv with rfl | rfl <;> tauto
  · intro ne
    exact ⟨_,_,ne,(touch _).mpr (.inl rfl),(touch _).mpr (.inr rfl)⟩

/-- The three-edge decomposition of a cyclically four-edge-connected cubic
graph stops at the original graph. This uses the two actual endpoint labels
and needs no fractional matching cover. -/
theorem cyclically_four_terminal {G : Presentation m} (I : EdgeIncidence G)
    (conn : CubicCuts.CyclicallyFourConnected (edgeList I)) : ¬ Nonempty (Split G) := by
  rintro ⟨D⟩
  let across (e : Fin m) := D.shore (I.ends e 0) ^^ D.shore (I.ends e 1)
  have count : CubicCuts.cutSize (edgeList I) D.shore = ((List.finRange m).filter across).length := by
    simp [CubicCuts.cutSize,edgeList,List.filter_map,across,Function.comp_def]
  have labels : ((List.finRange m).filter across).toFinset = (starList D.cut).toFinset := by
    ext e
    have h := (crosses_ends I D.shore e).symm.trans (D.cut_edges e)
    simp only [List.mem_toFinset,List.mem_filter,List.mem_finRange,true_and,starList,
      List.mem_cons,List.not_mem_nil,or_false]
    change (D.shore (I.ends e 0) ^^ D.shore (I.ends e 1)) = true ↔ touches D.cut e
    rw [← h]
    cases D.shore (I.ends e 0) <;> cases D.shore (I.ends e 1) <;> decide
  have four := CubicCuts.no_nontrivial_small_cut (cubic_edgeList I) conn D.shore D.largeL D.largeR
  have nd : (starList D.cut).Nodup := by simpa [starList,and_assoc] using D.distinct
  rw [count,← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _),labels,
    List.toFinset_card_of_nodup nd] at four
  change 4 ≤ 3 at four
  omega

theorem bipartite_odd_cover {G : Presentation m} (I : EdgeIncidence G)
    (colour : Fin G.stars.length → Bool) (bi : ∀ e, colour (I.ends e 0) ≠ colour (I.ends e 1)) :
    OddMatchingCover G := by
  classical
  let p (v : Fin G.stars.length) := colour v = true
  let L := {v // p v}
  let R := {v // ¬ p v}
  let left (e : Fin m) : L := if h : p (I.ends e 0) then ⟨I.ends e 0,h⟩
    else ⟨I.ends e 1,by
      unfold p at h ⊢
      exact (show ∀ a b : Bool, a ≠ b → a ≠ true → b = true by decide) _ _ (bi e) h⟩
  let right (e : Fin m) : R := if h : p (I.ends e 0) then ⟨I.ends e 1,fun h' => bi e (h.trans h'.symm)⟩
    else ⟨I.ends e 0,h⟩
  let a := Fintype.equivFin L
  let b := Fintype.equivFin R
  let vertices := (Equiv.sumCompl p).symm.trans (Equiv.sumCongr a b)
  have both (v : Fin G.stars.length) (e : Fin m) :
      e ∈ starList G.stars[v.val] ↔ v = (left e).val ∨ v = (right e).val := by
    rw [incident_ends I v e]
    by_cases h : p (I.ends e 0) <;> simp [left,right,h,or_comm]
  apply BipartiteCovers.odd_cover (l := Fintype.card L) (r := Fintype.card R)
  exact {
    active := Finset.univ
    vertex := vertices
    src := fun e => a (left e)
    dst := fun e => b (right e)
    distinct := fun s hs => by simpa [starList,and_assoc] using I.distinct s hs
    incident := fun v e => by
      rw [both]
      by_cases hv : p v
      · have diff : v ≠ (right e).val := fun eq => (right e).property (eq ▸ hv)
        simp [vertices,Equiv.sumCompl_symm_apply_of_pos hv,diff,Subtype.ext_iff,eq_comm]
      · have diff : v ≠ (left e).val := fun eq => hv (eq ▸ (left e).property)
        simp [vertices,Equiv.sumCompl_symm_apply_of_neg hv,diff,Subtype.ext_iff,eq_comm] }

def HasFactorHyperplane (G : Presentation m) :=
  ∃ L : G.CycleMap 1, (∃ z : G.Cycle, L.eval z = 1) ∧ ∀ x, G.Factor x → L.read x = 1

/-- Four perfect matchings cover every edge, with repetition allowed. -/
def FourCover (G : Presentation m) := ∃ a b c d : BitVec m,
  G.PerfectMatching a ∧ G.PerfectMatching b ∧ G.PerfectMatching c ∧ G.PerfectMatching d ∧
  ∀ e : Fin m, (a.getLsbD e.val || b.getLsbD e.val || c.getLsbD e.val || d.getLsbD e.val) = true

private abbrev Row := Bool × Bool × Bool
private def single (r : Row) := r.1.toNat + r.2.1.toNat + r.2.2.toNat = 1
private def extra (a b c d : Bool) := !(a ^^ b ^^ c ^^ d)

private theorem covered_star : ∀ a b c d : Row, single a → single b → single c → single d →
    (a.1 || b.1 || c.1 || d.1) = true → (a.2.1 || b.2.1 || c.2.1 || d.2.1) = true →
    (a.2.2 || b.2.2 || c.2.2 || d.2.2) = true →
    single (extra a.1 b.1 c.1 d.1,extra a.2.1 b.2.1 c.2.1 d.2.1,extra a.2.2 b.2.2 c.2.2 d.2.2) := by
  rintro ⟨a₀,a₁,a₂⟩ ⟨b₀,b₁,b₂⟩ ⟨c₀,c₁,c₂⟩ ⟨d₀,d₁,d₂⟩
  unfold single
  decide +revert +kernel

theorem fifth_matching {G : Presentation m} (dist : DistinctStars G) {a b c d : BitVec m}
    (ha : G.PerfectMatching a) (hb : G.PerfectMatching b)
    (hc : G.PerfectMatching c) (hd : G.PerfectMatching d)
    (allEdges : ∀ e : Fin m, (a.getLsbD e.val || b.getLsbD e.val || c.getLsbD e.val || d.getLsbD e.val) = true) :
    G.PerfectMatching (~~~(a ^^^ b ^^^ c ^^^ d)) := by
  let w := ~~~(a ^^^ b ^^^ c ^^^ d)
  have hw : G.PerfectMatching w := by
    intro s hs
    let row (x : BitVec m) : Row := (x.getLsbD s.1.val,x.getLsbD s.2.1.val,x.getLsbD s.2.2.val)
    have one {x : BitVec m} (h : G.PerfectMatching x) : single (row x) :=
      (matching_at_star_iff (dist s hs)).mp (h s hs)
    apply (matching_at_star_iff (dist s hs)).mpr
    have z := covered_star (row a) (row b) (row c) (row d) (one ha) (one hb) (one hc) (one hd)
      (allEdges s.1) (allEdges s.2.1) (allEdges s.2.2)
    simpa [degreeAt,w,BitVec.getLsbD_xor,single,row,extra] using z
  exact hw

/-- Fouquet and Vanherpe's construction: the twice-covered edges form a
fifth perfect matching and make the multiplicity odd everywhere. -/
theorem odd_cover_of_four {G : Presentation m} (dist : DistinctStars G) (four : FourCover G) :
    OddMatchingCover G := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,allEdges⟩ := four
  let w := ~~~(a ^^^ b ^^^ c ^^^ d)
  have hw : G.PerfectMatching w := fifth_matching dist ha hb hc hd allEdges
  refine ⟨[a,b,c,d,w],by simp [ha,hb,hc,hd,hw],by simp only [List.length_cons,List.length_nil],?_⟩
  intro e
  have parity : ∀ a b c d : Bool,
      (a.toNat + (b.toNat + (c.toNat + (d.toNat + (extra a b c d).toNat)))) % 2 = 1 := by decide
  simpa [multiplicity,w,extra,BitVec.getLsbD_xor] using parity (a.getLsbD e.val) (b.getLsbD e.val)
    (c.getLsbD e.val) (d.getLsbD e.val)

private theorem failing_leaf {G : Presentation m} (t : Tree G) (dist : DistinctStars G) :
    SomeLeaf (fun H => ¬ OddMatchingCover H) t ↔
      SomeLeaf (fun H => (¬ OddMatchingCover H) ∧ (¬ FourCover H) ∧
        ∀ l r, ¬ Nonempty (BipartiteCovers.Bipartition H l r)) t := by
  induction t with
  | leaf =>
    exact ⟨fun no => ⟨no,fun four => no (odd_cover_of_four dist four),
      fun _ _ ⟨p⟩ => no (BipartiteCovers.odd_cover p)⟩,And.left⟩
  | branch d _ _ l r => exact or_congr (l (d.distinct_children dist).1) (r (d.distinct_children dist).2)

/-- The full three-edge decomposition can be chosen inside Lean. A
hyperplane exists exactly when at least one leaf lacks an odd cover.
Every such leaf is non-bipartite and has no cover by four perfect matchings. -/
theorem hyperplane_iff_terminal_obstruction {G : Presentation m} (I : EdgeIncidence G)
    (bridgeless : CubicCuts.Bridgeless (edgeList I)) :
    HasFactorHyperplane G ↔ SomeLeaf
      (fun H => (¬ OddMatchingCover H) ∧ (¬ FourCover H) ∧ ∀ l r, ¬ Nonempty (BipartiteCovers.Bipartition H l r))
      (decompose G) :=
  (hyperplane_iff_no_odd_matching_cover G (exists_factor I bridgeless)).trans
    ((missing_cover_iff_leaf (decompose G)).trans (failing_leaf _ I.distinct))

theorem hyperplane_of_petersen_leaf {G : Presentation m} (I : EdgeIncidence G)
    (bridgeless : CubicCuts.Bridgeless (edgeList I)) (t : Tree G) (h : SomeLeaf IsPetersen t) :
    HasFactorHyperplane G :=
  (hyperplane_iff_no_odd_matching_cover G (exists_factor I bridgeless)).mpr
    ((rank_one_iff_no_odd_matching_cover G).mp (rank_one_of_petersen_leaf t h))

end HomologicalSnark.CutDecomposition
