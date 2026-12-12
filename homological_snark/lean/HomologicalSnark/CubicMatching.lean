import HomologicalSnark.CubicCuts
import HomologicalSnark.MatchingCover
import HomologicalSnark.BrickIsomorphism

/-! Nontrivial tight cuts and cyclic four-edge-connectivity in Theorem 3.1(b).
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.CubicCuts

def cutEdges (es : List (Edge v)) (s : Fin v → Bool) :=
  (List.finRange es.length).filter fun i => s es[i.val].1 ^^ s es[i.val].2

theorem cut_edges_count (es : List (Edge v)) (s : Fin v → Bool) : (cutEdges es s).length = cutSize es s := by
  let idx (i : Fin es.length) := es[i.val]
  have restore : (List.finRange es.length).map idx = es := by
    apply List.ext_getElem
    · simp
    · intro i hi hj; simp [idx]
  let across (e : Edge v) := s e.1 ^^ s e.2
  calc
    (cutEdges es s).length = (((List.finRange es.length).map idx).filter across).length := by
      rw [List.filter_map,List.length_map]
      rfl
    _ = (es.filter across).length := congrArg (fun l => (l.filter across).length) restore

theorem nontrivial_cut_not_tight {es : List (Edge v)} {G : Presentation es.length}
    (cubic : Cubic es) (conn : CyclicallyFourConnected es) (cover : ThirdCover G)
    (s : Fin v → Bool) (left : 2 ≤ order s) (right : 2 ≤ order fun i => !s i) :
    ¬ ∀ x, G.PerfectMatching x → hits (cutEdges es s) x = 1 := by
  intro tight
  have three := tight_cut_size_three cover (cutEdges es s) tight
  rw [cut_edges_count] at three
  have four := no_nontrivial_small_cut cubic conn s left right
  omega

end HomologicalSnark.CubicCuts

namespace HomologicalSnark
open Presentation

/-- A fractional matching cover contains a perfect matching. Its complementary
two-factor witnesses that the pulled-back pentagon functional is nonzero on cycles. -/
theorem brick_branch_nonzero_functional {G : Presentation m} (h : PetersenBrickBranch G)
    (cover : ThirdCover G) : ∃ edges : List (Fin m),
    (∃ z : G.Cycle, parity edges z.val = true) ∧ ∀ x, G.Factor x → parity edges x = true := by
  obtain ⟨edges,odd⟩ := brick_branch_hyperplane h
  have size := cover.size_eq
  have pos := cover.positive
  cases eq : cover.matchings with
  | nil => rw [eq] at size; simp only [List.length_nil] at size; omega
  | cons x xs =>
    have perfect := cover.perfect x (eq ▸ List.mem_cons_self)
    have factor : G.Factor (~~~x) := perfect
    exact ⟨edges,⟨⟨_,factor.isCycle⟩,odd _ factor⟩,odd⟩

end HomologicalSnark
