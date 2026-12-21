import HomologicalSnark.SeparatingBarrier
import HomologicalSnark.BirkhoffVonNeumann

/-! A necessary structure at every failed leaf of the original graph.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.CutDecomposition
open Presentation ActiveEdmonds BridgelessMatching
open scoped Classical

/-- A matching separating the two shores. At order ten every one of
its five edges crosses the cut. -/
def SeparatingObstruction (G : Presentation m) : Prop :=
  ∃ (H : Model G) (_ : Realizes H) (M : H.Matching) (S : Finset (Vertices G)),
    Odd S.card ∧ H.cut S ⊆ M.val ∧ Odd (H.cut S).card ∧ 5 ≤ (H.cut S).card ∧
    (H.cut S).card ≤ S.card ∧ (H.cut S).card ≤ Sᶜ.card ∧
    (G.stars.length = 10 → S.card = 5 ∧ Sᶜ.card = 5 ∧ H.cut S = M.val) ∧
    ∀ e, ∃ N : H.Matching, e ∈ N.val ∧ H.cutMass (H.indicator N) S = 1

structure BarrierLeaf (G : Presentation m) : Prop where
  terminal : TerminalComponent G
  lower : 10 ≤ G.stars.length
  simple : ∀ u : Fin G.stars.length, (neighbours G u).card = 3 ∧ ∀ v ∈ neighbours G u,
    ∃! e, e ∈ starList (G.stars.get u) ∧ e ∈ starList (G.stars.get v)
  noFour : ¬ FourCover G
  nonBvn : ¬ BirkhoffVonNeumann G
  obstruction : SeparatingObstruction G

theorem lattice_barrier_leaf {G : Presentation m} (term : TerminalComponent G) (law : UniformLaw G)
    (fail : ¬ G.MatchingLatticeOne) : BarrierLeaf G := by
  have lower : 10 ≤ G.stars.length := le_of_not_gt (fun lt =>
    fail (lattice_one_of_order_lt_ten term.distinct term.ends law lt))
  refine ⟨term,lower,terminal_simple term (by omega),fun four =>
    fail (lattice_one_of_four term.distinct four),fun bvn =>
    fail (bvn_covers term.distinct bvn).1,?_⟩
  obtain ⟨H,real⟩ := exists_model term.distinct term.ends
  obtain ⟨M,S,odd,sub,oddCut,big,left,right,sep⟩ :=
    separating_barrier real term.distinct term.ends law fail
  refine ⟨H,real,M,S,odd,sub,oddCut,big,left,right,?_,sep⟩
  intro ten
  have total := Finset.card_add_card_compl S
  rw [Fintype.card_fin] at total
  have card := H.matching_incidence_count M Finset.univ
  simp only [Finset.mem_univ,ite_true,Finset.sum_const,smul_eq_mul,Finset.card_univ,
    Fintype.card_fin] at card
  exact ⟨by omega,by omega,Finset.eq_of_subset_of_card_le sub (by omega)⟩

theorem barrier_leaf {G : Presentation m} (term : TerminalComponent G) (law : UniformLaw G)
    (fail : ¬ OddMatchingCover G) : BarrierLeaf G :=
  lattice_barrier_leaf term law (fun lat => fail (odd_cover_of_lattice_one term.distinct lat))

/-- All of the hypotheses on the failed component are derived along
the given tree, including the fractional law used to select the matching. -/
theorem barrier_leaves {G : Presentation m} (I : EdgeIncidence G)
    (hb : CubicCuts.Bridgeless (edgeList I)) (conn : (supportGraph (edgeList I)).Connected)
    (t : Tree G) : AllLeaves (fun H => ¬ OddMatchingCover H → BarrierLeaf H) t := by
  have go {H : Presentation m} (tree : Tree H) (law : UniformLaw H)
      (hs : AllLeaves TerminalComponent tree) :
      AllLeaves (fun P => ¬ OddMatchingCover P → BarrierLeaf P) tree := by
    induction tree with
    | leaf => exact barrier_leaf hs law
    | branch d _ _ l r => exact ⟨l (law.left d) hs.1,r (law.right d) hs.2⟩
  exact go t (Edmonds.uniformLaw I hb) (connected_matching_covered_leaves I hb conn t)

theorem odd_cover_without_barriers {G : Presentation m} (I : EdgeIncidence G)
    (hb : CubicCuts.Bridgeless (edgeList I)) (conn : (supportGraph (edgeList I)).Connected)
    (t : Tree G) (none : ¬ SomeLeaf BarrierLeaf t) : OddMatchingCover G := by
  have lift {H : Presentation m} (tree : Tree H) :
      AllLeaves (fun P => ¬ OddMatchingCover P → BarrierLeaf P) tree →
      SomeLeaf (fun K => ¬ OddMatchingCover K) tree → SomeLeaf BarrierLeaf tree := by
    induction tree with
    | leaf => exact fun h => h
    | branch _ _ _ l r =>
      intro hs h
      exact h.elim (fun x => Or.inl (l hs.1 x)) (fun x => Or.inr (r hs.2 x))
  by_contra fail
  exact none (lift t (barrier_leaves I hb conn t) ((missing_cover_iff_leaf t).mp fail))

end HomologicalSnark.CutDecomposition
