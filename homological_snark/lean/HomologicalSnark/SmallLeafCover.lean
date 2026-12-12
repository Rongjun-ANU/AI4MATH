import HomologicalSnark.AlternatingSpace
import HomologicalSnark.LatticeGluing
import HomologicalSnark.TerminalNeighbours

/-! Disjoint matchings from the inherited fractional cover on small leaves.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.CutDecomposition
open Presentation

private def activePart (G : Presentation m) (x : BitVec m) : Finset (Fin m) :=
  selected x (G.stars.flatMap starList).toFinset

private theorem active_mem {G : Presentation m} {x : BitVec m} {e : Fin m} :
    e ∈ activePart G x ↔ incident G.stars e ∧ x.getLsbD e.val = true := by
  simp only [activePart,selected,Finset.mem_filter,List.mem_toFinset]
  simp [incident,List.mem_flatMap,touches,starList]

private theorem active_card (G : Presentation m) (x : BitVec m) : (activePart G x).card = activeSize G x := by
  classical
  unfold activePart selected
  rw [Finset.card_eq_sum_ones,Finset.sum_filter]
  unfold activeSize
  conv_rhs => rw [← Finset.sum_filter]
  have eq : Finset.univ.filter (fun e : Fin m => e ∈ G.stars.flatMap starList) =
      (G.stars.flatMap starList).toFinset := by ext e; simp
  rw [eq]
  apply Finset.sum_congr rfl
  intro e _
  cases h : x.getLsbD e.val <;> rfl

private theorem mean_hits (G : Presentation m) (law : UniformLaw G) (S : Finset (Fin m)) :
    (S.card : ℝ) * (1/3) = ∑ i ∈ law.support, law.weight i * (selected (law.matching i) S).card := by
  classical
  calc
    _ = ∑ _e ∈ S, (1/3 : ℝ) := by simp
    _ = ∑ e ∈ S, ∑ i ∈ law.support, law.weight i *
        (if (law.matching i).getLsbD e.val then 1 else 0) :=
      Finset.sum_congr rfl (fun e _ => (law.marginal e).symm)
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.mul_sum,Finset.sum_boole]
      rfl

/-- On at most six vertices a positive-weight perfect matching has at most
three edges. Its expected intersection with a random matching is at most
one, and its self-intersection is strict at the three-edge threshold. -/
theorem small_disjoint {G : Presentation m} (law : UniformLaw G) (dist : DistinctStars G)
    (ends : TwoEnds G) (small : G.stars.length ≤ 6) :
    ∃ x y, G.PerfectMatching x ∧ G.PerfectMatching y ∧
      ∀ e, incident G.stars e → x.getLsbD e.val = true → y.getLsbD e.val = false := by
  classical
  obtain ⟨k,hk,pos⟩ : ∃ k ∈ law.support, 0 < law.weight k := by
    by_contra! no
    have h := Finset.sum_nonpos no
    rw [law.total] at h
    norm_num at h
  let x := law.matching k
  let S := activePart G x
  let count (i : law.ι) := (selected (law.matching i) S).card
  have size : 2*S.card = G.stars.length := by
    rw [show S.card = activeSize G x from active_card G x,twice_activeSize ends]
    have deg (s : Star m) (hs : s ∈ G.stars) : degreeAt s x = 1 :=
      (matching_at_star_iff (dist s hs)).mp (law.perfect k hk s hs)
    rw [List.map_congr_left deg]
    simp
  have self : count k = S.card := congrArg Finset.card (Finset.filter_true_of_mem
    (fun e he => (active_mem.mp he).2))
  obtain ⟨j,hj,zero⟩ : ∃ j ∈ law.support, count j = 0 := by
    by_contra! no
    have lower (i) (hi : i ∈ law.support) : 1 ≤ count i := Nat.one_le_iff_ne_zero.mpr (no i hi)
    let mass i := law.weight i * (count i : ℝ)
    have bound (i) (hi : i ∈ law.support) : law.weight i ≤ mass i := by
      exact le_mul_of_one_le_right (law.nonneg i hi) (by exact_mod_cast lower i hi)
    have mean : (S.card : ℝ) * (1/3) = ∑ i ∈ law.support, mass i := mean_hits G law S
    have lo := Finset.sum_le_sum bound
    rw [law.total,← mean] at lo
    have s3 : 3 ≤ S.card := by exact_mod_cast (show (3:ℝ) ≤ S.card by linarith)
    have eq : S.card = 3 := by omega
    have strict : law.weight k < mass k := by
      change law.weight k < law.weight k * (count k : ℝ)
      rw [self,eq]
      push_cast
      linarith
    have lt := Finset.sum_lt_sum bound ⟨k,hk,strict⟩
    rw [law.total,← mean,eq] at lt
    norm_num at lt
  refine ⟨x,law.matching j,law.perfect k hk,law.perfect j hj,fun e active one => ?_⟩
  cases b : (law.matching j).getLsbD e.val
  · rfl
  · have hit : e ∈ selected (law.matching j) S := Finset.mem_filter.mpr ⟨active_mem.mpr ⟨active,one⟩,b⟩
    exact False.elim ((Nat.ne_of_gt (Finset.card_pos.mpr ⟨e,hit⟩)) zero)

private theorem complete_row : ∀ a b c d e f : Bool,
    a.toNat+b.toNat+c.toNat = 1 → d.toNat+e.toNat+f.toNat = 1 →
    (a = true → d = false) → (b = true → e = false) → (c = true → f = false) →
    (!(a || d)).toNat + (!(b || e)).toNat + (!(c || f)).toNat = 1 := by decide

/-- Completing two disjoint matchings gives three integer generators whose
sum is one on each active edge. -/
theorem lattice_one_of_disjoint {G : Presentation m} (dist : DistinctStars G)
    {x y : BitVec m} (hx : G.PerfectMatching x) (hy : G.PerfectMatching y)
    (disjoint : ∀ e : Fin m, incident G.stars e →
      x.getLsbD e.val = true → y.getLsbD e.val = false) : G.MatchingLatticeOne := by
  let z := ~~~(x ||| y)
  have hz : G.PerfectMatching z := by
    intro s hs
    apply (matching_at_star_iff (dist s hs)).mpr
    have dx := (matching_at_star_iff (dist s hs)).mp (hx s hs)
    have dy := (matching_at_star_iff (dist s hs)).mp (hy s hs)
    simp only [z,degreeAt,BitVec.getLsbD_not,BitVec.getLsbD_or,Fin.isLt,decide_true,Bool.true_and]
    exact complete_row _ _ _ _ _ _ dx dy (disjoint _ ⟨s,hs,.inl rfl⟩)
      (disjoint _ ⟨s,hs,.inr (.inl rfl)⟩) (disjoint _ ⟨s,hs,.inr (.inr rfl)⟩)
  apply lattice_one_of_active hx [(1,x),(1,y),(1,z)] (by simp [hx,hy,hz])
  intro e he
  have avoid := disjoint e he
  simp only [edgeWeight,z,BitVec.getLsbD_not,BitVec.getLsbD_or,Fin.isLt,decide_true,Bool.true_and]
  cases a : x.getLsbD e.val <;> cases b : y.getLsbD e.val <;> simp_all

theorem lattice_one_of_small {G : Presentation m} (law : UniformLaw G) (dist : DistinctStars G)
    (ends : TwoEnds G) (small : G.stars.length ≤ 6) : G.MatchingLatticeOne := by
  obtain ⟨_,_,hx,hy,disjoint⟩ := small_disjoint law dist ends small
  exact lattice_one_of_disjoint dist hx hy disjoint

theorem odd_cover_of_lattice_one {G : Presentation m} (dist : DistinctStars G)
    (integerCover : G.MatchingLatticeOne) : OddMatchingCover G := by
  apply (odd_sum_iff_odd_matching_cover G).mp
  cases stars : G.stars with
  | nil => exact ⟨[0],by simp [Factor,stars],by simp,by simp [cycleListSum]⟩
  | cons s ss =>
    have hs : s ∈ G.stars := by simp [stars]
    obtain ⟨ab,ac,bc⟩ := dist s hs
    exact matching_lattice_odd_zero_sum ⟨s.1,s.2.1,s.2.2,hs,fun e => ab (Fin.ext e),
      fun e => ac (Fin.ext e),fun e => bc (Fin.ext e)⟩ integerCover

theorem odd_cover_of_small {G : Presentation m} (law : UniformLaw G) (dist : DistinctStars G)
    (ends : TwoEnds G) (small : G.stars.length ≤ 6) : OddMatchingCover G :=
  odd_cover_of_lattice_one dist (lattice_one_of_small law dist ends small)

/-- A leaf of any tight-cut tree that fails the odd-cover test is a simple
cubic graph with at least eight vertices. -/
theorem failed_cover_leaves {G : Presentation m} (I : EdgeIncidence G)
    (hb : CubicCuts.Bridgeless (BridgelessMatching.edgeList I))
    (conn : (BridgelessMatching.supportGraph (BridgelessMatching.edgeList I)).Connected) (t : Tree G) :
    AllLeaves (fun H => ¬ OddMatchingCover H → 8 ≤ H.stars.length ∧
      ∀ u : Fin H.stars.length, (neighbours H u).card = 3 ∧ ∀ v ∈ neighbours H u,
        ∃! e, e ∈ starList (H.stars.get u) ∧ e ∈ starList (H.stars.get v)) t := by
  have go {H : Presentation m} (tree : Tree H) (law : UniformLaw H) (hs : AllLeaves TerminalComponent tree) :
      AllLeaves (fun P => ¬ OddMatchingCover P → 8 ≤ P.stars.length ∧
        ∀ u : Fin P.stars.length, (neighbours P u).card = 3 ∧ ∀ v ∈ neighbours P u,
          ∃! e, e ∈ starList (P.stars.get u) ∧ e ∈ starList (P.stars.get v)) tree := by
    induction tree with
    | @leaf P stop =>
      intro no
      have h : TerminalComponent P := hs
      have lower : ¬ P.stars.length ≤ 6 := fun small => no (odd_cover_of_small law h.distinct h.ends small)
      obtain ⟨k,hk⟩ := even_vertices h.ends
      exact ⟨by omega,terminal_simple h (by omega)⟩
    | branch d _ _ l r => exact ⟨l (law.left d) hs.1,r (law.right d) hs.2⟩
  exact go t (Edmonds.uniformLaw I hb) (connected_matching_covered_leaves I hb conn t)

end HomologicalSnark.CutDecomposition
