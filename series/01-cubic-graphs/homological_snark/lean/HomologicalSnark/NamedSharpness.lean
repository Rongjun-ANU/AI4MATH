import HomologicalSnark.NamedExamples
import HomologicalSnark.CutDecomposition

/-! The Petersen double and its explicit tight three-edge cut.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.NamedExamples
open Presentation CutDecomposition

def doubleShore (i : Fin doublePetersen.stars.length) := decide (i.val ≤ 10)
def doubleCut : Star 30 := (17,23,29)

theorem double_cut_labels : (doubleEdges.filter fun e => (decide (e.1 ≤ 10)) ^^ (decide (e.2 ≤ 10))) =
    [(14,10),(10,15),(1,11)] := by decide +kernel

theorem double_two_edges : (doubleEdges.filter fun e => (decide (e.1 < 10)) ^^ (decide (e.2 < 10))) =
    [(0,10),(1,11)] := by decide +kernel

/-- The crossing test normalizes the order of the two endpoints before
testing incidence on the two shores. -/
private def sideHit (G : Presentation m) (p : Fin G.stars.length → Bool)
    (e : Fin m) (b : Bool) :=
  (List.finRange G.stars.length).any fun v =>
    p v == b && (starList G.stars[v.val]).contains e

private theorem crosses_iff_hit (G : Presentation m) (p : Fin G.stars.length → Bool)
    (e : Fin m) :
    crosses G p e ↔ (sideHit G p e true && sideHit G p e false) = true := by
  simp only [sideHit,Bool.and_eq_true,List.any_eq_true,List.mem_finRange,true_and,
    beq_iff_eq,List.contains_iff_mem,starList,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨x,y,h,hx,hy⟩
    cases a : p x <;> cases b : p y <;> simp [a,b] at h
    · exact ⟨⟨y,b,hy⟩,x,a,hx⟩
    · exact ⟨⟨x,a,hx⟩,y,b,hy⟩
  · rintro ⟨⟨x,hx,ex⟩,⟨y,hy,ey⟩⟩
    exact ⟨x,y,by simp [hx,hy],ex,ey⟩

set_option maxRecDepth 16000
set_option maxHeartbeats 800000

theorem double_crosses (e : Fin 30) :
    crosses doublePetersen doubleShore e ↔ touches doubleCut e := by
  rw [crosses_iff_hit]
  exact (show ∀ e, (sideHit doublePetersen doubleShore e true &&
    sideHit doublePetersen doubleShore e false) = true ↔
      e = doubleCut.1 ∨ e = doubleCut.2.1 ∨ e = doubleCut.2.2 from by decide +kernel) e

theorem double_tight (x : BitVec 30) (hx : doublePetersen.PerfectMatching x) :
    degreeAt doubleCut x = 1 := by
  have test : (doublePetersenFactors.all fun f => degreeAt doubleCut (~~~f) == 1) = true :=
    by decide +kernel
  simp only [List.all_eq_true,beq_iff_eq] at test
  simpa only [BitVec.not_not] using test _ ((doublePetersen_exact.1 _).mpr hx)

def doubleSplit : Split doublePetersen where
  shore := doubleShore
  largeL := by decide +kernel
  largeR := by decide +kernel
  cut := doubleCut
  distinct := by decide +kernel
  cut_edges := double_crosses
  tight := double_tight

/-- Contracting vertices 0 through 10 leaves the second copy of the
Petersen graph, with the edge (1,11) replacing its missing edge. -/
def secondCopy : Fin 15 → Fin 30 :=
  fun i => ([29,14,15,16,17,18,19,20,21,22,23,24,25,26,27] : List (Fin 30))[i.val]!

private theorem sort_eq {xs ys : List (Fin 30)} (h : xs.Perm ys) :
    xs.mergeSort = ys.mergeSort := by
  let le (a b : Fin 30) := decide (a ≤ b)
  have sorted := List.pairwise_mergeSort (le := le)
    (by simp [le]; intros; omega) (by simp [le]; intros; omega)
  exact List.Perm.eq_of_pairwise
    (fun a b _ _ ab ba => by simp only [le,decide_eq_true_eq] at ab ba; omega)
    (sorted xs) (sorted ys)
    ((List.mergeSort_perm _ _).trans (h.trans (List.mergeSort_perm _ _).symm))

theorem double_contraction : IsPetersen doubleSplit.rightGraph := by
  refine ⟨secondCopy,by decide +kernel, List.Perm.of_eq ?_⟩
  let tail := (doubleSplit.rightGraph.stars.drop 2).map fun s => (starList s).mergeSort
  change ([29,17,23] : List (Fin 30)).mergeSort :: [29,14,24].mergeSort :: tail =
    [17,23,29].mergeSort :: [14,24,29].mergeSort :: tail
  rw [sort_eq (xs := [29,17,23]) (ys := [17,23,29]) (by decide +kernel),
    sort_eq (xs := [29,14,24]) (ys := [14,24,29]) (by decide +kernel)]

theorem double_rank_one : doublePetersen.HasRank 1 := by
  apply petersen_restriction_rank_one secondCopy
  intro x hx
  have test : (doublePetersenFactors.all fun f =>
      decide (petersen.Factor (restrictEdges secondCopy f))) = true := by decide +kernel
  simp only [List.all_eq_true,decide_eq_true_eq] at test
  unfold PerfectMatching
  rw [← restrict_complement]
  exact test _ ((doublePetersen_exact.1 _).mpr hx)

theorem double_pentagon (x : BitVec 30) (hx : doublePetersen.PerfectMatching x) :
    hits [4,5,6,7,8] x = 0 ∨ hits [4,5,6,7,8] x = 2 := by
  have test : (doublePetersenFactors.all fun f =>
      hits [4,5,6,7,8] (~~~f) == 0 || hits [4,5,6,7,8] (~~~f) == 2) = true := by decide +kernel
  simp only [List.all_eq_true,Bool.or_eq_true,beq_iff_eq] at test
  simpa only [BitVec.not_not] using test _ ((doublePetersen_exact.1 _).mpr hx)

theorem infinite_minima (k : Nat) : ¬ OddSumLength petersen k ∧ ¬ OddSumLength doublePetersen k :=
  ⟨no_odd_of_rank_one petersen_rank_one k,no_odd_of_rank_one double_rank_one k⟩

end HomologicalSnark.NamedExamples
