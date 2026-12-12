import HomologicalSnark.LowRank
import HomologicalSnark.Blanusa

/-! The integer-to-binary implication in Theorem 3.1 and the Petersen pentagon.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark
open Presentation

/-- In a cubic graph a perfect matching is the complement of a two-factor. -/
def Presentation.PerfectMatching (G : Presentation m) (x : BitVec m) := G.Factor (~~~x)

def edgeWeight (e : Fin m) : List (Int × BitVec m) → Int
  | [] => 0
  | (a, x) :: xs => (if x.getLsbD e.val then a else 0) + edgeWeight e xs

/-- Membership of the all-ones edge vector in the integer matching lattice. -/
def Presentation.MatchingLatticeOne (G : Presentation m) : Prop :=
  ∃ ts : List (Int × BitVec m), (∀ t ∈ ts, G.PerfectMatching t.2) ∧ ∀ e, edgeWeight e ts = 1

private def oddTerms : List (Int × BitVec m) → List (BitVec m)
  | [] => []
  | (a,x) :: xs => if a % 2 = 1 then x :: oddTerms xs else oddTerms xs

private theorem addParity (a b : Int) (bit : Bool) :
    decide (((if bit then a else 0) + b) % 2 = 1) =
      ((decide (a % 2 = 1) && bit) ^^ decide (b % 2 = 1)) := by
  cases bit <;> by_cases ha : a % 2 = 1 <;> by_cases hb : b % 2 = 1 <;> simp [ha, hb] <;> omega

private theorem oddTerms_bit (e : Fin m) (xs : List (Int × BitVec m)) :
    (cycleListSum (oddTerms xs)).getLsbD e.val = decide (edgeWeight e xs % 2 = 1) := by
  induction xs with
  | nil => simp [cycleListSum, oddTerms, edgeWeight]
  | cons t xs ih =>
    obtain ⟨a,x⟩ := t
    rw [edgeWeight, addParity]
    by_cases ha : a % 2 = 1 <;>
      simp only [oddTerms, ha, ite_true, ite_false, cycleListSum, BitVec.getLsbD_xor,
        ih, decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.false_xor]

theorem cycleListSum_complements (xs : List (BitVec m)) :
    cycleListSum (xs.map (fun x => ~~~x)) =
      if xs.length % 2 = 0 then cycleListSum xs else ~~~(cycleListSum xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases he : xs.length % 2 = 0 <;>
      have hn : (xs.length + 1) % 2 = (if xs.length % 2 = 0 then 1 else 0) := by
        split <;> omega
    all_goals
      simp only [List.map_cons, cycleListSum, ih, List.length_cons, hn, he, ite_false, ite_true,
        Nat.one_ne_zero]
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
      cases x.getLsbD i <;> cases (cycleListSum xs).getLsbD i <;> rfl

private theorem listSum_of_factors {G : Presentation m} (xs : List (BitVec m))
    (hf : ∀ x ∈ xs, G.Factor x) : G.IsCycle (cycleListSum xs) := by
  induction xs with
  | nil => exact G.zero_isCycle
  | cons x xs ih => exact xor_isCycle (hf x (by simp)).isCycle (ih (fun y hy => hf y (by simp [hy])))

theorem bitAt (i j : Fin m) : (Star.bit i).getLsbD j.val = decide (i.val = j.val) := by
  change ((1#m) <<< i.val).getLsbD j.val = _
  rw [← BitVec.twoPow_eq, BitVec.getLsbD_twoPow]
  simp [i.isLt]

def Presentation.HasCubicVertex (G : Presentation m) : Prop :=
  ∃ a b c : Fin m, (a,b,c) ∈ G.stars ∧ a.val ≠ b.val ∧ a.val ≠ c.val ∧ b.val ≠ c.val

theorem all_edges_not_cycle {G : Presentation m} (h : G.HasCubicVertex) :
    ¬ G.IsCycle (BitVec.allOnes m) := by
  obtain ⟨a,b,c,mem,ab,ac,bc⟩ := h
  intro cycle
  have loc := cycle (a,b,c) mem
  simp only [BitVec.allOnes_and, Star.pairs, List.mem_cons, List.not_mem_nil, or_false] at loc
  rcases loc with eq | eq | eq | eq
  · have hb := congrArg (fun x : BitVec m => x.getLsbD a.val) eq
    simp only [Star.mask, BitVec.getLsbD_or, bitAt, decide_true, Bool.true_or] at hb
    simp at hb
  · have hb := congrArg (fun x : BitVec m => x.getLsbD c.val) eq
    simp only [Star.mask, BitVec.getLsbD_or, BitVec.getLsbD_xor, bitAt, ac, bc, decide_true,
      decide_false, Bool.false_or, Bool.false_xor, reduceCtorEq] at hb
  · have hb := congrArg (fun x : BitVec m => x.getLsbD b.val) eq
    simp only [Star.mask, BitVec.getLsbD_or, BitVec.getLsbD_xor, bitAt, ab, Ne.symm bc,
      decide_false, decide_true, Bool.false_or, Bool.true_or, Bool.false_xor, reduceCtorEq] at hb
  · have hb := congrArg (fun x : BitVec m => x.getLsbD a.val) eq
    simp only [Star.mask, BitVec.getLsbD_or, BitVec.getLsbD_xor, bitAt, Ne.symm ab, Ne.symm ac,
      decide_false, decide_true, Bool.true_or, Bool.true_xor, Bool.not_false, Bool.not_true,
      reduceCtorEq] at hb

private theorem oddTerms_match {G : Presentation m} (ts : List (Int × BitVec m))
    (hm : ∀ t ∈ ts, G.PerfectMatching t.2) : ∀ x ∈ oddTerms ts, G.PerfectMatching x := by
  induction ts with
  | nil => simp [oddTerms]
  | cons t xs ih =>
    obtain ⟨a,x⟩ := t
    have h := ih (fun y hy => hm y (by simp [hy]))
    by_cases ha : a % 2 = 1
    · simp only [oddTerms, ite_eq_left ha, List.forall_mem_cons]
      exact ⟨hm (a,x) (by simp), h⟩
    · simpa only [oddTerms, ite_eq_right ha] using h

/-- The odd zero-sum in Theorem 3.1 from an integer lattice witness, allowing signed coefficients. -/
theorem matching_lattice_odd_zero_sum {G : Presentation m} (vertex : G.HasCubicVertex)
    (lattice : G.MatchingLatticeOne) :
    ∃ fs : List (BitVec m), (∀ f ∈ fs, G.Factor f) ∧ fs.length % 2 = 1 ∧ cycleListSum fs = 0 := by
  obtain ⟨ts, matchings, weight⟩ := lattice
  let ms := oddTerms ts
  let fs := ms.map (fun x => ~~~x)
  have full : cycleListSum ms = BitVec.allOnes m := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_allOnes, decide_eq_true hi]
    rw [show ms = oddTerms ts from rfl, oddTerms_bit ⟨i,hi⟩, weight]
    decide
  have hf : ∀ f ∈ fs, G.Factor f := by
    intro f h
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    exact oddTerms_match ts matchings x hx
  have eq := cycleListSum_complements ms
  rw [full] at eq
  have odd : ms.length % 2 ≠ 0 := by
    intro ev
    have h := listSum_of_factors fs hf
    change G.IsCycle (cycleListSum (ms.map _)) at h
    rw [eq, ite_eq_left ev] at h
    exact all_edges_not_cycle vertex h
  refine ⟨fs, hf, ?_, ?_⟩
  · have : fs.length = ms.length := List.length_map _
    omega
  · simpa [fs, odd] using eq

theorem matching_lattice_no_low_rank {G : Presentation m} (vertex : G.HasCubicVertex)
    (lattice : G.MatchingLatticeOne) (L : G.CycleMap r) (small : r ≤ 3) : ¬ L.SumFreeImage := by
  obtain ⟨fs, hf, odd, zero⟩ := matching_lattice_odd_zero_sum vertex lattice
  cases r with
  | zero =>
    cases fs with
    | nil => simp at odd
    | cons f fs =>
      intro sf
      apply sf f f f (hf _ (by simp)) (hf _ (by simp)) (hf _ (by simp))
      exact BitVec.of_length_zero
  | succ r => exact odd_zero_sum_no_low_rank fs hf odd zero (by omega) small L

end HomologicalSnark
