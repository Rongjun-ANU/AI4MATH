import HomologicalSnark.BrickIsomorphism
import HomologicalSnark.FactorHyperplane

/-! Three-edge-colourings and existence of the obstruction rank in Theorem 3.1(b).
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark
open Presentation

theorem petersen_branch_has_no_odd_cover {G : Presentation m} (branch : PetersenBrickBranch G) :
    ¬ OddMatchingCover G := (rank_one_iff_no_odd_matching_cover G).mp (brick_branch_rank_one branch)

def DistinctStars (G : Presentation m) :=
  ∀ s ∈ G.stars, s.1 ≠ s.2.1 ∧ s.1 ≠ s.2.2 ∧ s.2.1 ≠ s.2.2

def TaitColorable (G : Presentation m) :=
  ∃ c : Fin m → Fin 3, ∀ s ∈ G.stars, c s.1 ≠ c s.2.1 ∧ c s.1 ≠ c s.2.2 ∧ c s.2.1 ≠ c s.2.2

private def colourMask (c : Fin m → Fin 3) (k : Fin 3) : BitVec m :=
  (BitVec.ofBoolListLE (List.ofFn fun i => decide (c i = k))).cast (by simp)

private theorem colour_bit (c : Fin m → Fin 3) (k : Fin 3) (i : Fin m) :
    (colourMask c k).getLsbD i.val = decide (c i = k) := by
  simp only [colourMask,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD,List.getElem?_ofFn,dite_eq_left i.isLt,Option.getD_some]

private def missing (a b : Bool) : Fin 3 := if !a then 0 else if !b then 1 else 2
private def oneMissing (a b c : Bool) := (!a).toNat + (!b).toNat + (!c).toNat = 1

private theorem zero_bit (j : Nat) : (0 : BitVec m).getLsbD j = false := by simp

/-- An edge has the colour of the factor omitting it. The star calculation uses
the degree-two condition on all three factors and the zero sum on each edge. -/
theorem tait_colourable_iff_zero_forbidden (G : Presentation m) (dist : DistinctStars G) :
    TaitColorable G ↔ G.Forbidden 0 := by
  constructor
  · rintro ⟨c,proper⟩
    have once : ∀ a b d k : Fin 3, a ≠ b → a ≠ d → b ≠ d →
        (decide (a=k)).toNat + (decide (b=k)).toNat + (decide (d=k)).toNat = 1 := by decide
    have fac (k : Fin 3) : G.Factor (~~~(colourMask c k)) := by
      intro s hs
      apply (matching_at_star_iff (dist s hs)).mpr
      simp only [degreeAt,colour_bit]
      exact once _ _ _ _ (proper s hs).1 (proper s hs).2.1 (proper s hs).2.2
    refine ⟨_,_,_,fac 0,fac 1,fac 2,?_⟩
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let i : Fin m := ⟨j,hj⟩
    have parity : ∀ k : Fin 3, ((!decide (k=0)) ^^ (!decide (k=1)) ^^ (!decide (k=2))) = false := by decide
    simpa only [show j = i.val from rfl,BitVec.getLsbD_xor,BitVec.getLsbD_not,Fin.isLt,decide_true,
      Bool.true_and,colour_bit,zero_bit] using parity (c i)
  · rintro ⟨x,y,z,hx,hy,hz,sum⟩
    have row {v : BitVec m} (hf : G.Factor v) (s : Star m) (hs : s ∈ G.stars) :
        oneMissing (v.getLsbD s.1.val) (v.getLsbD s.2.1.val) (v.getLsbD s.2.2.val) := by
      have localDeg := (matching_at_star_iff (x := ~~~v) (dist s hs)).mp
        (by simpa only [BitVec.not_not] using hf s hs)
      simpa only [degreeAt,BitVec.getLsbD_not,Fin.isLt,decide_true,Bool.true_and,oneMissing] using localDeg
    have even (e : Fin m) := congrArg (fun v : BitVec m => v.getLsbD e.val) sum
    simp only [BitVec.getLsbD_xor,zero_bit] at even
    have localRule : ∀ a b c d e f g h i : Bool,
        oneMissing a b c → oneMissing d e f → oneMissing g h i →
        (a ^^ d ^^ g) = false → (b ^^ e ^^ h) = false → (c ^^ f ^^ i) = false →
        missing a d ≠ missing b e ∧ missing a d ≠ missing c f ∧ missing b e ≠ missing c f := by
      unfold oneMissing missing; decide
    refine ⟨fun e => missing (x.getLsbD e.val) (y.getLsbD e.val),fun s hs => ?_⟩
    exact localRule _ _ _ _ _ _ _ _ _ (row hx s hs) (row hy s hs) (row hz s hs)
      (even s.1) (even s.2.1) (even s.2.2)

private theorem least_dimension {p : Nat → Prop} (n : Nat) (hn : p n) :
    ∃ r, p r ∧ ∀ j, p j → r ≤ j := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    classical
    by_cases smaller : ∃ j, j < n ∧ p j
    · obtain ⟨j,lt,hj⟩ := smaller; exact ih j lt hj
    · exact ⟨n,hn,fun j hj => Nat.le_of_not_gt (fun lt => smaller ⟨j,lt,hj⟩)⟩

theorem rank_exists_of_noncolourable (G : Presentation m) (dist : DistinctStars G)
    (pos : 0 < m) (noncolourable : ¬ TaitColorable G) : ∃ r, G.HasRank r ∧ r ≤ m := by
  let ident : G.CycleMap m := ⟨fun x => x.val,fun _ _ => rfl⟩
  have sf : ident.SumFreeImage := by
    intro a b c ha hb hc eq
    apply noncolourable
    apply (tait_colourable_iff_zero_forbidden G dist).mpr
    refine ⟨a,b,c,ha,hb,hc,?_⟩
    simpa only [ident,CycleMap.read,dite_eq_left ha.isCycle,dite_eq_left hb.isCycle,dite_eq_left hc.isCycle] using eq
  let p (r : Nat) := 0 < r ∧ ∃ L : G.CycleMap r, L.SumFreeImage
  have upper : p m := ⟨pos,ident,sf⟩
  obtain ⟨r,hr,minimal⟩ := least_dimension m upper
  exact ⟨r,⟨hr.1,hr.2,fun j hj map => minimal j ⟨hj,map⟩⟩,minimal m upper⟩

theorem odd_cover_rank_at_least_four (G : Presentation m) (dist : DistinctStars G)
    (pos : 0 < m) (noncolourable : ¬ TaitColorable G) (cover : OddMatchingCover G) :
    ∃ r, G.HasRank r ∧ 4 ≤ r ∧ r ≤ m := by
  obtain ⟨r,hr,upper⟩ := rank_exists_of_noncolourable G dist pos noncolourable
  obtain ⟨L,good⟩ := hr.2.1
  exact ⟨r,hr,Nat.le_of_not_gt (fun low => odd_cover_no_low_rank cover L (by omega) good),upper⟩

theorem matching_lattice_rank_at_least_four (G : Presentation m) (dist : DistinctStars G)
    (vertex : G.HasCubicVertex) (noncolourable : ¬ TaitColorable G) (lattice : G.MatchingLatticeOne) :
    ∃ r, G.HasRank r ∧ 4 ≤ r ∧ r ≤ m := by
  have pos : 0 < m := by obtain ⟨e,_⟩ := vertex; exact Nat.lt_of_le_of_lt (Nat.zero_le _) e.isLt
  exact odd_cover_rank_at_least_four G dist pos noncolourable
    ((odd_sum_iff_odd_matching_cover G).mp (matching_lattice_odd_zero_sum vertex lattice))

end HomologicalSnark
