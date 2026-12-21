import SnarkRank.Supplement
import SnarkRank.GoldMatrices
import SnarkRank.Reflection
import SnarkRank.Critical
import SnarkRank.Families
import SnarkRank.Exact
import SnarkRank.ExactInputs
import SnarkRank.FlowerCover
import SnarkRank.GoldCover
import SnarkRank.FlowerGeometry
import SnarkRank.Noncolour
import SnarkRank.Caps
import SnarkRank.Tait
import SnarkRank.Dimensions
import SnarkRank.Limits
import SnarkRank.Deletions

/-!
Bounded and Unbounded Homological Sum-Free Obstructions on Snarks.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. December 13, 2026.
See README.md for the theorem index and the external inputs.
-/
namespace SnarkRank

theorem blanusa_plateaux (k : Nat) (hk : 3 ≤ k) :
    (Bl.family false 2).HasRank 4 ∧ (Bl.family true 2).HasRank 5 ∧
    (Bl.family false k).HasRank 5 ∧ (Bl.family true k).HasRank 6 :=
  ⟨Bl.two.1,Bl.two.2,Bl.plateaux k hk⟩

theorem goldberg (k : Nat) (large : 5 ≤ k) (odd : k%2 = 1) :
    (∀ x : BitVec k, x ≠ 0 → (Gold.graph k).Forbidden (Gold.six x)) ∧
    (∃ r, (Gold.graph k).HasRank r ∧ k ≤ r ∧ r ≤ 4*k) ∧
    Census.G3.HasRank 10 ∧ Census.TG3.HasRank 10 :=
  ⟨Gold.saturation (by omega) odd,Gold.growth (by omega) odd,
    Census.G3.rank,Census.TG3.rank⟩

/-- On any non-colourable cubic star system, only the existence of a
cover with exactly two odd circuits is needed for both minima. -/
theorem two_minima {n} {ss : List (Bl.Star n)} (cub : Colour.Cubic ss)
    (nc : ¬Colour.Delete ss 0) (C : Colour.Cover n) (ok : C.valid ss) (two : C.oddCount = 2) :
    Colour.Resistance ss 2 ∧ Colour.Oddness ss 2 := by
  have lower (B : Colour.Cover n) (h : B.valid ss) : 2 ≤ B.oddCount := by
    by_cases le : 2 ≤ B.oddCount
    · exact le
    obtain ⟨f,b,p,d,l⟩ := B.delete h
    exact (nc (Colour.restoreOne cub ⟨f,b,p,d,by omega⟩)).elim
  have ho : Colour.Oddness ss 2 := ⟨⟨C,ok,two⟩,lower⟩
  exact ⟨Colour.resistanceTwo cub nc ho,ho⟩
namespace Families
open Colour

theorem cellOrder (g sw : Bool) (k : Nat) :
    (cells g sw k).length = (if g then 8 else 4)*k := by
  have size (i : Fin k) : ((cell g (sw && i.val == 0)).map (renameStar (loc g i))).length =
      (if g then 8 else 4) := by cases g <;> rfl
  have aux (xs : List (Fin k)) :
      (xs.map (fun i => ((cell g (sw && i.val == 0)).map
        (renameStar (loc g i))).length)).sum = (if g then 8 else 4)*xs.length := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      rw [List.map_cons,List.sum_cons,ih,size,List.length_cons,Nat.mul_succ,Nat.add_comm]
  simpa only [cells,List.length_flatMap,Function.comp_def,List.length_finRange]
    using aux (List.finRange k)

/-- Theorem 1.5(2), with no non-colourability or oddness hypotheses. -/
theorem separation (k : Nat) (large : 5 ≤ k) (odd : k%2 = 1) :
    (flower k).length = 4*k ∧ (gold k).length = 8*k ∧
    Oddness (flower k) 2 ∧ Oddness (gold k) 2 ∧
    Resistance (flower k) 2 ∧ Resistance (gold k) 2 ∧
    HomologicalSnark.FlowerCells.HasRank k (2*k) ∧
    ∃ r, (Gold.graph k).HasRank r ∧ k ≤ r ∧ r ≤ 4*k := by
  obtain ⟨C,hC,tC⟩ := FlowerCover.existsCover large odd
  obtain ⟨D,hD,tD⟩ := GoldCover.existsCover large odd
  have j := flowerNoncolour k odd
  have g := goldNoncolour k odd
  have jo := (two_minima (cubicCells false true (by omega)) j C hC tC).2
  have go := (two_minima (cubicCells true false (by omega)) g D hD tD).2
  exact ⟨cellOrder false true k,cellOrder true false k,jo,go,
    second_separation k large odd j g jo go⟩
end Families
end SnarkRank
