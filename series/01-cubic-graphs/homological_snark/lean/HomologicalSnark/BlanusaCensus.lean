import HomologicalSnark.BlanusaCoordinates
import HomologicalSnark.CensusCheck

/-! Exact subspace counts in the two graph factor spans. Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.BlanusaCensus
open BinarySubspaces CensusCheck

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

private theorem g1d0b0 : checkBlock CensusData.first first.pool 0 0 = true := by decide +kernel

private theorem g1depth0 : Blocks CensusData.first first.pool 0 1 :=
  (moreBlocks (noBlocks CensusData.first first.pool 0) g1d0b0)

private theorem g1d1b0 : checkBlock CensusData.first first.pool 1 0 = true := by decide +kernel

private theorem g1d1b1 : checkBlock CensusData.first first.pool 1 1 = true := by decide +kernel

private theorem g1d1b2 : checkBlock CensusData.first first.pool 1 2 = true := by decide +kernel

private theorem g1d1b3 : checkBlock CensusData.first first.pool 1 3 = true := by decide +kernel

private theorem g1depth1 : Blocks CensusData.first first.pool 1 4 :=
  (moreBlocks (moreBlocks (moreBlocks (moreBlocks (noBlocks CensusData.first first.pool 1) g1d1b0) g1d1b1) g1d1b2) g1d1b3)

private theorem g1d2b0 : checkBlock CensusData.first first.pool 2 0 = true := by decide +kernel

private theorem g1d2b1 : checkBlock CensusData.first first.pool 2 1 = true := by decide +kernel

private theorem g1d2b2 : checkBlock CensusData.first first.pool 2 2 = true := by decide +kernel

private theorem g1d2b3 : checkBlock CensusData.first first.pool 2 3 = true := by decide +kernel

private theorem g1d2b4 : checkBlock CensusData.first first.pool 2 4 = true := by decide +kernel

private theorem g1d2b5 : checkBlock CensusData.first first.pool 2 5 = true := by decide +kernel

private theorem g1d2b6 : checkBlock CensusData.first first.pool 2 6 = true := by decide +kernel

private theorem g1d2b7 : checkBlock CensusData.first first.pool 2 7 = true := by decide +kernel

private theorem g1d2b8 : checkBlock CensusData.first first.pool 2 8 = true := by decide +kernel

private theorem g1d2b9 : checkBlock CensusData.first first.pool 2 9 = true := by decide +kernel

private theorem g1d2b10 : checkBlock CensusData.first first.pool 2 10 = true := by decide +kernel

private theorem g1d2b11 : checkBlock CensusData.first first.pool 2 11 = true := by decide +kernel

private theorem g1d2b12 : checkBlock CensusData.first first.pool 2 12 = true := by decide +kernel

private theorem g1d2b13 : checkBlock CensusData.first first.pool 2 13 = true := by decide +kernel

private theorem g1d2b14 : checkBlock CensusData.first first.pool 2 14 = true := by decide +kernel

private theorem g1d2b15 : checkBlock CensusData.first first.pool 2 15 = true := by decide +kernel

private theorem g1d2b16 : checkBlock CensusData.first first.pool 2 16 = true := by decide +kernel

private theorem g1d2b17 : checkBlock CensusData.first first.pool 2 17 = true := by decide +kernel

private theorem g1d2b18 : checkBlock CensusData.first first.pool 2 18 = true := by decide +kernel

private theorem g1depth2 : Blocks CensusData.first first.pool 2 19 :=
  (moreBlocks (moreBlocks (moreBlocks (moreBlocks (moreBlocks (moreBlocks (moreBlocks (moreBlocks (moreBlocks (moreBlocks (moreBlocks (moreBlocks (moreBlocks (moreBlocks (moreBlocks (moreBlocks (moreBlocks (moreBlocks (moreBlocks (noBlocks CensusData.first first.pool 2) g1d2b0) g1d2b1) g1d2b2) g1d2b3) g1d2b4) g1d2b5) g1d2b6) g1d2b7) g1d2b8) g1d2b9) g1d2b10) g1d2b11) g1d2b12) g1d2b13) g1d2b14) g1d2b15) g1d2b16) g1d2b17) g1d2b18)

private theorem g1d3b0 : checkBlock CensusData.first first.pool 3 0 = true := by decide +kernel

private theorem g1d3b1 : checkBlock CensusData.first first.pool 3 1 = true := by decide +kernel

private theorem g1d3b2 : checkBlock CensusData.first first.pool 3 2 = true := by decide +kernel

private theorem g1d3b3 : checkBlock CensusData.first first.pool 3 3 = true := by decide +kernel

private theorem g1d3b4 : checkBlock CensusData.first first.pool 3 4 = true := by decide +kernel

private theorem g1d3b5 : checkBlock CensusData.first first.pool 3 5 = true := by decide +kernel

private theorem g1d3b6 : checkBlock CensusData.first first.pool 3 6 = true := by decide +kernel

private theorem g1d3b7 : checkBlock CensusData.first first.pool 3 7 = true := by decide +kernel

private theorem g1d3b8 : checkBlock CensusData.first first.pool 3 8 = true := by decide +kernel

private theorem g1d3b9 : checkBlock CensusData.first first.pool 3 9 = true := by decide +kernel

private theorem g1d3b10 : checkBlock CensusData.first first.pool 3 10 = true := by decide +kernel

private theorem g1d3b11 : checkBlock CensusData.first first.pool 3 11 = true := by decide +kernel

private theorem g1d3b12 : checkBlock CensusData.first first.pool 3 12 = true := by decide +kernel

private theorem g1d3b13 : checkBlock CensusData.first first.pool 3 13 = true := by decide +kernel

private theorem g1d3b14 : checkBlock CensusData.first first.pool 3 14 = true := by decide +kernel

private theorem g1d3b15 : checkBlock CensusData.first first.pool 3 15 = true := by decide +kernel

private theorem g1d3b16 : checkBlock CensusData.first first.pool 3 16 = true := by decide +kernel

private theorem g1d3b17 : checkBlock CensusData.first first.pool 3 17 = true := by decide +kernel

private theorem g1d3b18 : checkBlock CensusData.first first.pool 3 18 = true := by decide +kernel

private theorem g1depth3 : Blocks CensusData.first first.pool 3 19 :=
  (moreBlocks (moreBlocks (moreBlocks (moreBlocks (moreBlocks (moreBlocks (moreBlocks (moreBlocks (moreBlocks (moreBlocks (moreBlocks (moreBlocks (moreBlocks (moreBlocks (moreBlocks (moreBlocks (moreBlocks (moreBlocks (moreBlocks (noBlocks CensusData.first first.pool 3) g1d3b0) g1d3b1) g1d3b2) g1d3b3) g1d3b4) g1d3b5) g1d3b6) g1d3b7) g1d3b8) g1d3b9) g1d3b10) g1d3b11) g1d3b12) g1d3b13) g1d3b14) g1d3b15) g1d3b16) g1d3b17) g1d3b18)

private theorem g1d4b0 : checkBlock CensusData.first first.pool 4 0 = true := by decide +kernel

private theorem g1d4b1 : checkBlock CensusData.first first.pool 4 1 = true := by decide +kernel

private theorem g1d4b2 : checkBlock CensusData.first first.pool 4 2 = true := by decide +kernel

private theorem g1d4b3 : checkBlock CensusData.first first.pool 4 3 = true := by decide +kernel

private theorem g1depth4 : Blocks CensusData.first first.pool 4 4 :=
  (moreBlocks (moreBlocks (moreBlocks (moreBlocks (noBlocks CensusData.first first.pool 4) g1d4b0) g1d4b1) g1d4b2) g1d4b3)

private theorem g1d5b0 : checkBlock CensusData.first first.pool 5 0 = true := by decide +kernel

private theorem g1depth5 : Blocks CensusData.first first.pool 5 1 :=
  (moreBlocks (noBlocks CensusData.first first.pool 5) g1d5b0)

private theorem g1depth6 : Blocks CensusData.first first.pool 6 0 :=
  (noBlocks CensusData.first first.pool 6)

private theorem g1valid : Valid CensusData.first first.pool := by
  intro d hd
  match d with
  | 0 => exact checkedIndex g1depth0 (by decide +kernel)
  | 1 => exact checkedIndex g1depth1 (by decide +kernel)
  | 2 => exact checkedIndex g1depth2 (by decide +kernel)
  | 3 => exact checkedIndex g1depth3 (by decide +kernel)
  | 4 => exact checkedIndex g1depth4 (by decide +kernel)
  | 5 => exact checkedIndex g1depth5 (by decide +kernel)
  | 6 => exact checkedIndex g1depth6 (by decide +kernel)
  | n+7 => omega

theorem first_subspaces (d : Nat) (hd : d < 7) (s : Code) :
    s ∈ codes CensusData.first d ↔ IsSubspaceOfDim first.pool s d :=
  exact_codes g1valid (by decide +kernel) first_coordinates.zero_allowed d hd s

theorem first_census :
    (List.range 7).map (fun d => (codes CensusData.first d).length) = [1,59,289,296,61,2,0] ∧
    (List.range 7).all (fun d => decide (codes CensusData.first d).Nodup) = true := by
  constructor <;> decide +kernel

private theorem g2d0b0 : checkBlock CensusData.second second.pool 0 0 = true := by decide +kernel

private theorem g2depth0 : Blocks CensusData.second second.pool 0 1 :=
  (moreBlocks (noBlocks CensusData.second second.pool 0) g2d0b0)

private theorem g2d1b0 : checkBlock CensusData.second second.pool 1 0 = true := by decide +kernel

private theorem g2d1b1 : checkBlock CensusData.second second.pool 1 1 = true := by decide +kernel

private theorem g2d1b2 : checkBlock CensusData.second second.pool 1 2 = true := by decide +kernel

private theorem g2d1b3 : checkBlock CensusData.second second.pool 1 3 = true := by decide +kernel

private theorem g2d1b4 : checkBlock CensusData.second second.pool 1 4 = true := by decide +kernel

private theorem g2depth1 : Blocks CensusData.second second.pool 1 5 :=
  (moreBlocks (moreBlocks (moreBlocks (moreBlocks (moreBlocks (noBlocks CensusData.second second.pool 1) g2d1b0) g2d1b1) g2d1b2) g2d1b3) g2d1b4)

private theorem g2d2b0 : checkBlock CensusData.second second.pool 2 0 = true := by decide +kernel

private theorem g2d2b1 : checkBlock CensusData.second second.pool 2 1 = true := by decide +kernel

private theorem g2d2b2 : checkBlock CensusData.second second.pool 2 2 = true := by decide +kernel

private theorem g2d2b3 : checkBlock CensusData.second second.pool 2 3 = true := by decide +kernel

private theorem g2d2b4 : checkBlock CensusData.second second.pool 2 4 = true := by decide +kernel

private theorem g2d2b5 : checkBlock CensusData.second second.pool 2 5 = true := by decide +kernel

private theorem g2d2b6 : checkBlock CensusData.second second.pool 2 6 = true := by decide +kernel

private theorem g2d2b7 : checkBlock CensusData.second second.pool 2 7 = true := by decide +kernel

private theorem g2d2b8 : checkBlock CensusData.second second.pool 2 8 = true := by decide +kernel

private theorem g2d2b9 : checkBlock CensusData.second second.pool 2 9 = true := by decide +kernel

private theorem g2d2b10 : checkBlock CensusData.second second.pool 2 10 = true := by decide +kernel

private theorem g2d2b11 : checkBlock CensusData.second second.pool 2 11 = true := by decide +kernel

private theorem g2d2b12 : checkBlock CensusData.second second.pool 2 12 = true := by decide +kernel

private theorem g2depth2 : Blocks CensusData.second second.pool 2 13 :=
  (moreBlocks (moreBlocks (moreBlocks (moreBlocks (moreBlocks (moreBlocks (moreBlocks (moreBlocks (moreBlocks (moreBlocks (moreBlocks (moreBlocks (moreBlocks (noBlocks CensusData.second second.pool 2) g2d2b0) g2d2b1) g2d2b2) g2d2b3) g2d2b4) g2d2b5) g2d2b6) g2d2b7) g2d2b8) g2d2b9) g2d2b10) g2d2b11) g2d2b12)

private theorem g2d3b0 : checkBlock CensusData.second second.pool 3 0 = true := by decide +kernel

private theorem g2d3b1 : checkBlock CensusData.second second.pool 3 1 = true := by decide +kernel

private theorem g2d3b2 : checkBlock CensusData.second second.pool 3 2 = true := by decide +kernel

private theorem g2d3b3 : checkBlock CensusData.second second.pool 3 3 = true := by decide +kernel

private theorem g2d3b4 : checkBlock CensusData.second second.pool 3 4 = true := by decide +kernel

private theorem g2depth3 : Blocks CensusData.second second.pool 3 5 :=
  (moreBlocks (moreBlocks (moreBlocks (moreBlocks (moreBlocks (noBlocks CensusData.second second.pool 3) g2d3b0) g2d3b1) g2d3b2) g2d3b3) g2d3b4)

private theorem g2d4b0 : checkBlock CensusData.second second.pool 4 0 = true := by decide +kernel

private theorem g2depth4 : Blocks CensusData.second second.pool 4 1 :=
  (moreBlocks (noBlocks CensusData.second second.pool 4) g2d4b0)

private theorem g2depth5 : Blocks CensusData.second second.pool 5 0 :=
  (noBlocks CensusData.second second.pool 5)

private theorem g2depth6 : Blocks CensusData.second second.pool 6 0 :=
  (noBlocks CensusData.second second.pool 6)

private theorem g2valid : Valid CensusData.second second.pool := by
  intro d hd
  match d with
  | 0 => exact checkedIndex g2depth0 (by decide +kernel)
  | 1 => exact checkedIndex g2depth1 (by decide +kernel)
  | 2 => exact checkedIndex g2depth2 (by decide +kernel)
  | 3 => exact checkedIndex g2depth3 (by decide +kernel)
  | 4 => exact checkedIndex g2depth4 (by decide +kernel)
  | 5 => exact checkedIndex g2depth5 (by decide +kernel)
  | 6 => exact checkedIndex g2depth6 (by decide +kernel)
  | n+7 => omega

theorem second_subspaces (d : Nat) (hd : d < 7) (s : Code) :
    s ∈ codes CensusData.second d ↔ IsSubspaceOfDim second.pool s d :=
  exact_codes g2valid (by decide +kernel) second_coordinates.zero_allowed d hd s

theorem second_census :
    (List.range 7).map (fun d => (codes CensusData.second d).length) = [1,68,201,65,4,0,0] ∧
    (List.range 7).all (fun d => decide (codes CensusData.second d).Nodup) = true := by
  constructor <;> decide +kernel

end HomologicalSnark.BlanusaCensus
