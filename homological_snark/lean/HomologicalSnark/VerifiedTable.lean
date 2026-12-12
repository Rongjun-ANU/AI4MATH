import HomologicalSnark.RotationMasks

/-! Kernel checks for the genus rows of Theorem 5.1(c). Each proposition
counts 131072 assignments. Splitting the counts bounds the memory used
by a single kernel reduction.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.RotationMasks
open TruthMasks

set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 64000

private theorem leftAll1 : population (supported left BlanusaCensus.first 0x98c 1) = 0 :=
  by decide +kernel

private theorem leftGood1 : population (successful left BlanusaCensus.first 0x98c 1) = 0 :=
  by decide +kernel

private theorem leftAll2 : population (supported left BlanusaCensus.first 0x98c 2) = 432 :=
  by decide +kernel

private theorem leftGood2 : population (successful left BlanusaCensus.first 0x98c 2) = 0 :=
  by decide +kernel

private theorem leftAll3 : population (supported left BlanusaCensus.first 0x98c 3) = 17296 :=
  by decide +kernel

private theorem leftGood3 : population (successful left BlanusaCensus.first 0x98c 3) = 24 :=
  by decide +kernel

private theorem leftAll4 : population (supported left BlanusaCensus.first 0x98c 4) = 85696 :=
  by decide +kernel

private theorem leftGood4 : population (successful left BlanusaCensus.first 0x98c 4) = 9872 :=
  by decide +kernel

private theorem leftAll5 : population (supported left BlanusaCensus.first 0x98c 5) = 27648 :=
  by decide +kernel

private theorem leftGood5 : population (successful left BlanusaCensus.first 0x98c 5) = 27648 :=
  by decide +kernel

theorem left_table : table left BlanusaCensus.first 0x98c =
    [(0,0),(432,0),(17296,24),(85696,9872),(27648,27648)] := by
  simp only [table,List.map_cons,List.map_nil,
    leftAll1,leftGood1,leftAll2,leftGood2,leftAll3,leftGood3,leftAll4,leftGood4,leftAll5,leftGood5]

theorem left_minimum : successful left BlanusaCensus.first 0x98c 3 = orbitMask := by
  decide +kernel

private theorem rightAll1 : population (supported right BlanusaCensus.second 0xf8 1) = 4 :=
  by decide +kernel

private theorem rightGood1 : population (successful right BlanusaCensus.second 0xf8 1) = 0 :=
  by decide +kernel

private theorem rightAll2 : population (supported right BlanusaCensus.second 0xf8 2) = 588 :=
  by decide +kernel

private theorem rightGood2 : population (successful right BlanusaCensus.second 0xf8 2) = 0 :=
  by decide +kernel

private theorem rightAll3 : population (supported right BlanusaCensus.second 0xf8 3) = 18608 :=
  by decide +kernel

private theorem rightGood3 : population (successful right BlanusaCensus.second 0xf8 3) = 0 :=
  by decide +kernel

private theorem rightAll4 : population (supported right BlanusaCensus.second 0xf8 4) = 85760 :=
  by decide +kernel

private theorem rightGood4 : population (successful right BlanusaCensus.second 0xf8 4) = 11506 :=
  by decide +kernel

private theorem rightAll5 : population (supported right BlanusaCensus.second 0xf8 5) = 26112 :=
  by decide +kernel

private theorem rightGood5 : population (successful right BlanusaCensus.second 0xf8 5) = 26112 :=
  by decide +kernel

theorem right_table : table right BlanusaCensus.second 0xf8 =
    [(4,0),(588,0),(18608,0),(85760,11506),(26112,26112)] := by
  simp only [table,List.map_cons,List.map_nil,
    rightAll1,rightGood1,rightAll2,rightGood2,rightAll3,rightGood3,rightAll4,rightGood4,rightAll5,rightGood5]

theorem left_sphere : population (supported left BlanusaCensus.first 0x98c 0) = 0 := by
  decide +kernel

theorem right_sphere : population (supported right BlanusaCensus.second 0xf8 0) = 0 := by
  decide +kernel

end HomologicalSnark.RotationMasks
