-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.Membership
import FiveCDC.TwentyA
namespace FiveCDC.S1
open Graph Parallel
set_option maxHeartbeats 22000000
set_option maxRecDepth 12000


def basis : Basis 20 30 11 where
  free i := ⟨((0x779bd5ed56ad49 : Nat) >>> (5*i.val)) % 32 % 30, Nat.mod_lt _ (by decide)⟩
  rank i := ((0x1090000238ca60900a0000b8b1ae83e53 : Nat) >>> (5*i.val)) % 32
  pivot i := ⟨((0x193000105c5ea734090000410d06904e0 : Nat) >>> (5*i.val)) % 32 % 20, Nat.mod_lt _ (by decide)⟩
  row e := match e.val with
    | 0 => col 11 2 ^^^ col 11 7 ^^^ col 11 8 ^^^ col 11 9 ^^^ col 11 10
    | 1 => col 11 1 ^^^ col 11 2 ^^^ col 11 7 ^^^ col 11 8 ^^^ col 11 9 ^^^ col 11 10
    | 2 => col 11 0 ^^^ col 11 1 ^^^ col 11 3 ^^^ col 11 7
    | 3 => col 11 0 ^^^ col 11 1 ^^^ col 11 3 ^^^ col 11 7 ^^^ col 11 10
    | 4 => col 11 0 ^^^ col 11 1 ^^^ col 11 3
    | 5 => col 11 0 ^^^ col 11 1
    | 6 => col 11 0 ^^^ col 11 2 ^^^ col 11 3 ^^^ col 11 9
    | 7 => col 11 1 ^^^ col 11 2 ^^^ col 11 7 ^^^ col 11 9 ^^^ col 11 10
    | 8 => col 11 2 ^^^ col 11 3 ^^^ col 11 9
    | 9 => col 11 0
    | 10 => col 11 1
    | 11 => col 11 2
    | 12 => col 11 3 ^^^ col 11 9
    | 13 => col 11 3
    | 14 => col 11 4 ^^^ col 11 7
    | 15 => col 11 6 ^^^ col 11 9
    | 16 => col 11 4 ^^^ col 11 5 ^^^ col 11 6 ^^^ col 11 7 ^^^ col 11 8
    | 17 => col 11 4 ^^^ col 11 5 ^^^ col 11 6 ^^^ col 11 7
    | 18 => col 11 5 ^^^ col 11 6
    | 19 => col 11 5 ^^^ col 11 7 ^^^ col 11 8 ^^^ col 11 9
    | 20 => col 11 4 ^^^ col 11 6 ^^^ col 11 9
    | 21 => col 11 4
    | 22 => col 11 5
    | 23 => col 11 6
    | 24 => col 11 7 ^^^ col 11 8 ^^^ col 11 9 ^^^ col 11 10
    | 25 => col 11 7 ^^^ col 11 8 ^^^ col 11 9
    | 26 => col 11 7
    | 27 => col 11 8
    | 28 => col 11 9
    | _ => col 11 10
theorem exactBasis : basis.ok star := by decide +kernel
def indexPM (i : Fin 27) : Nat := ((0x1f7fef7d5f5febbd2f72e65aff5f6b1ceb7bef5deaabf3b66ec7f7bceb93fa712be56c748d9 : Nat) >>> (11*i.val)) % 2048
theorem match_test : PMTest star basis indexPM := by decide +kernel
noncomputable def matchings : Fin 27 ≃ {x // Matching star x} :=
  (pmEquiv exactBasis match_test).trans (complementMatching star)

theorem girth : Girth star 5 := by
  refine ⟨girth_lower exactBasis (by decide +kernel),edgeSet 1730,?_,by decide +kernel⟩
  have z : CycleTest star ends (edgeSet 1730) [1,7,6,9,10] := by decide +kernel
  exact inc.circuit z.1 z.2

theorem cut : Cyclic star ends 4 := by
  refine ⟨cyclic_lower inc (by decide +kernel),edgeSet 261120,?_,?_,by decide +kernel⟩
  · exact cut_witness inc _ _ 1730 [1,7,6,9,10] (by decide +kernel) (by decide +kernel)
  · exact cut_witness inc _ _ 3358720 [14,17,16,20,21] (by decide +kernel) (by decide +kernel)
theorem index_four : IndexFour star := by
  let f : E → Fin 4 := fun i => ⟨((0xfe9466408b98144 : Nat) >>> (2*i.val)) % 4 % 4, Nat.mod_lt _ (by decide)⟩
  exact ⟨four_of_table star f (by decide +kernel),no_tait exactBasis match_test⟩
theorem snark : SnarkAt star ends 4 :=
  ⟨inc,strong_of_test inc (by decide +kernel),girth,cut,by decide,index_four,
   (no_four_iff _).mpr fun h => index_four.2 (four_tait.mp h)⟩
end FiveCDC.S1

namespace FiveCDC.S2
open Graph Parallel
set_option maxHeartbeats 22000000
set_option maxRecDepth 12000


def basis : Basis 20 30 11 where
  free i := ⟨((0x779bd5ab462928 : Nat) >>> (5*i.val)) % 32 % 30, Nat.mod_lt _ (by decide)⟩
  rank i := ((0x29500001a086388a058000645ae7c253 : Nat) >>> (5*i.val)) % 32
  pivot i := ⟨((0x26c9000082e2f539a04800020868304e0 : Nat) >>> (5*i.val)) % 32 % 20, Nat.mod_lt _ (by decide)⟩
  row e := match e.val with
    | 0 => col 11 2 ^^^ col 11 7 ^^^ col 11 8 ^^^ col 11 9 ^^^ col 11 10
    | 1 => col 11 1 ^^^ col 11 2 ^^^ col 11 7 ^^^ col 11 8 ^^^ col 11 9 ^^^ col 11 10
    | 2 => col 11 0 ^^^ col 11 1 ^^^ col 11 3 ^^^ col 11 7 ^^^ col 11 10
    | 3 => col 11 0 ^^^ col 11 1 ^^^ col 11 3
    | 4 => col 11 0 ^^^ col 11 1
    | 5 => col 11 0 ^^^ col 11 2 ^^^ col 11 3 ^^^ col 11 9
    | 6 => col 11 1 ^^^ col 11 2 ^^^ col 11 7 ^^^ col 11 9 ^^^ col 11 10
    | 7 => col 11 2 ^^^ col 11 3 ^^^ col 11 9
    | 8 => col 11 0
    | 9 => col 11 1
    | 10 => col 11 2
    | 11 => col 11 3 ^^^ col 11 9
    | 12 => col 11 3
    | 13 => col 11 4 ^^^ col 11 7
    | 14 => col 11 6 ^^^ col 11 9
    | 15 => col 11 4 ^^^ col 11 5 ^^^ col 11 6 ^^^ col 11 7 ^^^ col 11 8
    | 16 => col 11 4 ^^^ col 11 5 ^^^ col 11 6 ^^^ col 11 7
    | 17 => col 11 5 ^^^ col 11 6
    | 18 => col 11 5 ^^^ col 11 7 ^^^ col 11 8 ^^^ col 11 9
    | 19 => col 11 4 ^^^ col 11 6 ^^^ col 11 9
    | 20 => col 11 4
    | 21 => col 11 5
    | 22 => col 11 6
    | 23 => col 11 7 ^^^ col 11 8 ^^^ col 11 9 ^^^ col 11 10
    | 24 => col 11 7 ^^^ col 11 8 ^^^ col 11 9
    | 25 => col 11 7 ^^^ col 11 10
    | 26 => col 11 7
    | 27 => col 11 8
    | 28 => col 11 9
    | _ => col 11 10
theorem exactBasis : basis.ok star := by decide +kernel
def indexPM (i : Fin 26) : Nat := ((0x3effd5f5fe97bf772e7dccb5feb1cfb9d6f7debabf5763fc797bcf49d73a21de3a46f8d9 : Nat) >>> (11*i.val)) % 2048
theorem match_test : PMTest star basis indexPM := by decide +kernel
noncomputable def matchings : Fin 26 ≃ {x // Matching star x} :=
  (pmEquiv exactBasis match_test).trans (complementMatching star)

theorem girth : Girth star 5 := by
  refine ⟨girth_lower exactBasis (by decide +kernel),edgeSet 316,?_,by decide +kernel⟩
  have z : CycleTest star ends (edgeSet 316) [2,5,8,4,3] := by decide +kernel
  exact inc.circuit z.1 z.2

theorem cut : Cyclic star ends 4 := by
  refine ⟨cyclic_lower inc (by decide +kernel),edgeSet 1023,?_,?_,by decide +kernel⟩
  · exact cut_witness inc _ _ 1679360 [13,16,15,19,20] (by decide +kernel) (by decide +kernel)
  · exact cut_witness inc _ _ 316 [2,5,8,4,3] (by decide +kernel) (by decide +kernel)
theorem index_four : IndexFour star := by
  let f : E → Fin 4 := fun i => ⟨((0x1fbb199039e2444 : Nat) >>> (2*i.val)) % 4 % 4, Nat.mod_lt _ (by decide)⟩
  exact ⟨four_of_table star f (by decide +kernel),no_tait exactBasis match_test⟩
theorem snark : SnarkAt star ends 4 :=
  ⟨inc,strong_of_test inc (by decide +kernel),girth,cut,by decide,index_four,
   (no_four_iff _).mpr fun h => index_four.2 (four_tait.mp h)⟩
end FiveCDC.S2
