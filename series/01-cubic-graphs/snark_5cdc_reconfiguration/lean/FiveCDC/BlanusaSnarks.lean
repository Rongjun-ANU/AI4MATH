-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.Membership
import FiveCDC.Blanusa
namespace FiveCDC.B1
open Graph Parallel
set_option maxHeartbeats 22000000
set_option maxRecDepth 12000


def basis : Basis 18 27 10 where
  free i := ⟨((0x359c5ab462928 : Nat) >>> (5*i.val)) % 32 % 27, Nat.mod_lt _ (by decide)⟩
  rank i := ((0x4000011c65304804800053d6c6ba11 : Nat) >>> (5*i.val)) % 32
  pivot i := ⟨((0x6000082e2f539a04800020868304e0 : Nat) >>> (5*i.val)) % 32 % 18, Nat.mod_lt _ (by decide)⟩
  row e := match e.val with
    | 0 => col 10 2 ^^^ col 10 7 ^^^ col 10 8 ^^^ col 10 9
    | 1 => col 10 1 ^^^ col 10 2 ^^^ col 10 7 ^^^ col 10 8 ^^^ col 10 9
    | 2 => col 10 0 ^^^ col 10 1 ^^^ col 10 3 ^^^ col 10 7
    | 3 => col 10 0 ^^^ col 10 1 ^^^ col 10 3
    | 4 => col 10 0 ^^^ col 10 1
    | 5 => col 10 0 ^^^ col 10 2 ^^^ col 10 3 ^^^ col 10 9
    | 6 => col 10 1 ^^^ col 10 2 ^^^ col 10 7 ^^^ col 10 9
    | 7 => col 10 2 ^^^ col 10 3 ^^^ col 10 9
    | 8 => col 10 0
    | 9 => col 10 1
    | 10 => col 10 2
    | 11 => col 10 3 ^^^ col 10 9
    | 12 => col 10 3
    | 13 => col 10 4 ^^^ col 10 7
    | 14 => col 10 6 ^^^ col 10 9
    | 15 => col 10 4 ^^^ col 10 5 ^^^ col 10 6 ^^^ col 10 7 ^^^ col 10 8
    | 16 => col 10 4 ^^^ col 10 5 ^^^ col 10 6 ^^^ col 10 7
    | 17 => col 10 5 ^^^ col 10 6
    | 18 => col 10 5 ^^^ col 10 7 ^^^ col 10 8 ^^^ col 10 9
    | 19 => col 10 4 ^^^ col 10 6 ^^^ col 10 9
    | 20 => col 10 4
    | 21 => col 10 5
    | 22 => col 10 6
    | 23 => col 10 7 ^^^ col 10 8 ^^^ col 10 9
    | 24 => col 10 7
    | 25 => col 10 8
    | _ => col 10 9
theorem exactBasis : basis.ok star := by decide +kernel
def indexPM (i : Fin 20) : Nat := ((0xf7bd2ebba2dff75cff35af6b59fe717bded57d5b3bce937cd9 : Nat) >>> (10*i.val)) % 1024
theorem match_test : PMTest star basis indexPM := by decide +kernel
noncomputable def matchings : Fin 20 ≃ {x // Matching star x} :=
  (pmEquiv exactBasis match_test).trans (complementMatching star)

theorem girth : Girth star 5 := by
  refine ⟨girth_lower exactBasis (by decide +kernel),edgeSet 316,?_,by decide +kernel⟩
  have z : CycleTest star ends (edgeSet 316) [2,5,8,4,3] := by decide +kernel
  exact inc.circuit z.1 z.2

theorem cut : Cyclic star ends 4 := by
  refine ⟨cyclic_lower inc (by decide +kernel),edgeSet 261120,?_,?_,by decide +kernel⟩
  · exact cut_witness inc _ _ 316 [2,5,8,4,3] (by decide +kernel) (by decide +kernel)
  · exact cut_witness inc _ _ 1679360 [13,16,15,19,20] (by decide +kernel) (by decide +kernel)
theorem index_four : IndexFour star := by
  let f : E → Fin 4 := fun i => ⟨((0x1eb199039e2444 : Nat) >>> (2*i.val)) % 4 % 4, Nat.mod_lt _ (by decide)⟩
  exact ⟨four_of_table star f (by decide +kernel),no_tait exactBasis match_test⟩
theorem snark : SnarkAt star ends 4 :=
  ⟨inc,strong_of_test inc (by decide +kernel),girth,cut,by decide,index_four,
   (no_four_iff _).mpr fun h => index_four.2 (four_tait.mp h)⟩
end FiveCDC.B1

namespace FiveCDC.B2
open Graph Parallel
set_option maxHeartbeats 22000000
set_option maxRecDepth 12000


def basis : Basis 18 27 10 where
  free i := ⟨((0x359c5ab462d49 : Nat) >>> (5*i.val)) % 32 % 27, Nat.mod_lt _ (by decide)⟩
  rank i := ((0x4000011c65304800000a4adec6ba11 : Nat) >>> (5*i.val)) % 32
  pivot i := ⟨((0x6000082e2f539a00000322448304e0 : Nat) >>> (5*i.val)) % 32 % 18, Nat.mod_lt _ (by decide)⟩
  row e := match e.val with
    | 0 => col 10 1 ^^^ col 10 7 ^^^ col 10 8 ^^^ col 10 9
    | 1 => col 10 0 ^^^ col 10 1 ^^^ col 10 7 ^^^ col 10 8 ^^^ col 10 9
    | 2 => col 10 0 ^^^ col 10 1 ^^^ col 10 2 ^^^ col 10 3 ^^^ col 10 7 ^^^ col 10 9
    | 3 => col 10 0 ^^^ col 10 1 ^^^ col 10 2 ^^^ col 10 3 ^^^ col 10 9
    | 4 => col 10 0 ^^^ col 10 1 ^^^ col 10 2 ^^^ col 10 9
    | 5 => col 10 0 ^^^ col 10 1 ^^^ col 10 2 ^^^ col 10 3 ^^^ col 10 7 ^^^ col 10 8 ^^^ col 10 9
    | 6 => col 10 2 ^^^ col 10 3
    | 7 => col 10 1 ^^^ col 10 2
    | 8 => col 10 1 ^^^ col 10 2 ^^^ col 10 9
    | 9 => col 10 0
    | 10 => col 10 1
    | 11 => col 10 2
    | 12 => col 10 3
    | 13 => col 10 4 ^^^ col 10 7
    | 14 => col 10 6 ^^^ col 10 9
    | 15 => col 10 4 ^^^ col 10 5 ^^^ col 10 6 ^^^ col 10 7 ^^^ col 10 8
    | 16 => col 10 4 ^^^ col 10 5 ^^^ col 10 6 ^^^ col 10 7
    | 17 => col 10 5 ^^^ col 10 6
    | 18 => col 10 5 ^^^ col 10 7 ^^^ col 10 8 ^^^ col 10 9
    | 19 => col 10 4 ^^^ col 10 6 ^^^ col 10 9
    | 20 => col 10 4
    | 21 => col 10 5
    | 22 => col 10 6
    | 23 => col 10 7 ^^^ col 10 8 ^^^ col 10 9
    | 24 => col 10 7
    | 25 => col 10 8
    | _ => col 10 9
theorem exactBasis : basis.ok star := by decide +kernel
def indexPM (i : Fin 19) : Nat := ((0x3dff6fd5ebfabe9776cdabeaee7f9d5eb7a95b550ec3707b : Nat) >>> (10*i.val)) % 1024
theorem match_test : PMTest star basis indexPM := by decide +kernel
noncomputable def matchings : Fin 19 ≃ {x // Matching star x} :=
  (pmEquiv exactBasis match_test).trans (complementMatching star)

theorem girth : Girth star 5 := by
  refine ⟨girth_lower exactBasis (by decide +kernel),edgeSet 1921,?_,by decide +kernel⟩
  have z : CycleTest star ends (edgeSet 1921) [0,9,8,7,10] := by decide +kernel
  exact inc.circuit z.1 z.2

theorem cut : Cyclic star ends 4 := by
  refine ⟨cyclic_lower inc (by decide +kernel),edgeSet 1017,?_,?_,by decide +kernel⟩
  · exact cut_witness inc _ _ 1679360 [13,16,15,19,20] (by decide +kernel) (by decide +kernel)
  · exact cut_witness inc _ _ 1921 [0,9,8,7,10] (by decide +kernel) (by decide +kernel)
theorem index_four : IndexFour star := by
  let f : E → Fin 4 := fun i => ⟨((0x2e919903990844 : Nat) >>> (2*i.val)) % 4 % 4, Nat.mod_lt _ (by decide)⟩
  exact ⟨four_of_table star f (by decide +kernel),no_tait exactBasis match_test⟩
theorem snark : SnarkAt star ends 4 :=
  ⟨inc,strong_of_test inc (by decide +kernel),girth,cut,by decide,index_four,
   (no_four_iff _).mpr fun h => index_four.2 (four_tait.mp h)⟩
end FiveCDC.B2
