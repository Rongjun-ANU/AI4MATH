-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.Membership
import FiveCDC.Orbit
namespace FiveCDC.J
open Graph Parallel
set_option maxHeartbeats 22000000
set_option maxRecDepth 12000
theorem inc : Inc star ends := by
  constructor
  · exact (show ∀ v i j, star v i = star v j → i = j by decide +kernel)
  · exact incidence
  · decide +kernel
  · decide +kernel

def basis : Basis 20 30 11 where
  free i := ⟨((0x779bd669373507 : Nat) >>> (5*i.val)) % 32 % 30, Nat.mod_lt _ (by decide)⟩
  rank i := ((0x110c80014c74000952d80035cf84653 : Nat) >>> (5*i.val)) % 32
  pivot i := ⟨((0x119ca00035ee600095a900014e620c41 : Nat) >>> (5*i.val)) % 32 % 20, Nat.mod_lt _ (by decide)⟩
  row e := match e.val with
    | 0 => col 11 0 ^^^ col 11 1 ^^^ col 11 2 ^^^ col 11 3 ^^^ col 11 4 ^^^ col 11 5 ^^^ col 11 6 ^^^ col 11 7
    | 1 => col 11 0 ^^^ col 11 2 ^^^ col 11 4 ^^^ col 11 6 ^^^ col 11 9 ^^^ col 11 10
    | 2 => col 11 1 ^^^ col 11 3 ^^^ col 11 5 ^^^ col 11 7 ^^^ col 11 9 ^^^ col 11 10
    | 3 => col 11 0 ^^^ col 11 1 ^^^ col 11 2 ^^^ col 11 3 ^^^ col 11 4 ^^^ col 11 5 ^^^ col 11 6 ^^^ col 11 7 ^^^ col 11 8
    | 4 => col 11 0 ^^^ col 11 2 ^^^ col 11 4 ^^^ col 11 6 ^^^ col 11 9
    | 5 => col 11 1 ^^^ col 11 3 ^^^ col 11 5 ^^^ col 11 7 ^^^ col 11 10
    | 6 => col 11 0 ^^^ col 11 1
    | 7 => col 11 0
    | 8 => col 11 1
    | 9 => col 11 2 ^^^ col 11 3 ^^^ col 11 4 ^^^ col 11 5 ^^^ col 11 6 ^^^ col 11 7 ^^^ col 11 8
    | 10 => col 11 2 ^^^ col 11 4 ^^^ col 11 6 ^^^ col 11 9
    | 11 => col 11 3 ^^^ col 11 5 ^^^ col 11 7 ^^^ col 11 10
    | 12 => col 11 2 ^^^ col 11 3
    | 13 => col 11 2
    | 14 => col 11 3
    | 15 => col 11 4 ^^^ col 11 5 ^^^ col 11 6 ^^^ col 11 7 ^^^ col 11 8
    | 16 => col 11 4 ^^^ col 11 6 ^^^ col 11 9
    | 17 => col 11 5 ^^^ col 11 7 ^^^ col 11 10
    | 18 => col 11 4 ^^^ col 11 5
    | 19 => col 11 4
    | 20 => col 11 5
    | 21 => col 11 6 ^^^ col 11 7 ^^^ col 11 8
    | 22 => col 11 6 ^^^ col 11 9
    | 23 => col 11 7 ^^^ col 11 10
    | 24 => col 11 6 ^^^ col 11 7
    | 25 => col 11 6
    | 26 => col 11 7
    | 27 => col 11 8
    | 28 => col 11 9
    | _ => col 11 10
theorem exactBasis : basis.ok star := by decide +kernel
def indexPM (i : Fin 32) : Nat := ((0xd7fadb5aeabd4f9ff3d679cb795effdfebeb7aef55e5adb5a6afd5eaaaffdfebfa7b4f5deabaf75aea9cf396 : Nat) >>> (11*i.val)) % 2048
theorem match_test : PMTest star basis indexPM := by decide +kernel
noncomputable def matchings : Fin 32 ≃ {x // Matching star x} :=
  (pmEquiv exactBasis match_test).trans (complementMatching star)

theorem girth : Girth star 5 := by
  refine ⟨girth_lower exactBasis (by decide +kernel),edgeSet 136348168,?_,by decide +kernel⟩
  have z : CycleTest star ends (edgeSet 136348168) [3,9,15,21,27] := by decide +kernel
  exact inc.circuit z.1 z.2

theorem cut : Cyclic star ends 5 := by
  refine ⟨cyclic_lower inc (by decide +kernel),edgeSet 69905,?_,?_,by decide +kernel⟩
  · exact cut_witness inc _ _ 438 [1,4,7,8,5,2] (by decide +kernel) (by decide +kernel)
  · exact cut_witness inc _ _ 136348168 [3,9,15,21,27] (by decide +kernel) (by decide +kernel)
theorem index_four : IndexFour star := by
  let f : E → Fin 4 := fun i => ⟨((0xfe46a40646a4064 : Nat) >>> (2*i.val)) % 4 % 4, Nat.mod_lt _ (by decide)⟩
  exact ⟨four_of_table star f (by decide +kernel),no_tait exactBasis match_test⟩
theorem snark : SnarkAt star ends 5 :=
  ⟨inc,strong_of_test inc (by decide +kernel),girth,cut,by decide,index_four,
   (no_four_iff _).mpr fun h => index_four.2 (four_tait.mp h)⟩
end FiveCDC.J
