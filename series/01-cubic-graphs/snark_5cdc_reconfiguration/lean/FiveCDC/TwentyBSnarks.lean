-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.Membership
import FiveCDC.TwentyB
namespace FiveCDC.S3
open Graph Parallel
set_option maxHeartbeats 22000000
set_option maxRecDepth 12000


def basis : Basis 20 30 11 where
  free i := ⟨((0x779bd5ed56b16a : Nat) >>> (5*i.val)) % 32 % 30, Nat.mod_lt _ (by decide)⟩
  rank i := ((0x1090000238ca6090000016a645ae83e53 : Nat) >>> (5*i.val)) % 32
  pivot i := ⟨((0x193000105c5ea734000006448906904e0 : Nat) >>> (5*i.val)) % 32 % 20, Nat.mod_lt _ (by decide)⟩
  row e := match e.val with
    | 0 => col 11 1 ^^^ col 11 7 ^^^ col 11 8 ^^^ col 11 9 ^^^ col 11 10
    | 1 => col 11 0 ^^^ col 11 1 ^^^ col 11 7 ^^^ col 11 8 ^^^ col 11 9 ^^^ col 11 10
    | 2 => col 11 0 ^^^ col 11 1 ^^^ col 11 2 ^^^ col 11 3 ^^^ col 11 7 ^^^ col 11 9
    | 3 => col 11 0 ^^^ col 11 1 ^^^ col 11 2 ^^^ col 11 3 ^^^ col 11 7 ^^^ col 11 9 ^^^ col 11 10
    | 4 => col 11 0 ^^^ col 11 1 ^^^ col 11 2 ^^^ col 11 3 ^^^ col 11 9
    | 5 => col 11 0 ^^^ col 11 1 ^^^ col 11 2 ^^^ col 11 9
    | 6 => col 11 0 ^^^ col 11 1 ^^^ col 11 2 ^^^ col 11 3 ^^^ col 11 7 ^^^ col 11 8 ^^^ col 11 9 ^^^ col 11 10
    | 7 => col 11 2 ^^^ col 11 3
    | 8 => col 11 1 ^^^ col 11 2
    | 9 => col 11 1 ^^^ col 11 2 ^^^ col 11 9
    | 10 => col 11 0
    | 11 => col 11 1
    | 12 => col 11 2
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
def indexPM (i : Fin 26) : Nat := ((0x3ef7dbfadebbd5fa6effdd79ff35d7fad6f65ebbc956e75cdb7b6ead3fa752b6550760dc : Nat) >>> (11*i.val)) % 2048
theorem match_test : PMTest star basis indexPM := by decide +kernel
noncomputable def matchings : Fin 26 ≃ {x // Matching star x} :=
  (pmEquiv exactBasis match_test).trans (complementMatching star)

theorem girth : Girth star 5 := by
  refine ⟨girth_lower exactBasis (by decide +kernel),edgeSet 3841,?_,by decide +kernel⟩
  have z : CycleTest star ends (edgeSet 3841) [0,10,9,8,11] := by decide +kernel
  exact inc.circuit z.1 z.2

theorem cut : Cyclic star ends 4 := by
  refine ⟨cyclic_lower inc (by decide +kernel),edgeSet 1017,?_,?_,by decide +kernel⟩
  · exact cut_witness inc _ _ 3358720 [14,17,16,20,21] (by decide +kernel) (by decide +kernel)
  · exact cut_witness inc _ _ 3841 [0,10,9,8,11] (by decide +kernel) (by decide +kernel)
theorem index_four : IndexFour star := by
  let f : E → Fin 4 := fun i => ⟨((0xea946640da48144 : Nat) >>> (2*i.val)) % 4 % 4, Nat.mod_lt _ (by decide)⟩
  exact ⟨four_of_table star f (by decide +kernel),no_tait exactBasis match_test⟩
theorem snark : SnarkAt star ends 4 :=
  ⟨inc,strong_of_test inc (by decide +kernel),girth,cut,by decide,index_four,
   (no_four_iff _).mpr fun h => index_four.2 (four_tait.mp h)⟩
end FiveCDC.S3

namespace FiveCDC.S4
open Graph Parallel
set_option maxHeartbeats 22000000
set_option maxRecDepth 12000


def basis : Basis 20 30 11 where
  free i := ⟨((0x779bd5ed56b16a : Nat) >>> (5*i.val)) % 32 % 30, Nat.mod_lt _ (by decide)⟩
  rank i := ((0x2900003410c7114000016a641ae7c653 : Nat) >>> (5*i.val)) % 32
  pivot i := ⟨((0x26c000105c5ea73400000644890609ca0 : Nat) >>> (5*i.val)) % 32 % 20, Nat.mod_lt _ (by decide)⟩
  row e := match e.val with
    | 0 => col 11 1 ^^^ col 11 7 ^^^ col 11 8 ^^^ col 11 9
    | 1 => col 11 1 ^^^ col 11 7 ^^^ col 11 8 ^^^ col 11 9 ^^^ col 11 10
    | 2 => col 11 0 ^^^ col 11 1 ^^^ col 11 7 ^^^ col 11 8 ^^^ col 11 9 ^^^ col 11 10
    | 3 => col 11 0 ^^^ col 11 1 ^^^ col 11 2 ^^^ col 11 3 ^^^ col 11 7 ^^^ col 11 9 ^^^ col 11 10
    | 4 => col 11 0 ^^^ col 11 1 ^^^ col 11 2 ^^^ col 11 3 ^^^ col 11 9
    | 5 => col 11 0 ^^^ col 11 1 ^^^ col 11 2 ^^^ col 11 9
    | 6 => col 11 0 ^^^ col 11 1 ^^^ col 11 2 ^^^ col 11 3 ^^^ col 11 7 ^^^ col 11 8 ^^^ col 11 9 ^^^ col 11 10
    | 7 => col 11 2 ^^^ col 11 3
    | 8 => col 11 1 ^^^ col 11 2
    | 9 => col 11 1 ^^^ col 11 2 ^^^ col 11 9
    | 10 => col 11 0
    | 11 => col 11 1
    | 12 => col 11 2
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
    | 24 => col 11 7 ^^^ col 11 8 ^^^ col 11 9
    | 25 => col 11 7 ^^^ col 11 10
    | 26 => col 11 7
    | 27 => col 11 8
    | 28 => col 11 9
    | _ => col 11 10
theorem exactBasis : basis.ok star := by decide +kernel
def indexPM (i : Fin 28) : Nat := ((0xfadf57d37a5effdef9ff3bd7f9fb3ee7bbd7576add5a9db3ae6ecdb7aae955f2bb3d67a8760dc : Nat) >>> (11*i.val)) % 2048
theorem match_test : PMTest star basis indexPM := by decide +kernel
noncomputable def matchings : Fin 28 ≃ {x // Matching star x} :=
  (pmEquiv exactBasis match_test).trans (complementMatching star)

theorem girth : Girth star 5 := by
  refine ⟨girth_lower exactBasis (by decide +kernel),edgeSet 8408,?_,by decide +kernel⟩
  have z : CycleTest star ends (edgeSet 8408) [3,6,7,13,4] := by decide +kernel
  exact inc.circuit z.1 z.2

theorem cut : Cyclic star ends 4 := by
  refine ⟨cyclic_lower inc (by decide +kernel),edgeSet 261120,?_,?_,by decide +kernel⟩
  · exact cut_witness inc _ _ 8408 [3,6,7,13,4] (by decide +kernel) (by decide +kernel)
  · exact cut_witness inc _ _ 3358720 [14,17,16,20,21] (by decide +kernel) (by decide +kernel)
theorem index_four : IndexFour star := by
  let f : E → Fin 4 := fun i => ⟨((0xe9b4e640da49104 : Nat) >>> (2*i.val)) % 4 % 4, Nat.mod_lt _ (by decide)⟩
  exact ⟨four_of_table star f (by decide +kernel),no_tait exactBasis match_test⟩
theorem snark : SnarkAt star ends 4 :=
  ⟨inc,strong_of_test inc (by decide +kernel),girth,cut,by decide,index_four,
   (no_four_iff _).mpr fun h => index_four.2 (four_tait.mp h)⟩
end FiveCDC.S4

namespace FiveCDC.S5
open Graph Parallel
set_option maxHeartbeats 22000000
set_option maxRecDepth 12000


def basis : Basis 20 30 11 where
  free i := ⟨((0x779bd5ed56b16a : Nat) >>> (5*i.val)) % 32 % 30, Nat.mod_lt _ (by decide)⟩
  rank i := ((0x1090000238ca6090000016a645ae7c253 : Nat) >>> (5*i.val)) % 32
  pivot i := ⟨((0x193000105c5ea734000006448906904e0 : Nat) >>> (5*i.val)) % 32 % 20, Nat.mod_lt _ (by decide)⟩
  row e := match e.val with
    | 0 => col 11 1 ^^^ col 11 7 ^^^ col 11 8 ^^^ col 11 9 ^^^ col 11 10
    | 1 => col 11 0 ^^^ col 11 1 ^^^ col 11 7 ^^^ col 11 8 ^^^ col 11 9 ^^^ col 11 10
    | 2 => col 11 0 ^^^ col 11 1 ^^^ col 11 2 ^^^ col 11 3 ^^^ col 11 7 ^^^ col 11 9 ^^^ col 11 10
    | 3 => col 11 0 ^^^ col 11 1 ^^^ col 11 2 ^^^ col 11 3 ^^^ col 11 9 ^^^ col 11 10
    | 4 => col 11 0 ^^^ col 11 1 ^^^ col 11 2 ^^^ col 11 3 ^^^ col 11 9
    | 5 => col 11 0 ^^^ col 11 1 ^^^ col 11 2 ^^^ col 11 9
    | 6 => col 11 0 ^^^ col 11 1 ^^^ col 11 2 ^^^ col 11 3 ^^^ col 11 7 ^^^ col 11 8 ^^^ col 11 9 ^^^ col 11 10
    | 7 => col 11 2 ^^^ col 11 3
    | 8 => col 11 1 ^^^ col 11 2
    | 9 => col 11 1 ^^^ col 11 2 ^^^ col 11 9
    | 10 => col 11 0
    | 11 => col 11 1
    | 12 => col 11 2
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
def indexPM (i : Fin 27) : Nat := ((0x1f7bedfd6f5deafd377be77aff5ae7ecf77b2f5de4ab53ae6dc7c7bef55d7ba54fe9d4ad954 : Nat) >>> (11*i.val)) % 2048
theorem match_test : PMTest star basis indexPM := by decide +kernel
noncomputable def matchings : Fin 27 ≃ {x // Matching star x} :=
  (pmEquiv exactBasis match_test).trans (complementMatching star)

theorem girth : Girth star 5 := by
  refine ⟨girth_lower exactBasis (by decide +kernel),edgeSet 3841,?_,by decide +kernel⟩
  have z : CycleTest star ends (edgeSet 3841) [0,10,9,8,11] := by decide +kernel
  exact inc.circuit z.1 z.2

theorem cut : Cyclic star ends 4 := by
  refine ⟨cyclic_lower inc (by decide +kernel),edgeSet 1017,?_,?_,by decide +kernel⟩
  · exact cut_witness inc _ _ 3358720 [14,17,16,20,21] (by decide +kernel) (by decide +kernel)
  · exact cut_witness inc _ _ 3841 [0,10,9,8,11] (by decide +kernel) (by decide +kernel)
theorem index_four : IndexFour star := by
  let f : E → Fin 4 := fun i => ⟨((0xfe276640e782444 : Nat) >>> (2*i.val)) % 4 % 4, Nat.mod_lt _ (by decide)⟩
  exact ⟨four_of_table star f (by decide +kernel),no_tait exactBasis match_test⟩
theorem snark : SnarkAt star ends 4 :=
  ⟨inc,strong_of_test inc (by decide +kernel),girth,cut,by decide,index_four,
   (no_four_iff _).mpr fun h => index_four.2 (four_tait.mp h)⟩
end FiveCDC.S5
