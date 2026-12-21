import SnarkRank.GoldGeometry
import SnarkRank.GoldUpper
import SnarkRank.RingCubic
import SnarkRank.Images
import SnarkRank.RingTwo
import HomologicalSnark.FlowerRank
/-! Ancillary numerical statements and consequences in Sections 4--6.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. December 13, 2026. -/
namespace Gold
set_option maxHeartbeats 3000000

theorem injection (large : 3 ≤ k) (odd : k%2 = 1) {f : List Nat → BitVec r}
    (lin : (graph k).Linear f) (ok : (graph k).Free f) (a b : BitVec k)
    (eq : f (six a) = f (six b)) : a = b := by
  apply BitVec.xor_eq_zero_iff.mp
  apply Classical.byContradiction
  intro ne
  apply ((graph k).kernel_criterion (regular k) lin).mp ok _ (saturation large odd _ ne)
  rw [six_add,show plus (six a) (six b) = (graph k).plus (six a) (six b) from rfl,
    lin _ _ (six_cycles _) (six_cycles _),eq,BitVec.xor_self]
  rfl

theorem evenConvention (p : GoldGeom.Seam) (x : GoldGeom.Cell) :
    GoldGeom.evenBlock p x = true ↔ even p.val x.val := by
  have par (s i t j u k : Nat) :
      (GoldGeom.bit s i + GoldGeom.bit t j + GoldGeom.bit u k)%2 = 0 ↔
        bit s i ^^^ bit t j ^^^ bit u k = 0 := by
    have bd (x y) : bit x y = 0 ∨ bit x y = 1 := by simp [bit]; omega
    change (bit s i + bit t j + bit u k)%2 = 0 ↔ _
    rcases bd s i with a|a <;> rcases bd t j with b|b <;> rcases bd u k with c|c <;>
      rw [a,b,c] <;> decide
  simp only [GoldGeom.evenBlock,decide_eq_true_eq,even,par,p.isLt,x.isLt,true_and]

def sixWeight (a : BitVec k) :=
  ((six a).map fun x => GoldGeom.weight ⟨x%4096,by omega⟩).sum

theorem six_even (a : BitVec k) :
    sixWeight a = 6 * ((letters a).filter id).length ∧ sixWeight a % 2 = 0 := by
  suffices h : sixWeight a = 6 * ((letters a).filter id).length from ⟨h,by omega⟩
  unfold sixWeight six
  induction letters a with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    cases b
    · simp only [List.filter_cons,id,ite_false,Bool.false_eq_true]
      change 0 + _ = _
      omega
    · simp only [List.filter_cons,id,ite_true,List.length_cons]
      change 6 + _ = _
      omega

theorem slope (large : 3 ≤ k) (odd : k%2 = 1) :
    ∃ r, (graph k).HasRank r ∧ 8*k ≤ 8*r ∧ 2*r ≤ 8*k := by
  obtain ⟨r,hr,lo,hi⟩ := growth large odd
  exact ⟨r,hr,by omega,by omega⟩

theorem divergence (N : Nat) : ∃ k r, 5 ≤ k ∧ k%2 = 1 ∧ (graph k).HasRank r ∧ N < r := by
  obtain ⟨r,hr,lo,_⟩ := growth (k:=2*N+5) (by omega) (by omega)
  exact ⟨_,r,by omega,by omega,hr,by omega⟩
end Gold

namespace SnarkRank
open HomologicalSnark.Presentation
namespace Ring

theorem twoCheck : Census.factorsOK twoCopies ∧ Census.simpleGirth twoCopies 5 ∧
    (enumerateFactors twoCopies.stars).length = 192 ∧
    ((enumerateFactors twoCopies.stars).map
      (fun x => Bl.phi1 (Bl.restrictTo (slot (0 : Fin 2)) x))).eraseDups.length = 9 := by
  exact ⟨factorsOKTwo, by decide +kernel, numberTwo, imagesTwo⟩
end Ring

namespace Bl
def liftCounts :=
  let xs := [(1,(HomologicalSnark.Presentation.enumerateFactors Census.B12.stars).length),
    (2,(enumerateFactors Census.B13.stars).length),
    (3,(enumerateFactors Census.B14.stars).length),
    (4,(enumerateFactors Census.B15.stars).length),
    (1,(enumerateFactors Census.B22.stars).length),
    (2,(enumerateFactors Census.B23.stars).length),
    (3,(enumerateFactors Census.B24.stars).length),
    (4,(enumerateFactors Census.B25.stars).length)]
  ((xs.map Prod.fst).sum,(xs.map fun p => p.1*p.2).sum)

theorem numberOfLifts : liftCounts = (20,5952) := by
  unfold liftCounts
  rw [Census.enumB12,Census.enumB13,Census.enumB14,Census.enumB15,
    Census.enumB22,Census.enumB23,Census.enumB24,Census.enumB25]
  decide +kernel
end Bl

theorem flowerDivergence (N : Nat) : ∃ k, 5 ≤ k ∧ k%2 = 1 ∧
    HomologicalSnark.FlowerCells.HasRank k (2*k) ∧ N < 2*k :=
  ⟨2*N+5,by omega,by omega,
    HomologicalSnark.FlowerCells.flower_rank _ (by omega) (by omega),by omega⟩
end SnarkRank
