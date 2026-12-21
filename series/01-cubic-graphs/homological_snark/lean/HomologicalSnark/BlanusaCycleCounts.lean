import HomologicalSnark.BlanusaCoordinates
import HomologicalSnark.LowRank
import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Finite

/-! Cardinalities of the full cycle spaces used for the singular comparison.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark
open Presentation BinarySubspaces BlanusaCensus

private theorem card_le_enumeration (G : Presentation m) (cover : support G.stars = BitVec.allOnes m) :
    Nat.card G.Cycle ≤ (enumerateCycles G.stars).length := by
  classical
  let xs := enumerateCycles G.stars
  let f (x : G.Cycle) : ↥xs.toFinset :=
    ⟨x.val,List.mem_toFinset.mpr (cycle_mem_enumeration cover x.property)⟩
  have h := Nat.card_le_card_of_injective f
    (fun _ _ eq => Subtype.ext (congrArg (fun t : ↥xs.toFinset => t.val) eq))
  rw [Nat.card_eq_fintype_card (α := ↥xs.toFinset),Fintype.card_coe] at h
  exact h.trans xs.toFinset_card_le

/-- A cycle outside the factor span and its translates give a second copy of all 512 vectors. -/
private theorem card_ge_two_cosets {G : Presentation 27} {c : Chart} (hc : Coordinates c G)
    (z : BitVec 27) (hz : G.IsCycle z) (out : ((vectors 9).all fun v => c.embed v != z) = true) :
    1024 ≤ Nat.card G.Cycle := by
  have cycles {x} (sp : FactorSpan G x) : G.IsCycle x := by
    induction sp with
    | zero => exact G.zero_isCycle
    | factor h => exact h.isCycle
    | add _ _ a b => exact xor_isCycle a b
  let vec (u : V) : G.Cycle := ⟨c.embed u,cycles ((hc.span_eq _).mpr ⟨u,rfl⟩)⟩
  let f (p : Bool × V) := if p.1 then cycleSum ⟨z,hz⟩ (vec p.2) else vec p.2
  have disj (u v : V) (h : c.embed u = z ^^^ c.embed v) : False := by
    apply (bne_iff_ne.mp (List.all_eq_true.mp out (u ^^^ v) (mem_vectors _)))
    rw [hc.additive,h,BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero]
  have inj : Function.Injective f := by
    rintro ⟨b,u⟩ ⟨d,v⟩ h
    have eq := congrArg Subtype.val h
    cases b <;> cases d <;> simp only [f,vec,cycleSum,Bool.false_eq_true,ite_false,ite_true] at eq
    · exact Prod.ext rfl (hc.injective eq)
    · exact (disj u v eq).elim
    · exact (disj v u eq.symm).elim
    · exact Prod.ext rfl (hc.injective ((BitVec.xor_right_inj z).mp eq))
  let _ : Finite G.Cycle := Finite.of_injective (fun x : G.Cycle => x.val.toFin)
    (fun _ _ h => Subtype.ext (BitVec.eq_of_toNat_eq (congrArg Fin.val h)))
  let coordinates : BitVec 9 ≃ Fin (2^9) :=
    ⟨BitVec.toFin,BitVec.ofFin,BitVec.ofFin_toFin,BitVec.toFin_ofFin⟩
  have lower := Nat.card_le_card_of_injective f inj
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α := Bool),
    Nat.card_congr coordinates,
    Nat.card_fin] at lower
  exact lower

set_option maxRecDepth 64000
set_option maxHeartbeats 16000000

theorem blanusaOne_cycle_card : Nat.card blanusaOne.Cycle = 1024 := by
  have length : (enumerateCycles blanusaOne.stars).length = 1024 := by decide +kernel
  exact Nat.le_antisymm ((card_le_enumeration _ certificateOne_valid.1).trans_eq length)
    (card_ge_two_cosets first_coordinates 0x98c (by decide) (by decide +kernel))

theorem blanusaTwo_cycle_card : Nat.card blanusaTwo.Cycle = 1024 := by
  have length : (enumerateCycles blanusaTwo.stars).length = 1024 := by decide +kernel
  exact Nat.le_antisymm ((card_le_enumeration _ certificateTwo_valid.1).trans_eq length)
    (card_ge_two_cosets second_coordinates 0xf8 (by decide) (by decide +kernel))

end HomologicalSnark
