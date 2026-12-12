import HomologicalSnark.SingularCycles
import HomologicalSnark.SevenFaces
import Mathlib.Algebra.BigOperators.Fin

/-! The seven-cycle packing obstruction with an abstract incidence bound.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open CategoryTheory
noncomputable section
namespace HomologicalSnark.Singular
open Presentation SevenFaces

private theorem weight_sum (x : Mask) :
    weight x = ∑ e : Fin 27, if x.getLsbD e.val then 1 else (0:ℕ) := by
  rw [Fin.sum_univ_def]
  have h (f : Fin 27 → Bool) (l : List (Fin 27)) : (l.filter f).length =
      (l.map fun e => if f e then 1 else (0:ℕ)).sum := by
    induction l with
    | nil => simp
    | cons i l ih => cases he : f i <;> simp [he,ih,Nat.add_comm]
  exact h (fun e => x.getLsbD e.val) _

theorem forbidden_null {X : TopCat.{0}} {G : Presentation m} {J : Incidence G}
    (P : Drawing J X) (x : G.Cycle) (zero : factorClass P x = 0) (bad : G.Forbidden x.val) :
    ∃ a b c : G.Cycle, G.Factor a.val ∧ G.Factor b.val ∧ G.Factor c.val ∧
      factorClass P a + factorClass P b = factorClass P c := by
  obtain ⟨a,b,c,ha,hb,hc,eq⟩ := bad
  let A : G.Cycle := ⟨a,ha.isCycle⟩
  let B : G.Cycle := ⟨b,hb.isCycle⟩
  let C : G.Cycle := ⟨c,hc.isCycle⟩
  refine ⟨A,B,C,ha,hb,hc,?_⟩
  have q : cycleSum (cycleSum A B) C = x := Subtype.ext eq
  have h := zero
  rw [← q,factorClass_add,factorClass_add] at h
  exact add_right_cancel (h.trans (add_self_mod_two (factorClass P C)).symm)

theorem seven_null_cycles {X : TopCat.{0}} {J : Incidence blanusaOne}
    (P : Drawing J X) (z : Fin 7 → blanusaOne.Cycle)
    (injective : Function.Injective z) (nz : ∀ i, (z i).val ≠ 0)
    (null : ∀ i, factorClass P (z i) = 0)
    (bound : ∀ e : Fin 27, (Finset.univ.filter fun i => (z i).val.getLsbD e.val = true).card ≤ 2) :
    ∃ a b c : blanusaOne.Cycle, blanusaOne.Factor a.val ∧ blanusaOne.Factor b.val ∧
      blanusaOne.Factor c.val ∧ factorClass P a + factorClass P b = factorClass P c := by
  let v (i : Fin 7) := (z i).val
  let xs := (List.finRange 7).map v
  have nd : xs.Nodup := List.pairwise_map.mpr ((List.nodup_finRange 7).imp
    fun ne eq => ne (injective (Subtype.ext eq)))
  have data (x) (hx : x ∈ xs) : blanusaOne.IsCycle x ∧ x ≠ 0 := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact ⟨(z i).property,nz i⟩
  have budget : (xs.map weight).sum ≤ 54 := by
    simp only [xs,List.map_map,Function.comp_def,weight_sum]
    rw [← Fin.sum_univ_def,Finset.sum_comm]
    have cap (e : Fin 27) : (∑ i, if (v i).getLsbD e.val then 1 else (0:ℕ)) ≤ 2 := by
      simpa only [Finset.sum_boole,Nat.cast_id] using
        (show (Finset.univ.filter fun i => (v i).getLsbD e.val = true).card ≤ 2 from bound e)
    exact (Finset.sum_le_sum (fun i _ => cap i)).trans (by simp)
  have sides (a) (ha : a ∈ xs) (b) (hb : b ∈ xs) (c) (hc : c ∈ xs)
      (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : a &&& b &&& c = 0 := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hc
    have ij : i ≠ j := fun h => ab (congrArg v h)
    have ik : i ≠ k := fun h => ac (congrArg v h)
    have jk : j ≠ k := fun h => bc (congrArg v h)
    apply BitVec.eq_of_getLsbD_eq
    intro e he
    simp only [BitVec.getLsbD_and,show (0 : Mask).getLsbD e = false by simp]
    by_contra no
    have hits : (v i).getLsbD e = true ∧ (v j).getLsbD e = true ∧ (v k).getLsbD e = true := by
      simpa [and_assoc] using Bool.eq_true_of_not_eq_false no
    have sub : ({i,j,k} : Finset (Fin 7)) ⊆ (Finset.univ.filter fun t => (v t).getLsbD e = true) := by
      intro t ht
      simp only [Finset.mem_insert,Finset.mem_singleton] at ht
      rcases ht with rfl|rfl|rfl <;> simp [hits]
    have card := (Finset.card_le_card sub).trans (bound ⟨e,he⟩)
    simp [ij,ik,jk] at card
  rcases first_seven_faces xs (by simp [xs]) nd data budget sides with ⟨a,ha,bad⟩|⟨a,ha,b,hb,_,bad⟩
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    exact forbidden_null P _ (null i) bad
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
    exact forbidden_null P (cycleSum (z i) (z j)) (by rw [factorClass_add,null,null,add_zero]) bad

end HomologicalSnark.Singular
end
