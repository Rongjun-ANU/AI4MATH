import HomologicalSnark.PairingRadical
import HomologicalSnark.BlanusaCycleCounts
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin

/-! The second Blanusa graph and the mod-two intersection pairing.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.AlternatingPairs
open BinarySubspaces BlanusaCensus Presentation

theorem card_bits (n : Nat) : Nat.card (BitVec n) = 2^n := by
  let e : BitVec n ≃ Fin (2^n) := ⟨BitVec.toFin,BitVec.ofFin,fun _ => rfl,fun _ => rfl⟩
  rw [Nat.card_congr e,Nat.card_fin]

theorem edge_up (v : V) : edge (up v) = second.embed v := by
  unfold edge up
  rw [BitVec.setWidth_setWidth_of_le _ (by decide)]
  have z : v.getLsbD 9 = false := BitVec.getLsbD_of_ge v _ le_rfl
  simp [BitVec.getLsbD_setWidth,z]

theorem edge_add (a b : W) : edge (a ^^^ b) = edge a ^^^ edge b := by
  simp only [edge,BitVec.setWidth_xor,second_coordinates.additive,BitVec.getLsbD_xor]
  have swap (x y z t : X) : (x ^^^ y) ^^^ (z ^^^ t) = (x ^^^ z) ^^^ (y ^^^ t) := by
    rw [BitVec.xor_assoc,← BitVec.xor_assoc y,BitVec.xor_comm y z,
      BitVec.xor_assoc,BitVec.xor_assoc]
  rw [swap _ (if a.getLsbD 9 then 0xf8 else 0)]
  cases a.getLsbD 9 <;> cases b.getLsbD 9 <;> simp

theorem edge_cycle (a : W) : blanusaTwo.IsCycle (edge a) := by
  have cy {x} (h : FactorSpan blanusaTwo x) : blanusaTwo.IsCycle x := by
    induction h with
    | zero => exact blanusaTwo.zero_isCycle
    | factor h => exact h.isCycle
    | add _ _ h k => exact xor_isCycle h k
  unfold edge
  apply xor_isCycle (cy ((second_coordinates.span_eq _).mpr ⟨a.setWidth 9,rfl⟩))
  split
  · decide +kernel
  · exact blanusaTwo.zero_isCycle

def vector (a : W) : blanusaTwo.Cycle := ⟨edge a,edge_cycle a⟩

theorem vector_add (a b : W) : vector (a ^^^ b) = cycleSum (vector a) (vector b) :=
  Subtype.ext (edge_add _ _)

set_option maxRecDepth 12000 in
private theorem faithful : ((vectors 10).all fun w => edge w != 0 || w == 0) = true := by
  decide +kernel

theorem vector_bijective : Function.Bijective vector := by
  letI : Finite blanusaTwo.Cycle := Finite.of_injective (fun x : blanusaTwo.Cycle => x.val.toFin)
    (fun _ _ h => Subtype.ext (BitVec.eq_of_toNat_eq (congrArg Fin.val h)))
  apply (Nat.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,by rw [card_bits,blanusaTwo_cycle_card]; rfl⟩
  intro a b h
  apply BitVec.xor_eq_zero_iff.mp
  have he : edge (a ^^^ b) = 0#27 := by
    rw [edge_add,BitVec.xor_eq_zero_iff]
    exact congrArg (fun t : blanusaTwo.Cycle => t.val) h
  have hh := List.all_eq_true.mp faithful (a ^^^ b) (mem_vectors _)
  simpa [he] using hh

private theorem length_sums (xs : List V) : (sums xs).length = 2^xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sums,ih,pow_succ,Nat.mul_two]

variable {Y : Type} [Zero Y] [Finite Y]

private theorem outside_kernel_list (f : V → Y) (card : Nat.card Y ≤ 64)
    (xor : ∀ a b, f (a ^^^ b) = 0 ↔ f a = f b)
    (xs : List V) (len : xs.length ≤ 4) : ∃ v, v ∉ xs ∧ f v = 0 := by
  by_contra impossible
  have mem (v) (h : f v = 0) : v ∈ xs := by
    by_contra out
    exact impossible ⟨v,out,h⟩
  let r := Function.invFun f
  have sec (v) : f (r (f v)) = f v := Function.invFun_eq ⟨v,rfl⟩
  let enc (v) : Y × ↥xs.toFinset :=
    ⟨f v,v ^^^ r (f v),List.mem_toFinset.mpr (mem _ ((xor _ _).mpr (sec v).symm))⟩
  have inj : Function.Injective enc := by
    intro a b h
    have q : f a = f b := congrArg Prod.fst h
    have e : a ^^^ r (f a) = b ^^^ r (f b) := congrArg (fun p => p.2.val) h
    rw [q,BitVec.xor_left_inj] at e
    exact e
  have num := Nat.card_le_card_of_injective enc inj
  rw [card_bits,Nat.card_prod,Nat.card_eq_fintype_card (α := ↥xs.toFinset),Fintype.card_coe] at num
  have bound := Nat.mul_le_mul card ((List.toFinset_card_le xs).trans len)
  omega

theorem kernel_triple (f : V → Y) (card : Nat.card Y ≤ 64)
    (xor : ∀ a b, f (a ^^^ b) = 0 ↔ f a = f b) :
    ∃ vs : List V, vs.length = 3 ∧ Independent vs ∧ ∀ v ∈ sums vs, f v = 0 := by
  have rec_aux (n : Nat) (hn : n ≤ 3) :
      ∃ vs : List V, vs.length = n ∧ Independent vs ∧ ∀ v ∈ sums vs, f v = 0 := by
    induction n with
    | zero =>
      refine ⟨[],rfl,trivial,?_⟩
      have h := (xor 0 0).mpr rfl
      simpa [sums] using h
    | succ n ih =>
      obtain ⟨vs,sz,ind,z⟩ := ih (by omega)
      have small : (sums vs).length ≤ 4 := by
        rw [length_sums,sz]
        exact Nat.pow_le_pow_right (by decide : 0 < 2) (show n ≤ 2 by omega)
      obtain ⟨u,out,zero⟩ := outside_kernel_list f card xor _ small
      refine ⟨u::vs,by simp [sz],⟨out,ind⟩,?_⟩
      intro v hv
      rcases List.mem_append.mp hv with a|a
      · exact z v a
      obtain ⟨w,m,rfl⟩ := List.mem_map.mp a
      exact (xor _ _).mpr (zero.trans (z w m).symm)
  exact rec_aux 3 le_rfl

end HomologicalSnark.AlternatingPairs
