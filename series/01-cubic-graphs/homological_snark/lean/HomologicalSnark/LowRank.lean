import HomologicalSnark.Certificates

/-! The low-dimensional half of Lemma 2.2 and its use in Theorem 3.1(b).
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark
open Presentation

def vectors (r : Nat) : List (BitVec r) := List.ofFn fun i => BitVec.ofFin i

theorem mem_vectors (x : BitVec r) : x ∈ vectors r := List.mem_ofFn.mpr ⟨x.toFin, rfl⟩

/-- Dot product with a mask of selected coordinates. -/
def dot (u x : BitVec r) : BitVec 1 :=
  BitVec.ofBool (parity ((List.finRange r).filter fun i => u.getLsbD i.val) x)

theorem dot_xor (u x y : BitVec r) : dot u (x ^^^ y) = dot u x ^^^ dot u y := by
  simp only [dot, parity_xor, BitVec.ofBool_xor_ofBool]

/-- A characteristic vector lets the kernel check every subset of the small target. -/
private noncomputable def subsetMask (S : BitVec r → Prop) : BitVec (2 ^ r) := by
  classical
  exact (BitVec.ofBoolListLE (List.ofFn fun i : Fin (2 ^ r) => decide (S (BitVec.ofFin i)))).cast
    (by simp)

private theorem marked (S : BitVec r → Prop) (x : BitVec r) :
    (subsetMask S).getLsbD x.toNat = true ↔ S x := by
  classical
  simp only [subsetMask, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left x.isLt, Option.getD_some,
    decide_eq_true_eq]
  rfl

private def noPair (r : Nat) (s : BitVec (2 ^ r)) : Bool :=
  (vectors r).all fun a => !s.getLsbD a.toNat || (vectors r).all fun b =>
    !s.getLsbD b.toNat || !s.getLsbD (a ^^^ b).toNat

private def hasPlane (r : Nat) (s : BitVec (2 ^ r)) : Bool :=
  (vectors r).any fun u => (vectors r).any (fun z => dot u z == 1) &&
    (vectors r).all fun a => !s.getLsbD a.toNat || dot u a == 1

private def maskRigidity (r : Nat) : Prop :=
  (vectors (2 ^ r)).all (fun s => !noPair r s || hasPlane r s) = true

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem smallMasks : maskRigidity 1 ∧ maskRigidity 2 ∧ maskRigidity 3 := by
  unfold maskRigidity
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Every sum-free subset in positive dimension at most three lies in the
level-one hyperplane of a nonzero linear functional, including the empty subset. -/
theorem small_sumFree_hyperplane {r : Nat} (pos : 0 < r) (small : r ≤ 3)
    (S : BitVec r → Prop) (sf : ∀ a b, S a → S b → ¬ S (a ^^^ b)) :
    ∃ u : BitVec r, (∃ z, dot u z = 1) ∧ (∀ a, S a → dot u a = 1) := by
  have checked : maskRigidity r := by
    have h : r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases h with rfl | rfl | rfl
    · exact smallMasks.1
    · exact smallMasks.2.1
    · exact smallMasks.2.2
  have hn : noPair r (subsetMask S) = true := by
    apply List.all_eq_true.mpr
    intro a _
    by_cases ha : S a
    · simp only [(marked S a).mpr ha, Bool.not_true, Bool.false_or]
      apply List.all_eq_true.mpr
      intro b _
      cases hb : (subsetMask S).getLsbD b.toNat with
      | false => simp
      | true =>
        have hc : (subsetMask S).getLsbD (a ^^^ b).toNat ≠ true :=
          fun yes => sf a b ha ((marked S _).mp hb) ((marked S _).mp yes)
        simp only [Bool.not_true, Bool.false_or, Bool.not_eq_true']
        exact Bool.eq_false_iff.mpr hc
    · simp [Bool.eq_false_iff.mpr (fun yes => ha ((marked S _).mp yes))]
  have answer := List.all_eq_true.mp checked (subsetMask S) (mem_vectors _)
  simp only [hn, Bool.not_true, Bool.false_or, hasPlane, List.any_eq_true, Bool.and_eq_true,
    beq_iff_eq, List.all_eq_true] at answer
  obtain ⟨u, _, ⟨z, _, hz⟩, hu⟩ := answer
  exact ⟨u, ⟨z, hz⟩, fun a ha => by simpa [(marked S a).mpr ha] using hu a (mem_vectors _)⟩

namespace Presentation

theorem zero_isCycle (G : Presentation m) : G.IsCycle 0 := by
  intro s _
  simp [BitVec.zero_and]

theorem CycleMap.read_zero {G : Presentation m} (L : G.CycleMap r) : L.read 0 = 0 := by
  have h := L.read_xor G.zero_isCycle G.zero_isCycle
  simpa using h

def cycleListSum : List (BitVec m) → BitVec m
  | [] => 0
  | x :: xs => x ^^^ cycleListSum xs

private theorem listSum_cycle {G : Presentation m} {xs : List (BitVec m)}
    (h : ∀ x ∈ xs, G.Factor x) : G.IsCycle (cycleListSum xs) := by
  induction xs with
  | nil => exact G.zero_isCycle
  | cons x xs ih => exact xor_isCycle (h x (by simp)).isCycle (ih (fun y hy => h y (by simp [hy])))

private theorem odd_factor_sum {G : Presentation m} (L : G.CycleMap 1)
    (one : ∀ x, G.Factor x → L.read x = 1) (xs : List (BitVec m))
    (h : ∀ x ∈ xs, G.Factor x) :
    L.read (cycleListSum xs) = BitVec.ofNat 1 xs.length := by
  induction xs with
  | nil => exact L.read_zero
  | cons x xs ih =>
    have tail : ∀ y ∈ xs, G.Factor y := fun y hy => h y (by simp [hy])
    rw [cycleListSum, L.read_xor (h x (by simp)).isCycle (listSum_cycle tail),
      one x (h x (by simp)), ih tail]
    apply BitVec.eq_of_toNat_eq
    have casesMod : xs.length % 2 = 0 ∨ xs.length % 2 = 1 := by omega
    rcases casesMod with hmod | hmod <;> simp [BitVec.toNat_xor, Nat.add_mod, hmod]

/-- An odd zero-sum of actual two-factors rules out every sum-free linear image
in dimensions one, two and three. -/
theorem odd_zero_sum_no_low_rank {G : Presentation m} (xs : List (BitVec m))
    (factors : ∀ x ∈ xs, G.Factor x) (odd : xs.length % 2 = 1) (zero : cycleListSum xs = 0)
    {r : Nat} (pos : 0 < r) (small : r ≤ 3) (L : G.CycleMap r) : ¬ L.SumFreeImage := by
  intro sf
  let S := fun v => ∃ a, G.Factor a ∧ L.read a = v
  have hsf : ∀ a b, S a → S b → ¬ S (a ^^^ b) := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ ⟨c, hc, eq⟩
    apply sf a b c ha hb hc
    rw [eq, BitVec.xor_self]
    rfl
  obtain ⟨u, _, hu⟩ := small_sumFree_hyperplane pos small S hsf
  let P : G.CycleMap 1 :=
    { eval := fun x => dot u (L.eval x), add := fun x y => by rw [L.add, dot_xor] }
  have one : ∀ x, G.Factor x → P.read x = 1 := by
    intro x hx
    simpa only [CycleMap.read, dite_eq_left hx.isCycle, P] using hu (L.read x) ⟨x, hx, rfl⟩
  have contra := odd_factor_sum P one xs factors
  rw [zero, P.read_zero] at contra
  have := congrArg BitVec.toNat contra
  simp [odd] at this

end Presentation
end HomologicalSnark
