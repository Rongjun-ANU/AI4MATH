import Std

/-! Binary edge sets on cubic graphs. Gemini 4 Neon, GPT 6.3 Astra and Igniz.

A star lists the three incident edge indices. On an actual cubic graph the three
nonzero local even patterns are precisely its ways to choose two edges. The
linear maps below have the cycle *subtype* as domain, as in Definition 1.1. -/

namespace HomologicalSnark

abbrev Star (m : Nat) := Fin m × Fin m × Fin m

namespace Star

def bit (i : Fin m) : BitVec m := (1 : BitVec m) <<< i.val

def mask (s : Star m) := bit s.1 ||| bit s.2.1 ||| bit s.2.2

def pairs (s : Star m) : List (BitVec m) :=
  let p := bit s.1 ^^^ bit s.2.1
  let q := bit s.1 ^^^ bit s.2.2
  [p, q, p ^^^ q]

end Star

structure Presentation (m : Nat) where
  stars : List (Star m)

namespace Presentation

def Factor (G : Presentation m) (x : BitVec m) : Prop :=
  ∀ s ∈ G.stars, x &&& s.mask ∈ s.pairs

def IsCycle (G : Presentation m) (x : BitVec m) : Prop :=
  ∀ s ∈ G.stars, x &&& s.mask ∈ 0 :: s.pairs

instance (G : Presentation m) (x : BitVec m) : Decidable (G.Factor x) := by
  unfold Factor; infer_instance

instance (G : Presentation m) (x : BitVec m) : Decidable (G.IsCycle x) := by
  unfold IsCycle; infer_instance

theorem Factor.isCycle {G : Presentation m} {x : BitVec m} (h : G.Factor x) : G.IsCycle x :=
  fun s hs => List.mem_cons_of_mem _ (h s hs)

private theorem xor_outer (x y : BitVec m) : x ^^^ (y ^^^ x) = y := by
  rw [BitVec.xor_comm y x, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

private theorem four_closed (p q x y : BitVec m)
    (hx : x ∈ [0, p, q, p ^^^ q]) (hy : y ∈ [0, p, q, p ^^^ q]) :
    x ^^^ y ∈ [0, p, q, p ^^^ q] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at *
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
    simp [BitVec.xor_comm, xor_outer]

theorem xor_isCycle {G : Presentation m} {x y : BitVec m}
    (hx : G.IsCycle x) (hy : G.IsCycle y) : G.IsCycle (x ^^^ y) := by
  intro s hs
  have distrib : (x ^^^ y) &&& s.mask = (x &&& s.mask) ^^^ (y &&& s.mask) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
    cases x.getLsbD i <;> cases y.getLsbD i <;> cases s.mask.getLsbD i <;> rfl
  rw [distrib]
  exact four_closed _ _ _ _ (hx s hs) (hy s hs)

abbrev Cycle (G : Presentation m) := {x : BitVec m // G.IsCycle x}

def cycleSum {G : Presentation m} (x y : G.Cycle) : G.Cycle :=
  ⟨x.val ^^^ y.val, xor_isCycle x.property y.property⟩

/-- Additivity is equivalent to linearity over the two-element field. -/
structure CycleMap (G : Presentation m) (r : Nat) where
  eval : G.Cycle → BitVec r
  add : ∀ x y, eval (cycleSum x y) = eval x ^^^ eval y

namespace CycleMap

/-- An edge-mask notation for evaluation. All mathematical uses evaluate cycles. -/
def read {G : Presentation m} (L : G.CycleMap r) (x : BitVec m) : BitVec r :=
  if hx : G.IsCycle x then L.eval ⟨x, hx⟩ else 0

theorem read_xor {G : Presentation m} (L : G.CycleMap r) {x y : BitVec m}
    (hx : G.IsCycle x) (hy : G.IsCycle y) :
    L.read (x ^^^ y) = L.read x ^^^ L.read y := by
  simpa only [read, cycleSum, dite_eq_left hx, dite_eq_left hy, dite_eq_left (xor_isCycle hx hy)]
    using L.add ⟨x, hx⟩ ⟨y, hy⟩

def SumFreeImage {G : Presentation m} (L : G.CycleMap r) : Prop :=
  ∀ a b c, G.Factor a → G.Factor b → G.Factor c →
    L.read a ^^^ L.read b ^^^ L.read c ≠ 0

end CycleMap

/-- Repeated factors are allowed and recover the individual factors. -/
def Forbidden (G : Presentation m) (z : BitVec m) : Prop :=
  ∃ a b c, G.Factor a ∧ G.Factor b ∧ G.Factor c ∧ a ^^^ b ^^^ c = z

theorem sumFree_iff_kernel_avoids {G : Presentation m} (L : G.CycleMap r) :
    L.SumFreeImage ↔ ∀ z, G.Forbidden z → L.read z ≠ 0 := by
  constructor
  · rintro h _ ⟨a, b, c, ha, hb, hc, rfl⟩
    rw [L.read_xor (xor_isCycle ha.isCycle hb.isCycle) hc.isCycle,
        L.read_xor ha.isCycle hb.isCycle]
    exact h a b c ha hb hc
  · intro h a b c ha hb hc
    have hz := h _ ⟨a, b, c, ha, hb, hc, rfl⟩
    rwa [L.read_xor (xor_isCycle ha.isCycle hb.isCycle) hc.isCycle,
         L.read_xor ha.isCycle hb.isCycle] at hz

/-- Minimum possible target dimension, expressed without a choice of minimizer. -/
def HasRank (G : Presentation m) (r : Nat) : Prop :=
  0 < r ∧ (∃ L : G.CycleMap r, L.SumFreeImage) ∧
    ∀ k, 0 < k → (∃ L : G.CycleMap k, L.SumFreeImage) → r ≤ k

end Presentation
end HomologicalSnark
