import HomologicalSnark.PairingDimension
import Mathlib.Algebra.Group.Defs

/-! An obstruction from the ambient intersection pairing, without an
assumption on orientations of facial walks.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.AlternatingPairs
open BinarySubspaces BlanusaCensus Presentation

structure Intersection (Y : Type) [AddCommGroup Y] where
  eval : Y → Y → Bool
  alt : ∀ x, eval x x = false
  symm : ∀ x y, eval x y = eval y x
  add : ∀ x y z, eval x (y + z) = (eval x y ^^ eval x z)
  nonsingular : ∀ x, (∀ y, eval x y = false) → x = 0

variable {Y : Type} [AddCommGroup Y]

theorem paired_obstruction [Finite Y] (card : Nat.card Y ≤ 64)
    (two : ∀ y : Y, y + y = 0) (B : Intersection Y)
    (f : blanusaTwo.Cycle → Y) (add : ∀ x y, f (cycleSum x y) = f x + f y)
    (onto : Function.Surjective f)
    (sep : ∀ a b : blanusaTwo.Cycle, a.val &&& b.val = 0 → B.eval (f a) (f b) = false) :
    ∃ z : blanusaTwo.Cycle, blanusaTwo.Forbidden z.val ∧ f z = 0 := by
  let g (x : W) := f (vector x)
  have ga (x y : W) : g (x ^^^ y) = g x + g y := by unfold g; rw [vector_add,add]
  let P : Pairing := ⟨fun x y => B.eval (g x) (g y),fun _ _ => B.symm ..,
    fun _ => B.alt _,fun x y z => by rw [ga,B.add]⟩
  have killed (x y) : g (up (x ^^^ y)) = 0 ↔ g (up x) = g (up y) := by
    have ux : up (x ^^^ y) = up x ^^^ up y := BitVec.setWidth_xor
    rw [ux,ga]
    constructor
    · exact fun eq => add_right_cancel (eq.trans (two _).symm)
    · intro eq
      rw [eq,two]
  obtain ⟨vs,len,ind,vzero⟩ := kernel_triple (fun v => g (up v)) card killed
  by_contra no
  let s := mask (sums vs)
  have dim : IsSubspaceOfDim second.pool s 3 := by
    refine ⟨vs,len,ind,?_,rfl⟩
    intro v m
    apply (second_coordinates.allowed _).mpr
    intro bad
    exact no ⟨vector (up v),by change blanusaTwo.Forbidden (edge _); rwa [edge_up],vzero v m⟩
  have dis (a b : W) (h : edge a &&& edge b = 0) : P.eval a b = false :=
    sep _ _ h
  have kr (u : V) (h : has s u = true) (y : W) : P.eval (up u) y = false := by
    change B.eval (g (up u)) (g y) = false
    rw [vzero u ((has_mask _ _).mp h),B.symm]
    have z := B.add (g y) 0 0
    simpa using z
  obtain ⟨v,hv,h⟩ := radical P dis dim kr
  apply no
  refine ⟨vector (up v),by change blanusaTwo.Forbidden (edge _); rwa [edge_up],?_⟩
  apply B.nonsingular
  intro y
  obtain ⟨x,rfl⟩ := onto y
  obtain ⟨w,rfl⟩ := vector_bijective.surjective x
  exact h w

end HomologicalSnark.AlternatingPairs
