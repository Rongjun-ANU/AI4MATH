-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.Alternation
namespace FiveCDC.Graph
variable {n m : Nat} {L : Stars (Fin n) (Fin m)}
-- The complement of a perfect matching splits into two matchings exactly
-- when every circuit in that complement is even.
theorem complement_iff (a : Cubic L) {x : Bits (Fin m)} (h : Matching L x) :
    evenCircuits L (fun i => !(x i)) ↔ ∃ y, Sub y (fun i => !(x i)) ∧ Matching L y := by
  have k : Spanning L (fun i => !(x i)) := (matching_iff _).mpr (by simpa using h)
  exact ⟨alternate a k,fun ⟨_,p,q⟩ => alternating_even a k.1 p q⟩

set_option synthInstance.maxSize 600 in
theorem matching_criterion (a : Cubic L) :
    Colorable L 3 ↔ ∃ x, Matching L x ∧ evenCircuits L (fun i => !(x i)) := by
  constructor
  · rintro ⟨f,h⟩
    let X (i : Port) := fun e => decide (f e = i)
    have d (i) : Matching L (X i) := fun v =>
      (show ∀ a b c i : Port, a ≠ b → a ≠ c → b ≠ c →
        (decide (a = i)).toNat+(decide (b = i)).toNat+(decide (c = i)).toNat = 1
        by decide +kernel) _ _ _ i ((h v).ne (show (0 : Port) ≠ 1 by decide))
          ((h v).ne (show (0 : Port) ≠ 2 by decide)) ((h v).ne (show (1 : Port) ≠ 2 by decide))
    refine ⟨X 0,d 0,(complement_iff a (d 0)).mpr ⟨X 1,?_,d 1⟩⟩
    intro i p; simp [X] at p; simp [X,p]
  rintro ⟨x,p,q⟩
  obtain ⟨y,s,t⟩ := (complement_iff a p).mp q
  let label := fun a b : Bool => if a then (0 : Port) else if b then 1 else 2
  have localLaw : ∀ a b c d e f : Bool,
      a.toNat+b.toNat+c.toNat = 1 → d.toNat+e.toNat+f.toNat = 1 →
      (d = true → (!a) = true) → (e = true → (!b) = true) → (f = true → (!c) = true) →
      label a d ≠ label b e ∧ label a d ≠ label c f ∧ label b e ≠ label c f := by decide +kernel
  refine ⟨fun e => label (x e) (y e),fun v i j eq => ?_⟩
  have h := localLaw _ _ _ _ _ _ (p v) (t v) (s _) (s _) (s _)
  simp only [Function.comp_apply] at eq
  fin_cases i <;> fin_cases j <;> first
    | rfl | exact (h.1 eq).elim | exact (h.1 eq.symm).elim
    | exact (h.2.1 eq).elim | exact (h.2.1 eq.symm).elim
    | exact (h.2.2 eq).elim | exact (h.2.2 eq.symm).elim
end FiveCDC.Graph
