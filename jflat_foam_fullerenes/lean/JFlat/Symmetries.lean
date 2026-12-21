/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.Modules

/-! Remark 3.1. A graded action on the quotient must preserve its
lowest binary line. A second generator may come from two cones
whose classes agree. -/
namespace JFlat.Symmetries
open Submodule Module

variable {V : Type} [AddCommGroup V] [Module F V]

theorem fixes_line (L : Submodule F V) [FiniteDimensional F L]
    (dim : finrank F L = 1) (g : V ≃ₗ[F] V) (stable : ∀ x ∈ L, g x ∈ L) :
    ∀ x ∈ L, g x = x := by
  intro x hx
  by_cases e : x = 0
  · rw [e,map_zero]
  have k : F ∙ x = L := by
    apply Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem x L).mpr hx)
    rw [finrank_span_singleton e,dim]
  have h := stable x hx
  rw [← k] at h
  obtain ⟨a,ha⟩ := mem_span_singleton.mp h
  have pair : ∀ t : F, t = 0 ∨ t = 1 := by decide
  rcases pair a with rfl|rfl
  · rw [zero_smul,← map_zero g] at ha
    exact absurd (g.injective ha).symm e
  · simpa using ha.symm

theorem fixes_quotient {R : Type} [CommRing R] [Module R V]
    (g : V ≃ₗ[R] V) (L : Submodule F V) [FiniteDimensional F L]
    (dim : finrank F L = 1) (binary : V ≃ₗ[F] V) (action : ∀ x, binary x = g x)
    (stable : ∀ x ∈ L, binary x ∈ L)
    (u v A B : V) (bottom : u ∈ L) (cones : A = v ∧ B = v)
    (perm : g A = A ∨ g A = B)
    (gen : ∀ x : V, ∃ a b : R, x = a • u + b • v) :
    ∀ x, g x = x := by
  have gu : g u = u := (action u).symm.trans (fixes_line L dim binary stable u bottom)
  have gv : g v = v := by rw [cones.1,cones.2] at perm; exact perm.elim id id
  intro x
  obtain ⟨a,b,rfl⟩ := gen x
  rw [map_add,map_smul,map_smul,gu,gv]

end JFlat.Symmetries
