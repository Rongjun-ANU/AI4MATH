-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.PetersenTheorem

namespace FiveCDC.P
set_option maxHeartbeats 5000000

def edge : List V → Equiv.Perm E
  | [] => Equiv.refl _
  | t::w => (edge w).trans (⟨te t,te t,fun i => ((automorphisms t).2 i).1,
      fun i => ((automorphisms t).2 i).1⟩ : Equiv.Perm E)

theorem edges_act (w : List V) (e : E) :
    ends (edge w e) = (vertex w (ends e).1,vertex w (ends e).2) ∨
    ends (edge w e) = (vertex w (ends e).2,vertex w (ends e).1) := by
  induction w with
  | nil => exact .inl rfl
  | cons t w ih =>
    have q := ((automorphisms t).2 (edge w e)).2
    rcases ih with a|a <;> rw [a] at q
    · exact q
    · exact q.symm

theorem edge_unique {w z : List V} (h : vertex w = vertex z) : edge w = edge z := by
  apply Equiv.ext
  intro e
  apply (show ∀ a b : E, ends a = ends b ∨ ends a = (ends b).swap → a = b by decide +kernel)
  have a := edges_act w e
  rw [h] at a
  rcases a with a|a <;> rcases edges_act z e with b|b <;>
    rw [a,b] <;> first | exact .inl rfl | exact .inr rfl

theorem push (w : List V) (A : Lab E) (i : Col) (e : E) :
    word w A i e = A i ((edge w).symm e) := by
  induction w generalizing e with
  | nil => rfl
  | cons t w ih => exact ih (te t e)

theorem parity_unique {w z : List V} (h : vertex w = vertex z) :
    w.length % 2 = z.length % 2 := by
  let x : Index := (false,0)
  have q : word w (rep x) = word z (rep x) := by
    funext i e; rw [push,push,edge_unique h]
  have a := component_parity w x
  rw [q] at a
  have b := congrArg Prod.fst (sep (a.symm.trans (component_parity z x)))
  simp only [x] at b
  split at b <;> split at b <;> first | contradiction | omega

theorem pentagon_action (w : List V) (b : Bool) (i : Fin 6) :
    ∃ j, ∀ e, bits (pent (if w.length % 2 = 0 then b else !b) j) e =
      bits (pent b i) ((edge w).symm e) := by
  induction w with
  | nil => exact ⟨i, fun _ => rfl⟩
  | cons t w ih =>
    obtain ⟨j,h⟩ := ih
    obtain ⟨k,p⟩ := exchange t (if w.length % 2 = 0 then b else !b) j
    have r : (if (t::w).length % 2 = 0 then b else !b) =
        !(if w.length % 2 = 0 then b else !b) := by
      rw [List.length_cons]
      split <;> split <;> simp <;> omega
    rw [r]
    refine ⟨k,fun e => ?_⟩
    rw [p,h]; rfl

theorem equiv_induces (σ : Equiv.Perm Col) : Induces σ (autEquiv σ).val := by
  have h := induced (generate σ).choose
  rw [(generate σ).choose_spec] at h
  exact h

theorem equiv_mul (σ τ : Equiv.Perm Col) :
    (autEquiv (σ * τ)).val = (autEquiv σ).val * (autEquiv τ).val :=
  same_vertex (equiv_induces _) (fun i v =>
    (equiv_induces τ i v).trans (equiv_induces σ _ _))

end FiveCDC.P
