-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.Quotients

namespace FiveCDC
variable {E : Type} {G : Code E}

theorem simple (x y : State G) : ¬Adj x x ∧ (Adj x y ↔ Adj y x) :=
  ⟨fun h => h.1 rfl,fun h => ⟨h.1.symm,h.2.symm⟩,fun h => ⟨h.1.symm,h.2.symm⟩⟩

theorem on_states {A B : Lab E} (p : Path G A B) (v : Valid G A) (w : Valid G B) :
    Relation.ReflTransGen Adj (state (G := G) ⟨A,v⟩) (state (G := G) ⟨B,w⟩) := by
  induction p with
  | @one A B h =>
    by_cases e : Same A B
    · rw [(state_eq (G := G) (A := ⟨A,v⟩) (B := ⟨B,w⟩)).mpr e]
    · exact .single ((adj_state _ _).mpr ⟨e,h⟩)
  | concat p _ ih ik => exact (ih v (p.valid v)).trans (ik (p.valid v) w)

theorem connected_iff (x y : State G) : part x = part y ↔ Relation.ReflTransGen Adj x y := by
  constructor
  · intro h
    have a := on_states (cluster_eq.mp h) x.out.property y.out.property
    rw [show state x.out = x from x.out_eq,show state y.out = y from y.out_eq] at a
    exact a
  · intro h
    induction h with
    | refl => rfl
    | tail _ a ih => exact ih.trans (cluster_eq.mpr (.one a.2))
end FiveCDC
