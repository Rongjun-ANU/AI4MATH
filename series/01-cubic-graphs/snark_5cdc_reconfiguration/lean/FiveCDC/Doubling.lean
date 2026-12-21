-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.Components
namespace FiveCDC
open scoped Classical
noncomputable section
variable {E V : Type} {G : Code E} {p : Port → E}

-- A facial triangle is a component, even when the same colour occurs elsewhere.
def Facial (B : Lab (Up E)) := ∃ i, Sub triangle (B i)
theorem facial_iff {B : Lab (Up E)} (s : Star G p) (v : Valid (expand G p) B) :
    Facial B ↔ ¬ straight p B := by
  constructor
  · rintro ⟨i,hi⟩ st
    have f (a : Port) : contract B i (p a) = true := (st i a).symm.trans (hi (.inr a) rfl)
    have k := s _ ((contract_valid v).1 i)
    rw [f,f,f] at k; contradiction
  intro h
  obtain ⟨σ,fr⟩ := frame_exists s (contract_valid v)
  obtain ⟨t,eq⟩ := lift_exhaust v fr
  rw [eq] at h ⊢
  rw [lift_straight] at h
  unfold Frame at fr
  fin_cases t
  · contradiction
  · refine ⟨σ 3,?_⟩
    rintro (e|a) he
    · contradiction
    · simp [liftLab,patch,tag,fr,patternB]
  · refine ⟨σ 4,?_⟩
    rintro (e|a) he
    · contradiction
    · simp [liftLab,patch,tag,fr,patternB]

theorem typeII_edge (s : Star G p) (cov : Covered G) (n : NoFour G) (x : State G) :
    Adj (rise s (x,1)) (rise s (x,2)) := by
  rw [Adj]
  have ne : rise s (x,1) ≠ rise s (x,2) :=
    (rise_bijective s cov n).1.ne (by simp)
  have q : Step (expand G p) (up s x.out 1).val (up s x.out 2).val := by
    obtain ⟨m,eq⟩ := triangle_switch (G := G) (frame_spec s x.out)
    exact .inr ⟨_,_,_,m,⟨Equiv.refl _,congrFun eq.symm⟩⟩
  exact ⟨ne,(q.before (state_eq.mp (rise s (x,1)).out_eq)).after
    (state_eq.mp (rise s (x,2)).out_eq).symm⟩

structure Doubles [Fintype E] (G : Code E) (H : Code (Up E)) : Prop where
  number : total H = 3 * total G
  count : kappa H = 2 * kappa G
  classification : ∃ (U : State G × Fin 3 ≃ State H) (C : Cluster G × Bool ≃ Cluster H),
    (∀ x t, Same (contract (U (x,t)).out.val) x.out.val) ∧
    (∀ x t, Facial (U (x,t)).out.val ↔ t ≠ 0) ∧
    (∀ x y, Adj (U (x,0)) (U (y,0)) ↔ Adj x y) ∧
    (∀ x, Adj (U (x,1)) (U (x,2))) ∧
    (∀ x t, part (U (x,t)) = C (part x,kind t)) ∧
    ∀ k, size (C (k,true)) = size k ∧ size (C (k,false)) = 2 * size k

theorem doubling [Fintype E] (s : Star G p) (c : Covered G) (n : NoFour G) :
    Doubles G (expand G p) := by
  refine ⟨triple_total s c n,double_kappa s,Equiv.ofBijective _ (rise_bijective s c n),
    Equiv.ofBijective _ (split_bijective s),?_,?_,typeI_iso s,typeII_edge s c n,split_part s,?_⟩
  · intro x t
    have h : Same (rise s (x,t)).out.val (up s x.out t).val :=
      state_eq.mp (rise s (x,t)).out_eq
    exact h.contract
  · intro x t
    change Facial (rise s (x,t)).out.val ↔ _
    have h : Same (rise s (x,t)).out.val (up s x.out t).val :=
      state_eq.mp (rise s (x,t)).out_eq
    rw [facial_iff s (rise s (x,t)).out.property]
    apply not_congr
    exact (show straight p (rise s (x,t)).out.val ↔ straight p (up s x.out t).val from
      ⟨h.straight,h.symm.straight⟩).trans lift_straight
  · intro k
    change size (splitC s (k,true)) = size k ∧ size (splitC s (k,false)) = 2 * size k
    simp [split_size s c n,Nat.two_mul]

namespace Graph
theorem theorem41 [Fintype E] {L : Stars V E} (c : Cubic L)
    (n : NoFour (code L)) (v : V) :
    Doubles (code L) (code (trunc L v)) := by
  rw [code_trunc]
  exact doubling (star L v) (cover c) n

theorem triangle_face {L : Stars V E} (v : V) {B : Lab (Up E)}
    (h : Valid (code (trunc L v)) B) :
    (∃ i, Component (trunc L v) (B i) triangle) ↔ ¬ straight (L v) B := by
  have c : Circuit (code (trunc L v)) triangle := by
    rw [code_trunc]; exact triangle_circuit _ _
  have hv := h
  rw [code_trunc] at hv
  rw [← facial_iff (star L v) hv]
  exact exists_congr fun i => (component_iff (h.1 i)).trans (and_iff_right c)

end Graph
end
end FiveCDC
