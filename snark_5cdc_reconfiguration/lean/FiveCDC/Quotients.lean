-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.Connectivity
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

namespace FiveCDC
open scoped Classical
noncomputable section
variable {E : Type}

abbrev Cover (G : Code E) := {A : Lab E // Valid G A}
def rel (G : Code E) : Setoid (Cover G) where
  r A B := Same A.val B.val
  iseqv := ⟨fun _ => Same.refl _,fun h => Same.symm h,fun h k => Same.trans h k⟩
def linked (G : Code E) : Setoid (Cover G) where
  r A B := Path G A.val B.val
  iseqv := ⟨fun _ => .one (.inl (Same.refl _)),fun h => Path.symm h,fun h k => Path.concat h k⟩
abbrev State (G : Code E) := Quotient (rel G)
abbrev Cluster (G : Code E) := Quotient (linked G)
variable {G : Code E} {p : Port → E}
def state (A : Cover G) : State G := Quotient.mk _ A
def cluster (A : Cover G) : Cluster G := Quotient.mk _ A
theorem state_eq {A B : Cover G} : state A = state B ↔ Same A.val B.val := Quotient.eq
theorem cluster_eq {A B : Cover G} : cluster A = cluster B ↔ Path G A.val B.val := Quotient.eq

def part (x : State G) : Cluster G := cluster x.out
theorem part_state (A : Cover G) : part (state A) = cluster A :=
  cluster_eq.mpr (.one (.inl (state_eq.mp (Quotient.out_eq (state A)))))

def Adj (x y : State G) := x ≠ y ∧ Step G x.out.val y.out.val
theorem adj_state (A B : Cover G) :
    Adj (state A) (state B) ↔ ¬Same A.val B.val ∧ Step G A.val B.val := by
  have h := state_eq.mp (Quotient.out_eq (state A))
  have k := state_eq.mp (Quotient.out_eq (state B))
  unfold Adj
  rw [Ne,state_eq]
  exact and_congr_right fun _ => ⟨fun f => (f.before h.symm).after k,
    fun f => (f.before h).after k.symm⟩

def frame (s : Star G p) (A : Cover G) := (frame_exists s A.property).choose
theorem frame_spec (s : Star G p) (A : Cover G) : Frame p A.val (frame s A) :=
  (frame_exists s A.property).choose_spec

def up (s : Star G p) (A : Cover G) (t : Fin 3) : Cover (expand G p) :=
  ⟨_,lift_valid A.property (frame_spec s A) t⟩
def rise (s : Star G p) (z : State G × Fin 3) : State (expand G p) :=
  state (up s z.1.out z.2)

theorem rise_bijective (s : Star G p) (cov : Covered G) (n : NoFour G) :
    Function.Bijective (rise s) := by
  constructor
  · rintro ⟨x,t⟩ ⟨y,u⟩ eq
    have h := state_eq.mp eq
    have w : state x.out = state y.out := state_eq.mpr h.contract
    have e : x = y := x.out_eq.symm.trans (w.trans y.out_eq)
    subst y
    have g : t = u := lift_separate (free cov n x.out.property) h
    rw [g]
  · intro u
    let A : Cover G := ⟨_,contract_valid u.out.property⟩
    let x := state A
    obtain ⟨B,r,hB⟩ := relabel_over (B := u.out.val)
      (state_eq.mp (show state A = state x.out from x.out_eq.symm))
    obtain ⟨t,ht⟩ := lift_exhaust (r.valid u.out.property)
      (show Frame p (contract B) (frame s x.out) by rw [hB]; exact frame_spec s x.out)
    rw [hB] at ht
    refine ⟨(x,t),Eq.trans ?_ u.out_eq⟩
    apply state_eq.mpr
    rw [ht] at r
    exact r.symm

theorem typeI_iso (s : Star G p) (x y : State G) :
    Adj (rise s (x,0)) (rise s (y,0)) ↔ Adj x y := by
  change Adj (state (up s x.out 0)) (state (up s y.out 0)) ↔ _
  have hx : straight p (up s x.out 0).val := lift_straight.mpr rfl
  have hy : straight p (up s y.out 0).val := lift_straight.mpr rfl
  have h : (Same (up s x.out 0).val (up s y.out 0).val) ↔ Same x.out.val y.out.val :=
    ⟨fun e => e.contract, straight_unique hx hy⟩
  rw [adj_state,h,straight_iso s (up s x.out 0).property hx hy]
  exact and_congr_left (fun _ => not_congr (state_eq.symm.trans
    (by rw [show state x.out = x from x.out_eq,
      show state y.out = y from y.out_eq])))

def kind (t : Fin 3) : Bool := decide (t = 0)
def splitC (s : Star G p) (z : Cluster G × Bool) : Cluster (expand G p) :=
  cluster (up s z.1.out (if z.2 then 0 else 1))

theorem split_eq (s : Star G p) (A B : Cover G) (t u : Fin 3) :
    cluster (up s A t) = cluster (up s B u) ↔ cluster A = cluster B ∧ kind t = kind u := by
  rw [cluster_eq,path_iff s (up s A t).property (up s B u).property,cluster_eq]
  change Path G A.val B.val ∧ (straight p (liftLab p A.val (frame s A) t) ↔
    straight p (liftLab p B.val (frame s B) u)) ↔ _
  rw [lift_straight,lift_straight]
  simp [kind]

theorem split_part (s : Star G p) (x : State G) (t : Fin 3) :
    part (rise s (x,t)) = splitC s (part x,kind t) := by
  unfold rise splitC
  rw [part_state,split_eq]
  exact ⟨(part x).out_eq.symm, by cases h : kind t <;> rfl⟩

theorem split_bijective (s : Star G p) : Function.Bijective (splitC s) := by
  constructor
  · rintro ⟨x,b⟩ ⟨y,d⟩ eq
    obtain ⟨k,h⟩ := (split_eq s _ _ _ _).mp eq
    have e : x = y := x.out_eq.symm.trans (k.trans y.out_eq)
    subst y
    cases b <;> cases d <;> first | rfl | contradiction
  · intro u
    let A : Cover G := ⟨_,contract_valid u.out.property⟩
    obtain ⟨t,ht⟩ := lift_exhaust u.out.property (frame_spec s A)
    refine ⟨(cluster A,kind t), Eq.trans ?_ u.out_eq⟩
    have w : up s A t = u.out := Subtype.ext ht.symm
    change splitC s (cluster A,kind t) = cluster u.out
    rw [← w]
    exact (split_eq s _ _ _ _).mpr ⟨(cluster A).out_eq, by cases h : kind t <;> rfl⟩

variable [Fintype E]

noncomputable instance stateFinite (G : Code E) : Fintype (State G) := Quotient.fintype _
noncomputable instance clusterFinite (G : Code E) : Fintype (Cluster G) := Quotient.fintype _
def total (G : Code E) := Fintype.card (State G)
def kappa (G : Code E) := Fintype.card (Cluster G)
def size (k : Cluster G) : ℕ := ∑ x : State G, if part x = k then 1 else 0

theorem triple_total (s : Star G p) (cov : Covered G) (n : NoFour G) :
    total (expand G p) = 3 * total G := by
  unfold total
  rw [← Fintype.card_congr (Equiv.ofBijective _ (rise_bijective s cov n)),
    Fintype.card_prod, Fintype.card_fin, Nat.mul_comm]

theorem double_kappa (s : Star G p) : kappa (expand G p) = 2 * kappa G := by
  unfold kappa
  rw [← Fintype.card_congr (Equiv.ofBijective _ (split_bijective s)),
    Fintype.card_prod, Fintype.card_bool, Nat.mul_comm]

theorem split_size (s : Star G p) (cov : Covered G) (n : NoFour G)
    (k : Cluster G) (b : Bool) :
    size (splitC s (k,b)) = size k + (if b then 0 else size k) := by
  let e := Equiv.ofBijective _ (rise_bijective s cov n)
  unfold size
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  have q (x : State G) (t : Fin 3) : part (e (x,t)) = splitC s (k,b) ↔
      part x = k ∧ kind t = b := by
    rw [show part (e (x,t)) = _ from split_part s x t, (split_bijective s).1.eq_iff,
      Prod.mk.injEq]
  have u : (Finset.univ : Finset (Fin 3)) = {0,1,2} := by decide
  cases b
  · rw [ite_eq_right (by decide : ¬false = true), ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    simp [u,q,kind]
  · simp [u,q,kind]

end
end FiveCDC
