import Toroidal.Threshold

namespace Toroidal.Rays
open Dir

def sign (d e : Dir) : ℤ := if d=e then 0 else
  if (d,e)=(flat,left) ∨ (d,e)=(left,up) ∨ (d,e)=(up,flat) then 1 else -1

private theorem uniform : ∀ (f : Dir → Dir), Function.Bijective f → (∀ d, f d ≠ d) →
    ∀ d, sign d (f d)=sign flat (f flat) := by decide

def branch {a b : ℤ} (c : Labels a b) (v : Vertex (TorusCell a b)) :=
  ∀ d, frameAt c v d≠d

def emits {a b : ℤ} (c : Labels a b) (v : Vertex (TorusCell a b)) :=
  if v.1 then sign flat (frameAt c v flat)<0 else 0<sign flat (frameAt c v flat)

def Arc {a b : ℤ} (c : Labels a b) (u v : Vertex (TorusCell a b)) :=
  ∃ x d, (0<sign d (c x d) ∧ u=(false,x) ∧ v=(true,x+project a b (offset d))) ∨
    (sign d (c x d)<0 ∧ v=(false,x) ∧ u=(true,x+project a b (offset d)))

private theorem endpoints {a b : ℤ} (c : Labels a b) (hc : Proper c) {u v}
    (edge : Arc c u v) : (branch c u → emits c u) ∧ (branch c v → ¬emits c v) := by
  obtain ⟨x,d,h|h⟩ := edge
  · obtain ⟨sg,rfl,rfl⟩ := h
    constructor
    · intro h
      have e := uniform (c x) (hc.A x) h d
      change 0<sign flat (c x flat); omega
    · intro h
      have e := uniform _ (hc.B (x+project a b (offset d))) h d
      simp only [atB,add_sub_cancel_right] at e
      change ¬sign flat (atB c (x+project a b (offset d)) flat)<0
      unfold atB; omega
  · obtain ⟨sg,rfl,rfl⟩ := h
    constructor
    · intro h
      have e := uniform _ (hc.B (x+project a b (offset d))) h d
      simp only [atB,add_sub_cancel_right] at e
      change sign flat (atB c (x+project a b (offset d)) flat)<0
      unfold atB; omega
    · intro h
      have e := uniform (c x) (hc.A x) h d
      change ¬0<sign flat (c x flat); omega

/-- All nonempty directed paths between branches run from an emitting branch
to a receiving one. In particular suppression gives no loops. -/
theorem bipartite {a b : ℤ} (c : Labels a b) (hc : Proper c) {u v}
    (bu : branch c u) (bv : branch c v) (path : Relation.TransGen (Arc c) u v) :
    emits c u ∧ ¬emits c v ∧ u≠v := by
  have start {s t} (p : Relation.TransGen (Arc c) s t) (b : branch c s) : emits c s := by
    induction p with
    | single e => exact (endpoints c hc e).1 b
    | tail _ _ ih => exact ih
  have finish {s t} (p : Relation.TransGen (Arc c) s t) (b : branch c t) : ¬emits c t := by
    cases p with
    | single e => exact (endpoints c hc e).2 b
    | tail _ e => exact (endpoints c hc e).2 b
  have h := start path bu; have h' := finish path bv
  exact ⟨h,h',fun eq => h' (eq ▸ h)⟩

/-- At a branch the three missing colors (Klein differences) occur in the same
cyclic order. At a through vertex the two changed ports have one common
missing color and opposite signs. -/
def other (d e : Dir) : Dir :=
  if d≠flat ∧ e≠flat then flat else if d≠left ∧ e≠left then left else up

theorem cyclic_ports : ∀ (f : Dir → Dir), Function.Bijective f → (∀ d, f d≠d) →
    (other flat (f flat),other left (f left),other up (f up))=(up,flat,left) ∨
    (other flat (f flat),other left (f left),other up (f up))=(left,up,flat) := by decide

theorem through_ports : ∀ (f : Dir → Dir), Function.Bijective f → (∃ d, f d=d) →
    ∀ d e, d≠e → f d≠d → f e≠e →
      other d (f d)=other e (f e) ∧ sign d (f d)= -sign e (f e) := by decide

/-- In a boundary traversal of a bipartite ribbon graph with uniform cyclic
order, the side alternates and the color advances. A nonempty closed
traversal therefore has length a positive multiple of six. -/
theorem face_length (n : ℕ) (hn : 0<n) (side : ℕ → ZMod 2) (label : ℕ → ZMod 3)
    (flip : ∀ i<n, side (i+1)=side i+1) (turn : ∀ i<n, label (i+1)=label i+1)
    (clS : side n=side 0) (clC : label n=label 0) : 6∣n ∧ 6≤n := by
  have iterate {k : ℕ} (w : ℕ → ZMod k) (h : ∀ i<n, w (i+1)=w i+1) :
      ∀ i≤n, w i=w 0+i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => intro hi; rw [h i (by omega),ih (by omega),Nat.cast_add_one,add_assoc]
  have e2 := iterate side flip n le_rfl
  have e3 := iterate label turn n le_rfl
  rw [clS,eq_comm,add_eq_left] at e2
  rw [clC,eq_comm,add_eq_left] at e3
  have d2 := (ZMod.natCast_eq_zero_iff n 2).1 e2
  have d3 := (ZMod.natCast_eq_zero_iff n 3).1 e3
  omega

end Toroidal.Rays
