import Mathlib.Algebra.Ring.Periodic
import Mathlib.Tactic

namespace Toroidal.Flux
variable {X : Type*} [AddCommGroup X] [Fintype X]

theorem shift_sum {Y : Type*} [AddCommMonoid Y] (f : X → Y) (s : X) :
    (∑ x, f (x+s)) = ∑ x, f x := Equiv.sum_comp (Equiv.addRight s) f

/-- The two increments of an integer-valued closed discrete 1-form. -/
structure Form (h v : X) where
  P : X → ℤ
  Q : X → ℤ
  closed : ∀ x, P (x+v)-P x = Q (x+h)-Q x

variable {h v : X}

def Form.shift (F : Form h v) (s : X) : Form h v where
  P x := F.P (x+s)
  Q x := F.Q (x+s)
  closed x := by simpa [add_right_comm _ s] using F.closed (x+s)

def cup (F G : Form h v) : ℤ :=
  ∑ x, (F.P x*G.Q (x+h)-F.Q x*G.P (x+v))

/-- Discrete summation by parts on a square. -/
private theorem exact_right (F : Form h v) (H : X → ℤ) :
    ∑ x, (F.P x*(H (x+h+v)-H (x+h))-F.Q x*(H (x+v+h)-H (x+v))) = 0 := by
  have first := shift_sum (fun x => F.P x*H (x+h)) v
  have second := shift_sum (fun x => F.Q x*H (x+v)) h
  simp only [add_right_comm _ v h] at first ⊢
  have localZero (x : X) :
      F.P x*H (x+h+v)-F.P (x+v)*H (x+h+v) -
      (F.Q x*H (x+h+v)-F.Q (x+h)*H (x+h+v))=0 := by
    linear_combination -(H (x+h+v))*(F.closed x)
  have sumZero := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => localZero x)
  simp only [mul_sub,Finset.sum_sub_distrib,Finset.sum_const_zero] at sumZero ⊢
  linarith

private theorem cup_translate (F G : Form h v) (s : X) (H : X → ℤ)
    (dP : ∀ x, G.P (x+s)-G.P x=H (x+h)-H x)
    (dQ : ∀ x, G.Q (x+s)-G.Q x=H (x+v)-H x) : cup F (G.shift s)=cup F G := by
  apply sub_eq_zero.mp
  rw [cup,cup,← Finset.sum_sub_distrib,← exact_right F H]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Form.shift]
  linear_combination (F.P x)*dQ (x+h) - (F.Q x)*dP (x+v)

theorem cup_invariant (gen : ∀ x : X, ∃ i j : ℤ, x=i • h+j • v)
    (F G : Form h v) (s : X) : cup F (G.shift s) = cup F G := by
  let C := fun t => cup F (G.shift t)
  have first : Function.Periodic C h := by
    intro t
    have e := cup_translate F (G.shift t) h (G.shift t).P (fun _ => rfl)
      (fun x => ((G.shift t).closed x).symm)
    simpa [C,cup,Form.shift,add_assoc,add_comm h t] using e
  have second : Function.Periodic C v := by
    intro t
    have e := cup_translate F (G.shift t) v (G.shift t).Q ((G.shift t).closed) (fun _ => rfl)
    simpa [C,cup,Form.shift,add_assoc,add_comm v t] using e
  obtain ⟨i,j,rfl⟩ := gen s
  have e := ((first.zsmul i).add_period (second.zsmul j)) 0
  simpa [C,cup,Form.shift] using e

/-- Averaging over translations identifies the integral cup product with the
determinant of the two global increments. -/
theorem cup_average (gen : ∀ x : X, ∃ i j : ℤ, x=i • h+j • v) (F G : Form h v) :
    (Fintype.card X : ℤ)*cup F G =
      (∑ x, F.P x)*(∑ x, G.Q x)-(∑ x, F.Q x)*(∑ x, G.P x) := by
  have eq : (∑ s, cup F (G.shift s)) = (Fintype.card X : ℤ)*cup F G := by
    simp [cup_invariant gen]
  rw [← eq]
  unfold cup
  rw [Finset.sum_comm]
  simp only [Form.shift,Finset.sum_sub_distrib,← Finset.mul_sum]
  have tr (f : X → ℤ) (z : X) : (∑ s, f (z+s))=∑ s, f s := by
    simpa only [add_comm z] using shift_sum f z
  simp_rw [tr]
  rw [Finset.sum_mul,Finset.sum_mul]

end Toroidal.Flux
