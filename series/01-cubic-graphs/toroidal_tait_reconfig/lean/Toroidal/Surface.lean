import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

namespace Toroidal.Surface

/-- The intersection algebra used by the manuscript. The pairing on actual
surface homology has these properties. Orthogonality is a separate input. -/
structure Pairing (H : Type*) [AddCommGroup H] where
  form : H → H → ZMod 2
  addL : ∀ x y z, form (x+y) z = form x z + form y z
  addR : ∀ x y z, form x (y+z) = form x y + form x z
  alt : ∀ x, form x x = 0

namespace Pairing
variable {H : Type*} [AddCommGroup H] (B : Pairing H)

theorem symmetric (x y : H) : B.form x y = B.form y x := by
  have e := B.alt (x+y)
  rw [B.addL,B.addR,B.addR,B.alt,B.alt,zero_add,add_zero] at e
  generalize B.form x y = u at *
  generalize B.form y x = v at *
  revert e; decide +revert

theorem pair_independent (x y : H) :
    B.form x y = B.form x (x+y) ∧ B.form x y = B.form y (x+y) := by
  rw [B.addR,B.addR,B.alt,B.alt,zero_add,add_zero,B.symmetric y x]
  exact ⟨rfl,rfl⟩

theorem switch_invariant (x y c : H) (disjoint : B.form (x+y) c = 0) :
    B.form (x+c) (y+c) = B.form x y := by
  rw [B.addL] at disjoint
  rw [B.addL,B.addR,B.addR,B.alt,add_zero,B.symmetric c y,add_assoc,disjoint,add_zero]
end Pairing

/-- On the oriented boundary of the disk around a shared matching edge,
the two strands cross exactly when the endpoint orders agree. -/
theorem disk_crossing (u v : Bool) :
    (if u=v then (1:ZMod 2) else 0) =
    1+(if u then 1 else 0)+(if v then 1 else 0) := by cases u <;> cases v <;> decide

/-- Summation over an arbitrary finite matching using its endpoint
parameterization. The formula simultaneously gives the difference between two
choices of vertex signs after the constant term is cancelled modulo two. -/
theorem signature {E : Type*} [Fintype E] (u v : E → Bool) :
    (∑ i, if u i=v i then (1:ZMod 2) else 0) =
      Fintype.card E + (∑ i, if u i then 1 else 0) + (∑ i, if v i then 1 else 0) := by
  rw [Finset.sum_congr rfl (fun i _ => disk_crossing (u i) (v i))]
  simp only [Finset.sum_add_distrib]
  simp

/-- Boundary/Euler argument with the connected components of the complement
indexed by C and the boundary walks by F. Genus and boundary counts represent
actual integers. The argument forces every complement type to be a disk and
every walk to have length six. -/
theorem euler_rigidity {C F : Type*} [Fintype C] [Fintype F] (m : ℤ)
    (genus boundary : C → ℤ) (len : F → ℤ)
    (g0 : ∀ c, 0 ≤ genus c) (nonemptyB : ∀ c, 1 ≤ boundary c) (six : ∀ f, 6 ≤ len f)
    (euler : ∑ c, (2-2*genus c-boundary c) = m)
    (count : ∑ c, boundary c = Fintype.card F) (edges : ∑ f, len f=6*m) :
    (Fintype.card F : ℤ) = m ∧ (∀ c, genus c=0 ∧ boundary c=1) ∧ (∀ f, len f=6) := by
  classical
  have term (c) : 2-2*genus c-boundary c ≤ boundary c := by linarith [g0 c,nonemptyB c]
  have lower := Finset.sum_le_sum (s := Finset.univ) (fun c _ => term c)
  rw [euler,count] at lower
  have upper := Finset.sum_le_sum (s := Finset.univ) (fun f _ => six f)
  rw [edges] at upper
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at upper
  have fm : (Fintype.card F:ℤ)=m := by linarith
  refine ⟨fm,?_,?_⟩
  · intro c
    have eq : ∑ i, (2-2*genus i-boundary i) = ∑ i, boundary i := by rw [euler,count,fm]
    have h := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun i _ => term i)).1 eq c (Finset.mem_univ _)
    constructor <;> linarith [g0 c,nonemptyB c]
  · intro f
    have eq : ∑ _ : F, (6:ℤ) = ∑ i, len i := by simp [edges,fm,mul_comm]
    exact ((Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun i _ => six i)).1 eq f (Finset.mem_univ _)).symm

/-- Final determinant step for the homology map of a covering. -/
theorem transfer_det {m p q r s u v w t : ℤ} (hm : 0 < m)
    (cover : |u*t-v*w| = m) (a11 : u*p+v*r=m) (a12 : u*q+v*s=0)
    (a21 : w*p+t*r=0) (a22 : w*q+t*s=m) : |p*s-q*r|=m := by
  have eq : (u*t-v*w)*(p*s-q*r)=m*m := calc
    _ = (u*p+v*r)*(w*q+t*s)-(u*q+v*s)*(w*p+t*r) := by ring
    _ = _ := by rw [a11,a12,a21,a22]; ring
  have h := congrArg abs eq
  rw [abs_mul,abs_mul,cover,abs_of_pos hm] at h
  exact mul_left_cancel₀ hm.ne' h

end Toroidal.Surface
