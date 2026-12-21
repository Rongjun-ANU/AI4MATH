/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Realization

namespace JFlat.Disk
noncomputable section
open Module

variable {S V : Type} [CommRing S] [AddCommGroup V] [Module S V]
    {n : ℕ} {A : Boundary} (e : S →+* F) (b : Basis (Fin n) S V)
    (B : V →ₗ[S] V →ₗ[S] S)

/-- Specialize a free bilinear form. Rows are tests, columns are inputs.
This uses no choice of homogeneous basis or nondegeneracy after reduction. -/
theorem form_expansion (x y : V) :
    e (B x y) = dotProduct (fun i => e (b.repr y i))
      ((Matrix.of fun i j => e (B (b j) (b i))).mulVec (fun j => e (b.repr x j))) := by
  have expand (f : V →ₗ[S] S) (v : V) :
      e (f v) = ∑ i, e (b.repr v i) * e (f (b i)) := by
    conv_lhs => rw [← b.sum_repr v]
    simp only [map_sum,map_smul,smul_eq_mul,map_mul]
  rw [expand (B x) y]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (e (b.repr y i) * ·)
  calc
    e (B x (b i)) = ∑ j, e (b.repr x j) * e (B (b j) (b i)) := expand (B.flip (b i)) x
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      exact mul_comm _ _

/-- It suffices to lift each incoming foam to the free one-variable
module and specialize its closed values. Surjectivity on the reduced
coordinates is unnecessary. -/
theorem reduce_form (p : A.Foam → V)
    (closed : ∀ x y, A.closed x y = e (B (p x) (p y))) :
    A.Pullback (Matrix.of fun i j => e (B (b j) (b i))) := by
  refine ⟨fun x i => e (b.repr (p x) i),?_⟩
  intro x y
  rw [closed,form_expansion e b B]

include b in
theorem free_reduction (p : A.Foam → V)
    (closed : ∀ x y, A.closed x y = e (B (p x) (p y))) : Reduced A n :=
  ⟨_,reduce_form e b B p closed⟩

/-- If the integral W4 sample is already a basis, specialize that basis
directly. Each ordinary sum is allowed its own lift into the integral
module. The lift need not descend to the radical quotient. -/
theorem integral_raw {r t u : Frame} {z : WResult}
    (trace : wFrames = some (r,t,u)) (result : w4FromRotation = some z)
    (basis : Basis (Fin 180) S V) (p : A.Free → V)
    (closed : ∀ x y, A.testing y (A.classOf x) = e (B (p x) (p y)))
    (X : Character A) (xs : Fin 180 → A.Free)
    (lifts : ∀ i, p (xs i) = basis i)
    (obs : ∀ i, X.represents (xs i) (r.v 0 i.val)) :
    A.Pullback (decode 180 180 z.base[0]!) := by
  have v := (Bool.and_eq_true_iff.mp four_replay).2
  rw [trace,result] at v
  simp only [wPass,Bool.and_eq_true] at v
  have gram := block_read (xs:=r.values[0]!) (ys:=r.values[0]!) X obs obs v.1.1.1.1.1.1
  have eq : decode 180 180 z.base[0]! = Matrix.of fun i j => e (B (basis j) (basis i)) := by
    ext i j
    rw [← gram i j, closed,lifts,lifts]
    rfl
  rw [eq]
  apply reduce_form e basis B (p ∘ A.gen)
  intro x y
  rw [← A.testing_single,closed]
  rfl

end
end JFlat.Disk
