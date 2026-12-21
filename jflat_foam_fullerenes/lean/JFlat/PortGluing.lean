/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.PortRadical
import JFlat.PortOrdinary

/-! When the local rule holds on all homogeneous representatives, the
polynomial transfer on the radical quotient acts by gluing on every class. -/
namespace JFlat.Disk.Transfer

noncomputable section
open Matrix Polynomial
variable {X K : Type} [Field K] [Fintype X] {p : X → Ports} {r : Roots K}
    {j : Fin 4} {A B C : Boundary} {n m l : ℕ}
    {U : ClosedFamily p r j A} {V : ClosedFamily p r (j+1) B}
    {W : ClosedFamily p r (j+1+1) C}

structure Gluing (U : ClosedFamily p r j A) (V : ClosedFamily p r (j+1) B)
    (D : Saddle A B) where
  glue : U.Label → V.Label
  rep : ∀ x, V.rep (glue x) = D.onFree (U.rep x)
  degree : ∀ x, V.degree (glue x) = U.degree x + stepDegree j
  formula : ∀ x, V.value (glue x) = flow p r j (U.value x)

namespace Gluing
variable {D : Saddle A B} (H : Gluing U V D) (S : Selection U n) (T : Selection V m)

def move : Move S V D where
  image := H.glue ∘ S.pick
  represents i := H.rep (S.pick i)
  degree i := H.degree (S.pick i)
  formula i := H.formula (S.pick i)

theorem unit_column (x : U.Label) :
    ((H.move S).arrow T).one * S.coeffs (fun _ : Fin 1 => x) =
      T.coeffs (fun _ : Fin 1 => H.glue x) := by
  let xs := fun _ : Fin 1 => x
  let ys := fun _ : Fin 1 => H.glue x
  let bit := includeBit r
  let M := ((H.move S).arrow T).one
  have h : T.basis.column * ((M * S.coeffs xs).map bit) =
      T.basis.column * ((T.coeffs ys).map bit) := by
    rw [Matrix.map_mul,T.recover]
    apply Matrix.ext
    intro i k
    change (T.basis.column *ᵥ (M.map bit *ᵥ ((S.coeffs xs).map bit).col k)) i = _
    rw [← Arrow.apply]
    have t : S.basis.column *ᵥ ((S.coeffs xs).map bit).col k = U.value x :=
      funext fun z => congrFun (congrFun (S.recover xs) z) k
    rw [t,← H.formula]
    rfl
  apply Matrix.ext
  intro i k
  have t : T.basis.column.mulVecLin ((M * S.coeffs xs).map bit |>.col k) =
      T.basis.column.mulVecLin ((T.coeffs ys).map bit |>.col k) :=
    funext fun z => congrFun (congrFun h z) k
  exact bit.injective (congrFun (T.basis.bijective.1.1 t) i)

theorem integral_column (x : U.Label) :
    ((H.move S).arrow T).integral *ᵥ S.vector x = T.vector (H.glue x) := by
  let xs := fun _ : Fin 1 => x
  let ys := fun _ : Fin 1 => H.glue x
  have e : ((H.move S).arrow T).integral * S.coordinates xs = T.coordinates ys := by
    unfold Arrow.integral Selection.coordinates
    rw [polynomial_mul (S.grades xs) ((H.move S).arrow T).graded,zero_add,H.unit_column]
    apply Matrix.ext
    intro i k
    simp only [polynomial,Function.comp_apply,ys,xs,H.degree,add_zero]
  exact funext fun i => congrFun (congrFun e i) 0

def induced : U.State →ₗ[F[X]] V.State :=
  T.equiv.symm.toLinearMap.comp (((H.move S).arrow T).integral.mulVecLin.comp S.equiv.toLinearMap)

theorem on_class (x : U.Label) :
    H.induced S T (U.classOf x) = V.classOf (H.glue x) := by
  apply T.equiv.injective
  simp [induced,S.equiv_class,T.equiv_class,H.integral_column]

variable {E : Saddle B C} (I : Gluing V W E) (R : Selection W l)

theorem chain : (I.induced T R).comp (H.induced S T) = 0 := by
  have h := (Arrow.at_corner ((H.move S).arrow T) ((I.move T).arrow R)).2.2.1
  apply LinearMap.ext
  intro x
  simp [induced,mulVec_mulVec,h]

end Gluing
end

end JFlat.Disk.Transfer
