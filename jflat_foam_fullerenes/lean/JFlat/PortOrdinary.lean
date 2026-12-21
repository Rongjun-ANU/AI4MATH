/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.PortClosed

/-! Pass from local gluing and homogeneous closed evaluations to the actual
ordinary state spaces. No input about chain products or homology is needed. -/
namespace JFlat.Disk.Transfer

noncomputable section
open Matrix Module Polynomial
open scoped Classical
variable {X K : Type} [Field K] [Fintype X] {p : X → Ports} {r : Roots K}
    {j : Fin 4} {A B C : Boundary} {n m l : ℕ}
    {U : ClosedFamily p r j A} {V : ClosedFamily p r (j+1) B}
    {W : ClosedFamily p r (j+1+1) C}

/-- Each selected image is represented by a homogeneous target label.
The value identity is on integral representatives at one, before the
ordinary radical quotient. -/
structure Move (S : Selection U n) (V : ClosedFamily p r (j+1) B) (D : Saddle A B) where
  image : Fin n → V.Label
  represents : ∀ i, V.rep (image i) = D.onFree (S.sample i)
  degree : ∀ i, V.degree (image i) = S.basis.degree i + stepDegree j
  formula : ∀ i, V.value (image i) = flow p r j (U.value (S.pick i))

namespace Move
variable {S : Selection U n} {D : Saddle A B} (H : Move S V D) (T : Selection V m)

def arrow : Arrow S.basis T.basis where
  paired := V.unitTable T.pick H.image
  grades := (V.read_table T.pick H.image H.degree).1
  image i k := by
    have h := V.unit (T.pick i) (H.image k)
    rw [H.formula] at h
    exact h

theorem polynomial_image :
    T.integralGram * (H.arrow T).integral = V.table T.pick H.image :=
  (T.basis.sat.solve_polynomial (H.arrow T).grades).trans
    (V.read_table T.pick _ H.degree).2

theorem images : D.Images S.sample T.sample (H.arrow T).pairedZero := by
  have h : (H.arrow T).pairedZero = (V.table T.pick H.image).map (eval 0) :=
    V.read_zero T.pick _ H.degree
  rw [h]
  intro i k
  rw [← H.represents]
  exact V.ordinary _ _

theorem recover :
    D.induced.comp (A.sample S.sample) =
      (B.sample T.sample).comp (H.arrow T).zero.mulVecLin :=
  D.recover (B.tait_bound T.pullback) T.gram T.basis.sat.full (H.images T)
    (T.basis.sat.solve_zero (H.arrow T).grades)

theorem rank :
    finrank F (LinearMap.range D.induced) = (H.arrow T).pairedZero.rank :=
  (transported_rank S.complete.1.2 T.complete.1 (H.recover T)).trans (H.arrow T).ranks.2

variable {E : Saddle B C} (I : Move T W E) (R : Selection W l)

include H I R in
theorem chain : E.induced.comp D.induced = 0 := by
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := S.complete.1.2 x
  have h := (Arrow.at_corner (H.arrow T) (I.arrow R)).2.2.2.1
  have e := congrArg (fun f => E.induced.comp f) (H.recover T)
  simp only [← LinearMap.comp_assoc,I.recover R] at e
  simp only [LinearMap.comp_assoc,← mulVecLin_mul,h,mulVecLin_zero,LinearMap.comp_zero] at e
  exact LinearMap.congr_fun e y

theorem state_corner :
    StateCorner D.induced E.induced m (H.arrow T).pairedZero.rank (I.arrow R).pairedZero.rank
      (m - (H.arrow T).pairedZero.rank - (I.arrow R).pairedZero.rank) := by
  let := (B.tait_bound T.pullback).1
  have z := H.chain T I R
  exact ⟨T.complete.2.2,H.rank T,I.rank R,z,by
    rw [quotient_formula z,T.complete.2.2,H.rank T,I.rank R]⟩

end Move
end

end JFlat.Disk.Transfer
