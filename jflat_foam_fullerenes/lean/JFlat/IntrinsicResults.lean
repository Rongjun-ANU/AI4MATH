/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.IntrinsicQuotient
import JFlat.Obstruction

/-! The marked computations after quotienting individual generators.
The C30 obstruction compares with any complex of vector spaces. The
W4 branches refer to the same inclusion matrix before the quotient. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic
noncomputable section
open Set Topology MarkedInput
open Rays (XYZ)
open scoped Classical
variable {w : Web} {V : View w}

open W4Index

variable {D : Diagram} {L : Grading D}

def OppositeObstruction (D : Diagram) : Prop :=
  ∀ {X Y Z W : Type} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    [AddCommGroup Z] [Module F Z] [AddCommGroup W] [Module F W]
    (a : X →ₗ[F] Y) (b : Y →ₗ[F] Z) (c : Z →ₗ[F] W) (d : W →ₗ[F] X),
    quotientDim d a = quotientDim b c →
    ∀ (x : D.L0.State ≃ₗ[F] X) (y : D.L1.State ≃ₗ[F] Y)
      (z : D.K0.State ≃ₗ[F] Z) (w : D.K1.State ≃ₗ[F] W),
      a.comp x.toLinearMap = y.toLinearMap.comp D.a.induced →
      b.comp y.toLinearMap = z.toLinearMap.comp D.b.induced →
      c.comp z.toLinearMap = w.toLinearMap.comp D.c.induced →
      d.comp w.toLinearMap = x.toLinearMap.comp D.d.induced → False

theorem obstruction (h : CConclusion L) : OppositeObstruction D := by
  intro X Y Z W _ _ _ _ _ _ _ _ a b c d e x y z w ha hb hc hd
  let _ : FiniteDimensional F D.L0.State := Module.finite_of_finrank_pos
    (h.1.1.1.symm ▸ (by decide : 0 < cDims.a))
  let _ : FiniteDimensional F D.K0.State := Module.finite_of_finrank_pos
    (h.1.2.2.1.1.symm ▸ (by decide : 0 < cDims.c))
  rw [Disk.invariant w x y hd ha h.1.1.2.2.2.1,
    Disk.invariant y z w hb hc h.1.2.2.1.2.2.2.1] at e
  exact h.2.2 e

variable {t s e : Frame} {C : Class}

def cQuotient (p : cFrame = some t) (H : KR (c_geometry p) C (c_corners p)) (R : Moves) :=
  let P := laws (c_realized p) (c_corners p) H
  classes (c_realized p) H (P.theory (P.c_ranks p)) (Interface.c30 p) R

def wQuotient (p : wFrames = some (t,s,e)) (H : KR (w_geometry p) C (w_corners p)) (R : Moves) :=
  let P := laws (w_realized p) (w_corners p) H
  classes (w_realized p) H (P.theory (P.w_ranks p)) (Interface.w4 p).1 R

theorem c_result (p : cFrame = some t) (H : KR (c_geometry p) C (c_corners p)) (R : Moves) :
    CConclusion (cQuotient p H R).grading ∧ OppositeObstruction (cQuotient p H R).diagram := by
  let P := laws (c_realized p) (c_corners p) H
  let B := P.theory (P.c_ranks p)
  have h := (cQuotient p H R).presents.c30 (B.c30 p) (B.c_profile p)
  exact ⟨h,obstruction h⟩

def Cases (p : wFrames = some (t,s,e)) (H : KR (w_geometry p) C (w_corners p)) (R : Moves) :=
  let P := laws (w_realized p) (w_corners p) H
  let B := P.theory (P.w_ranks p)
  let M := B.raw (B.x_rank p) (w_rows p).1
  let Q := wQuotient p H R
  WConclusion Q.grading ∧
    ((M.det = 1 ∧ Q.diagram.Ordinary wSmall wRanks wHom ∧ Q.grading.ProfileAt wProfile) ∨
     ((∃ V, Integral.Replaced M V first) ∧ Q.diagram.Ordinary wDims wGeneric acyclic))

theorem w_result (p : wFrames = some (t,s,e)) (H : KR (w_geometry p) C (w_corners p))
    (R : Moves) : Cases p H R := by
  let P := laws (w_realized p) (w_corners p) H
  let B := P.theory (P.w_ranks p)
  let q := (wQuotient p H R).presents
  obtain ⟨d,h,⟨u,y,z⟩|⟨u,y⟩⟩ := B.w_graded p
  · exact ⟨q.w4 d h (.inl ⟨y,z⟩),.inl ⟨u,q.ordinary y,q.profile z⟩⟩
  · exact ⟨q.w4 d h (.inr y),.inr ⟨u,q.ordinary y⟩⟩

open Sewn.Film.Boundary

theorem marked_quotients :
    (∃ (t : Frame) (p : cFrame = some t),
      Drawings (c_geometry p) 1 pentagon ∧ Realized (c_geometry p) ∧
      ∀ (C : Class) (H : KR (c_geometry p) C (c_corners p)) (R : Moves),
        CConclusion (cQuotient p H R).grading ∧ OppositeObstruction (cQuotient p H R).diagram) ∧
    (∃ (t s e : Frame) (p : wFrames = some (t,s,e)),
      Notebook.Matches t.input ∧ Drawings (w_geometry p) 1 Notebook.exterior ∧
      Realized (w_geometry p) ∧
      ∀ (C : Class) (H : KR (w_geometry p) C (w_corners p)) (R : Moves), Cases p H R) := by
  obtain ⟨⟨_,p⟩,⟨_,_,_,q⟩⟩ := actual_frames
  exact ⟨⟨_,p,c_drawings p,c_realized p,fun _ => c_result p⟩,
    ⟨_,_,_,q,w_notebook q,w_drawings q,w_realized q,fun _ => w_result q⟩⟩

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic
