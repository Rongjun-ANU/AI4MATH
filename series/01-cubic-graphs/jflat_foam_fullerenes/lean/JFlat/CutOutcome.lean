/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.CutSquare

/-! The four middle maps with their degrees, kernel quotients, and
obstruction to a commuting isomorphism with equal opposite homology. -/
namespace JFlat.Disk.MarkedInput.CutTests
noncomputable section
open Spherical.Fixed Spherical.Fixed.Ordinary Spherical.Fixed.Ordinary.Sewn
open Unbounded Unbounded.Shell Unbounded.Shell.Joint Unbounded.Shell.Joint.Tables
open Standard Standard.Slab Standard.Slab.WebObject
open Cellular.Intrinsic JFlat.Boundary.Restriction
variable {t : Frame} {G : Geometry t.input} {l : Corners t.input}

namespace Sites
variable (S : Sites G l) (P : Theory G (start chosen.extend) l)
  (ok : Interface.allFour t = true)

def Dimensions (D : S.Maps P) :=
  StateCorner D.zip D.ih 132 54 78 0 ∧
  StateCorner D.ih D.unzip 222 78 142 2 ∧
  StateCorner D.unzip D.saddle 204 142 58 4 ∧
  StateCorner D.saddle D.zip 114 58 54 2

def Degrees (D : S.Maps P) :=
  Shifts (S.x.weight P.x) (S.y.weight P.y) D.ih 1 ∧
  Shifts (S.y.weight P.y) (S.z.weight P.z) D.unzip 1 ∧
  Shifts (S.z.weight P.z) (S.w.weight P.w) D.saddle 2 ∧
  Shifts (S.w.weight P.w) (S.x.weight P.x) D.zip 1 ∧
  ProfileAt (S.x.weight P.x) D.zip D.ih #[] ∧
  ProfileAt (S.y.weight P.y) D.ih D.unzip #[3,4] ∧
  ProfileAt (S.z.weight P.z) D.unzip D.saddle #[-2,-1,0,1] ∧
  ProfileAt (S.w.weight P.w) D.saddle D.zip #[-4,-3]

theorem dimensions (h : S.Spans P) (a : (P.diagram ok).Ordinary cDims cRanks cHom) :
    S.Dimensions P (S.maps P ok h) :=
  ⟨corner h.w h.x h.y _ _ a.1,corner h.x h.y h.z _ _ a.2.1,
    corner h.y h.z h.w _ _ a.2.2.1,corner h.z h.w h.x _ _ a.2.2.2⟩

theorem degrees (h : S.Spans P) (a : (P.grading ok).ProfileAt cProfile) :
    S.Degrees P (S.maps P ok h) :=
  ⟨shifts h.x h.y (P.grading ok).ih,shifts h.y h.z (P.grading ok).unzip,
    shifts h.z h.w (P.grading ok).saddle,shifts h.w h.x (P.grading ok).zip,
    profile h.w h.x h.y _ _ a.1,profile h.x h.y h.z _ _ a.2.1,
    profile h.y h.z h.w _ _ a.2.2.1,profile h.z h.w h.x _ _ a.2.2.2⟩

def Obstruction (D : S.Maps P) : Prop :=
  ∀ {X Y Z W : Type} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    [AddCommGroup Z] [Module F Z] [AddCommGroup W] [Module F W]
    (a : X →ₗ[F] Y) (b : Y →ₗ[F] Z) (c : Z →ₗ[F] W) (d : W →ₗ[F] X),
    quotientDim d a = quotientDim b c →
    ∀ (x : (S.x.space P.x).State ≃ₗ[F] X) (y : (S.y.space P.y).State ≃ₗ[F] Y)
      (z : (S.z.space P.z).State ≃ₗ[F] Z) (w : (S.w.space P.w).State ≃ₗ[F] W),
      a.comp x.toLinearMap = y.toLinearMap.comp D.ih →
      b.comp y.toLinearMap = z.toLinearMap.comp D.unzip →
      c.comp z.toLinearMap = w.toLinearMap.comp D.saddle →
      d.comp w.toLinearMap = x.toLinearMap.comp D.zip → False

theorem obstruction {D : S.Maps P} (h : S.Dimensions P D) : S.Obstruction P D := by
  intro X Y Z W _ _ _ _ _ _ _ _ a b c d e x y z w ha hb hc hd
  let _ : FiniteDimensional F (S.x.space P.x).State := Module.finite_of_finrank_pos
    (h.1.1.symm ▸ (by decide : 0 < 132))
  let _ : FiniteDimensional F (S.z.space P.z).State := Module.finite_of_finrank_pos
    (h.2.2.1.1.symm ▸ (by decide : 0 < 204))
  rw [Disk.invariant w x y hd ha h.1.2.2.2.1,Disk.invariant y z w hb hc h.2.2.1.2.2.2.1,
    h.1.2.2.2.2,h.2.2.1.2.2.2.2] at e
  contradiction

end Sites

end
end JFlat.Disk.MarkedInput.CutTests
