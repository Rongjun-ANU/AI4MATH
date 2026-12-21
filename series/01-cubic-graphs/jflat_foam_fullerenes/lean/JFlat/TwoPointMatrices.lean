/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.FiniteTests
import JFlat.CellularResults

/-! Finite families of actual incoming foams at W4. Both points give
the same matrix, including for repeated entries, and one square minor
attains the bound simultaneously at both points. -/
namespace JFlat.Disk.MarkedInput
noncomputable section
open Spherical.Fixed Spherical.Fixed.Ordinary Points W4Index
variable {t u v : Frame} (p : wFrames = some (t,u,v))

abbrev IncomingAt (d : ℤ) :=
  {X : Cellular.Foam (w_geometry p) (w_geometry p).x // X.body.degree = d}

variable {I J : Type} (a : J → IncomingAt p (-1)) (b : I → IncomingAt p 1)

def binaryMatrix : Matrix I J F :=
  Matrix.of fun i j => ((a j).val.sheet (b i).val (Exhaust.all_eight (w_corners p).x.marked)).ordinary

def fieldMatrix (z : Point) : Matrix I J K :=
  let G := w_geometry p
  let m := (w_corners p).x.marked
  let C := (Cellular.sources G).family G.x m
  Matrix.of fun i j =>
    dotProduct (Expansion.observe C z ((a j).val.forget m)) (Expansion.observe C z ((b i).val.forget m))

theorem entrywise (h : WPoints p) (z : Point) (hz : z = x ∨ z = y) :
    fieldMatrix p a b z = (binaryMatrix p a b).map bits := by
  ext i j : 1
  exact h (a j).val (b i).val (by rw [(a j).property,(b i).property]; decide) z hz

def MatrixAgreement [Fintype I] [Fintype J] :=
  fieldMatrix p a b x = (binaryMatrix p a b).map bits ∧
  fieldMatrix p a b x = fieldMatrix p a b y ∧
  (fieldMatrix p a b x).rank = (binaryMatrix p a b).rank ∧
  (fieldMatrix p a b y).rank = (binaryMatrix p a b).rank

theorem agreement [Fintype I] [Fintype J] (h : WPoints p) : MatrixAgreement p a b := by
  have l := entrywise p a b h x (.inl rfl)
  have r := entrywise p a b h y (.inr rfl)
  exact ⟨l,l.trans r.symm,by rw [l,Samples.extend],by rw [r,Samples.extend]⟩

def Sharp :=
  (∀ m n : ℕ, ∀ (s : Fin n → IncomingAt p (-1)) (r : Fin m → IncomingAt p 1),
    MatrixAgreement p s r ∧ (binaryMatrix p s r).rank ≤ 19) ∧
  ∃ (s : Fin 19 → IncomingAt p (-1)) (r : Fin 19 → IncomingAt p 1),
    MatrixAgreement p s r ∧ (binaryMatrix p s r).rank = 19

theorem two_point_rank (H : Cellular.Formula (w_geometry p)) : Sharp p := by
  let A := Cellular.grading (w_realized p) (w_corners p) (Interface.w4 p).1 H
  have e : Module.finrank F (A.x.piece (-1)) = 19 := (ordinary_w4 p H).1
  let _ := FiniteDimensional.of_finrank_pos (e.symm ▸ (by decide : 0 < 19) :
    0 < Module.finrank F (A.x.piece (-1)))
  have h := ordinary_points p H.x
  constructor
  · intro m n s r
    refine ⟨agreement p s r h,?_⟩
    exact (A.x.rank_bound (-1) (I:=Fin m) (J:=Fin n) s r).trans e.le
  · obtain ⟨s,r,t⟩ := A.x.sample_rank (-1) 19 e
    exact ⟨s,r,agreement p s r h,t⟩

end
end JFlat.Disk.MarkedInput
