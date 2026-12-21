/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.AwayLattice
import JFlat.W4Kernel
import JFlat.MarkedResults

/-! Intrinsic description of the sampled W4 lattice after Proposition 5.4.
Use the same free coordinates, ordinary generators and two-point bound
as in the marked theorem. No notebook identification is needed here. -/
namespace JFlat.Disk
noncomputable section
open Integral Matrix Spherical.Fixed Spherical.Fixed.Ordinary

namespace W4Index
variable {t small enlarged : Frame} {z : WResult}
  {K β V α : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {H T : Sq (Fin 180)} (D : Tests K β H)

/-- A candidate list may use arbitrary degrees and order, provided it
avoids degree -5 and has the same Gram determinant as the disk list. -/
structure Intrinsic (T : Sq (Fin 180)) : Prop where
  span : LinearMap.range T.mulVecLin = D.away (-5)
  unique : ∀ B : Sq (Fin 180),
    (∀ j, ∃ d : ℤ, d ≠ -5 ∧ D.Graded (B.col j) d) →
    (Bᵀ * H * B).det = Polynomial.X^2 →
    (∃ C : Sq (Fin 180), IsUnit C ∧ B = T * C) ∧
    LinearMap.range B.mulVecLin = LinearMap.range T.mulVecLin ∧ LinearIndependent S B.col

theorem characterize (h : Data t z) (cert : W4Certificate z) (slice : Slice.Facts t z)
    (form : rawGram t z = Tᵀ * H * T) (g : Columns D t T) (P : TwoPoint D V α) :
    Intrinsic D T := by
  have eq : LinearMap.range T.mulVecLin = D.away (-5) := by
    apply D.intrinsic (w := fun i => degree t 0 i) (p := first) g
      (by rw [h.dp]; decide) (Slice.skip slice.grades)
    exact (exhaust D h cert form g P).imp_right fun x => x.2
  refine ⟨eq,?_⟩
  intro B homogeneous disc
  have det : (Tᵀ * H * T).det = Polynomial.X^2 := by
    rw [← form]
    exact (determinants h cert).1
  apply same_lattice (H := H) (by rw [det]; exact pow_ne_zero _ Polynomial.X_ne_zero)
    (disc.trans det.symm)
  intro i
  rw [eq]
  exact Submodule.subset_span (homogeneous i)

end W4Index

namespace MarkedInput.Theory
open W4Index Family.ClosedLaw
variable {t s e : Frame} {G : Geometry t.input} {T : Testers} {h : Corners t.input}
  (P : Theory G T h)

set_option maxRecDepth 3500 in
/-- The theorem in the original marked theory, with all disk and
two-point certificates supplied by the rotation replay. -/
theorem intrinsic (trace : wFrames = some (t,s,e)) :
    Intrinsic (((P.x.law.fromRank (P.x_rank trace)).free
      (size_eq (w_rows trace).1)).tests Points.bits)
      (P.raw (P.x_rank trace) (w_rows trace).1) := by
  obtain ⟨z,result,cert⟩ := w4_certificate
  have d := data trace result
  let R := (w_rows trace).1
  let B := P.x.law.fromRank (P.x_rank trace)
  let C := B.free (size_eq R)
  let Z := P.x.law.place R (contains h.x R)
  let family := G.sources T
  let tests := Points.Data.evaluations P.x B (Points.actual trace)
    (family.includes G.x h.x.marked) (size_eq R)
  have gr : Columns (C.tests Points.bits) t (inclusion C Z) :=
    fun i => C.graded _ _ _ (weights P.x.law B R (contains h.x R) d i)
  exact characterize _ d cert (Slice.facts trace result)
    (congruence d.a (Scalar64.roots.direct_w4 trace).1 (by decide) C Z) gr tests.twoPoint

end MarkedInput.Theory
end
end JFlat.Disk
