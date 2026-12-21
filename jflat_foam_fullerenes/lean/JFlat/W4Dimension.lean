/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.W4Obstruction
import JFlat.W4Lists

/-! The inclusion of the disk sample is an isomorphism. Its reduction
has a two-dimensional radical. This gives the ordinary dimension and
the graded homology on the very same four marked maps. -/
namespace JFlat.Disk.MarkedInput.CutTests.Oblique
noncomputable section
open Spherical.Fixed Spherical.Fixed.Ordinary Spherical.Fixed.Ordinary.Sewn
open Unbounded Unbounded.Shell Unbounded.Shell.Joint Unbounded.Shell.Joint.Tables
open Standard Standard.Slab Standard.Slab.WebObject
open Cellular.Intrinsic JFlat.Boundary.Restriction W4Index
variable {t s e : Frame}

open Matrix Family.ClosedLaw

theorem no_lift {U : Integral.Sq (Fin 180)} (det : U.det = 1) (y : Fin 180 → Integral.S) :
    ¬ ∃ v, U.col first + (Polynomial.X : Integral.S) • y =
      (Polynomial.X : Integral.S) • v := by
  rintro ⟨v,h⟩
  exact indivisible det ⟨v - y,by rw [smul_sub,← h,add_sub_cancel_right]⟩

section
variable {G : Geometry t.input} {l : Corners t.input}
    (S : Sites G l) (P : Theory G (start chosen.extend) l)
    (p : wFrames = some (t,s,e))

/-- Surjectivity of the disk inclusion also settles the integral graded
piece. The zero at the ordinary fiber alone would not suffice. -/
theorem lattice_gap (onto : Function.Surjective (P.raw (P.x_rank p) (w_rows p).1).mulVec) :
    let B := (P.x.law.fromRank (P.x_rank p)).free (size_eq (w_rows p).1)
    ∀ v, (B.tests Points.bits).Graded v (-5) → v = 0 := by
  obtain ⟨z,result,_⟩ := w4_certificate
  obtain ⟨cert,form,presented,_⟩ := P.disk_lists p result
  dsimp only
  intro v g
  obtain ⟨x,rfl⟩ := onto v
  have coord := disk_coordinates (W4Index.data p result) cert form presented x (-5) g
  rw [Slice.empty_piece (Slice.facts p result).grades coord,mulVec_zero]

def Solved (D : S.Maps P) : Prop :=
  let M := P.raw (P.x_rank p) (w_rows p).1
  let B := (P.x.law.fromRank (P.x_rank p)).free (size_eq (w_rows p).1)
  M.det = 1 ∧ Function.Bijective M.mulVec ∧
  (∀ y : Fin 180 → Integral.S, ¬ ∃ v : Fin 180 → Integral.S,
    M.col first + (Polynomial.X : Integral.S) • y = (Polynomial.X : Integral.S) • v) ∧
  (∀ v, (B.tests Points.bits).Graded v (-5) → v = 0) ∧
  (S.x.weight P.x).piece (-5) = ⊥ ∧
  Module.finrank F ((S.x.weight P.x).piece (-1)) = 19 ∧
  Dimensions S P D wSmall wRanks wHom ∧
  ProfileAt (S.x.weight P.x) D.zip D.ih #[] ∧
  ProfileAt (S.y.weight P.y) D.ih D.unzip #[-4] ∧
  ProfileAt (S.z.weight P.z) D.unzip D.saddle #[] ∧
  ProfileAt (S.w.weight P.w) D.saddle D.zip #[4]

set_option maxHeartbeats 650000 in
theorem solve (a : S.Spans P) (seams : ∀ B : Rep G.x, Nonempty (Seam.Incidence B)) :
    Solved S P p (S.maps P (Interface.w4 p).1 a) := by
  have gap := zero_piece a.x (StateDegree.ofLaw P.x.law) (-5) (no_generator S P p seams)
  have det := determinant P p gap.2
  have unit : IsUnit (P.raw (P.x_rank p) (w_rows p).1).det := by rw [det]; exact isUnit_one
  have onto := mulVec_surjective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr unit)
  obtain ⟨dim,_,_,_,_,_,alt⟩ := both S P p a
  refine ⟨det,⟨mulVec_injective_of_det_mem_nonZeroDivisors unit.mem_nonZeroDivisors,onto⟩,
    no_lift det,lattice_gap P p onto,gap.1,dim,?_⟩
  rcases alt with small|⟨⟨U,rep⟩,_⟩
  · exact small.2
  · exact (indivisible det ⟨U.col first,rep.numerator⟩).elim

end

variable (p : wFrames = some (t,s,e))

def Incidences := ∀ B : Rep (w_geometry p).x, Nonempty (Seam.Incidence B)

def ExactSample (h : ClosedInput p) :=
  let S := sites p
  let P := theory p h
  ∃ D : S.Maps P, S.ClosedValues P (Interface.w4 p).1 D ∧ S.Composes P D ∧ Solved S P p D

theorem dimension_178 (r : Sites.RealizedWords (w_geometry p)) (h : ClosedInput p)
    (seams : Incidences p) : ExactSample p h := by
  let S := sites p
  let P := theory p h
  have a := spans S P p r
  have x := Stage.initial S.x (w_rows p).1 (by decide) r.1
  exact ⟨_,S.closed_values P (Interface.w4 p).1 a (w_realized p) (kr p h),
    S.composes P (Interface.w4 p).1 a (w_realized p) (physical p) (w_fans p) x,
    solve S P p a seams⟩

theorem theorem_5_6 :
    ∃ (t s e : Frame) (p : wFrames = some (t,s,e)),
      Notebook.Matches t.input ∧ Tables.census t.input.web = Oblique.census ∧
      ∀ (o : Splice.Directed.Order), Splice.Atlas.Triangulation →
        Splice.Atlas.Separation o → Splice.Atlas.Cyclic o → Splice.Atlas.Collars o →
        (sites p).Compatible o → Sites.RealizedWords (w_geometry p) ∧
          ∀ h : ClosedInput p, Incidences p → ExactSample p h := by
  obtain ⟨t,s,e,p⟩ := actual_frames.2
  refine ⟨t,s,e,p,w_notebook p,(data p).1,?_⟩
  intro o ds sep cyc collars a
  have r := (sites p).realize ds sep cyc collars a
  exact ⟨r,dimension_178 p r⟩

end
end JFlat.Disk.MarkedInput.CutTests.Oblique
