/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.CutMatrices
import JFlat.CutOutcome
import JFlat.StripSquare

/-! Proposition 5.1, C30#2 at zero-based edge 14. The input consists
of surface lemmas, the orientation of the four lifts, and the raw KR
law on closed stacks. No dimension or spanning assumption is made. -/
namespace JFlat.Disk.MarkedInput.CutTests
noncomputable section
open Spherical.Fixed Spherical.Fixed.Ordinary Spherical.Fixed.Ordinary.Sewn
open Unbounded Unbounded.Shell Unbounded.Shell.Joint Unbounded.Shell.Joint.Tables
open Standard Standard.Slab Standard.Slab.WebObject
open Cellular.Intrinsic JFlat.Boundary.Restriction
variable {t : Frame} {G : Geometry t.input} {l : Corners t.input}

theorem Site.coordinates {w : Web} {b : Bool} {V : View w} {m : (w,b) ∈ Disk.marked}
    (S : Site V m) (r : Site.Realizes (V:=V) (b:=b)) (u : Word) (hu : u ∈ decorated w b) :
    ∃ x : S.Tests, ∀ c ∈ (enumerate w).toList, ∀ {K : Type} [Field K] (s : Specialization K),
      Cut.genericCoordinate S.drawing w c s x = s.coordinate u.path c u.dots := by
  obtain ⟨A,h⟩ := r u hu
  exact ⟨S.cut A,fun c hc _ _ s => (Cut.on_half S.drawing _ _ s A).trans (h.value c hc s)⟩

variable (p : cFrame = some t)

def markedSites : Sites (c_geometry p) (c_corners p) :=
  ⟨site (c_corners p).x (c_rows p).x (by decide) (c_drawings p).x,
   site (c_corners p).y (c_rows p).y (by decide) (c_drawings p).y,
   site (c_corners p).z (c_rows p).z (by decide) (c_drawings p).z,
   site (c_corners p).w (c_rows p).w (by decide) (c_drawings p).w⟩

def ClosedInput := AtCorners (c_geometry p) (start chosen.extend) (c_corners p) External

theorem physical : AtCorners (c_geometry p) (start chosen.extend) (c_corners p) Physical :=
  all_pairs (c_realized p) (c_corners p)
    (film_views _ (c_realized p) (c_drawings p))
    (film_cuts _ (c_realized p) (c_corners p) (c_drawings p))

theorem kr (h : ClosedInput p) : KR (c_geometry p) chosen.extend (c_corners p) :=
  standard_input (physical p) h

def theory (h : ClosedInput p) :=
  let L := Cellular.Intrinsic.laws (c_realized p) (c_corners p) (kr p h)
  L.theory (L.c_ranks p)

def Conclusion (h : ClosedInput p) :=
  let S := markedSites p
  let P := theory p h
  ∃ (q : Square) (D : S.Maps P), c30FromRotation = some q ∧ C30Certificate q ∧
    S.ClosedValues P (Interface.c30 p) D ∧ S.Composes P D ∧ S.Bases P D cDims q ∧
    S.Dimensions P D ∧ S.Degrees P D ∧ S.Obstruction P D

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
theorem from_words (r : Sites.RealizedWords (c_geometry p)) (h : ClosedInput p) :
    Conclusion p h := by
  let S := markedSites p
  let P := theory p h
  have ok := Interface.c30 p
  obtain ⟨t',q,e,f,g⟩ := constants_c30 Scalar64.roots
  cases Option.some.inj (p.symm.trans e)
  obtain ⟨z,u,cert⟩ := c30_certificate
  cases Option.some.inj (f.symm.trans u)
  have src := (Bool.and_eq_true_iff.mp four_replay).1
  rw [p,f] at src
  have prep := (Bool.and_eq_true_iff.mp src).1
  have span := S.spans P r (c_count p) prep g cert.1
  have x := Stage.initial S.x (c_rows p).x (by decide) r.1
  have d := S.dimensions P ok span (P.c30 p)
  exact ⟨q,S.maps P ok span,f,cert,S.closed_values P ok span (c_realized p) (kr p h),
    S.composes P ok span (c_realized p) (physical p) (c_fans p) x,
    S.bases P ok span r (c_count p) prep g cert.1,d,S.degrees P ok span (P.c_profile p),
    S.obstruction P d⟩

theorem proposition_5_1 :
    ∃ (t : Frame) (p : cFrame = some t),
      c30Edges[14]? = some (7,8) ∧ t.input.mark = 15 ∧
      JFlat.corners JFlat.c30 15 = some (t.input.web,t.input.ports) ∧
      t.input.ports = #[2,14,16,17] ∧ Tables.census t.input.web = Tables.statistics ∧
      ∀ (o : Splice.Directed.Order), Splice.Atlas.Triangulation →
        Splice.Atlas.Separation o → Splice.Atlas.Cyclic o → Splice.Atlas.Collars o →
        (markedSites p).Compatible o → Sites.RealizedWords (c_geometry p) ∧
          ∀ h : ClosedInput p, Conclusion p h := by
  obtain ⟨t,p⟩ := actual_frames.1
  obtain ⟨edge,mark,web,ports,num⟩ := Tables.input p
  refine ⟨t,p,edge,mark,web,ports,num,?_⟩
  intro o ds sep cyc collars a
  have r := (markedSites p).realize ds sep cyc collars a
  exact ⟨r,from_words p r⟩

end
end JFlat.Disk.MarkedInput.CutTests
