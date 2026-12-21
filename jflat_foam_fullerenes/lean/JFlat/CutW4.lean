/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.CutW4Span
import JFlat.CutC30

/-! The two alternatives in Proposition 5.4 on generic-cut states.
The same marked family and the same four maps occur in both branches.
The existence of an enlarged lattice is not decided here. -/
namespace JFlat.Disk.MarkedInput.CutTests
noncomputable section
open Spherical.Fixed Spherical.Fixed.Ordinary Spherical.Fixed.Ordinary.Sewn
open Unbounded Unbounded.Shell Unbounded.Shell.Joint Unbounded.Shell.Joint.Tables
open Standard Standard.Slab Standard.Slab.WebObject
open Cellular.Intrinsic JFlat.Boundary.Restriction
variable {t : Frame}
namespace Oblique
open W4Index
variable {s e : Frame}

theorem piece_rank {A : Boundary} {U : Type} {i : U → A.Foam}
    (h : Full i) (g : StateDegree A) (d : ℤ) :
    Module.finrank F ((grading i g).piece d) = Module.finrank F (g.piece d) := by
  have eq : (g.piece d).map (equiv h).symm.toLinearMap = (grading i g).piece d := by
    ext v
    obtain ⟨x,rfl⟩ := (equiv h).symm.surjective v
    rw [Correspondence.image_iff]
    refine ⟨homogeneous h,fun m => ?_⟩
    have a := (grading i g).projection d m
    rw [projection,ite_eq_left rfl] at a
    exact (equiv h).symm.injective a ▸ g.image d x
  exact ((equiv h).symm.ofSubmodules _ _ eq).finrank_eq.symm

theorem degree_zero {A B C : Boundary} {U V W : Type}
    {i : U → A.Foam} {j : V → B.Foam} {k : W → C.Foam}
    (a : Full i) (b : Full j) (c : Full k)
    (g : StateDegree B) (f : Saddle A B) (q : Saddle B C)
    (h : ∀ v ∈ g.piece 0, q.induced v = 0 → v ∈ LinearMap.range f.induced) :
    ∀ v ∈ (grading j g).piece 0, JFlat.Boundary.Restriction.middle b c q v = 0 →
      v ∈ LinearMap.range (JFlat.Boundary.Restriction.middle a b f) := by
  intro v hv hz
  obtain ⟨x,rfl⟩ := (equiv b).symm.surjective v
  have m := (grading j g).projection 0 hv
  rw [projection,ite_eq_left rfl] at m
  have v : x ∈ g.piece 0 := (equiv b).symm.injective m ▸ g.image 0 x
  have z : q.induced x = 0 := by
    apply (equiv c).symm.injective
    rw [← JFlat.Boundary.Restriction.inverse b c,map_zero]
    exact hz
  exact (range_iff a b f x).mpr (h x v z)

section
variable {G : Geometry t.input} {l : Corners t.input}
variable (S : Sites G l) (P : Theory G (start chosen.extend) l)
    (ok : Interface.allFour t = true)

def Dimensions (D : S.Maps P) (n r h : Quad) :=
  StateCorner D.zip D.ih n.a r.d r.a h.a ∧
  StateCorner D.ih D.unzip n.b r.a r.b h.b ∧
  StateCorner D.unzip D.saddle n.c r.b r.c h.c ∧
  StateCorner D.saddle D.zip n.d r.c r.d h.d

theorem dimensions (h : S.Spans P) {n r d : Quad}
    (a : (P.diagram ok).Ordinary n r d) : Dimensions S P (S.maps P ok h) n r d :=
  ⟨corner h.w h.x h.y _ _ a.1,corner h.x h.y h.z _ _ a.2.1,
   corner h.y h.z h.w _ _ a.2.2.1,corner h.z h.w h.x _ _ a.2.2.2⟩

def Both (p : wFrames = some (t,s,e)) (D : S.Maps P) :=
  let M := P.raw (P.x_rank p) (w_rows p).1
  Module.finrank F ((S.x.weight P.x).piece (-1)) = 19 ∧
  (∀ v ∈ (S.w.weight P.w).piece 0, D.zip v = 0 → v ∈ LinearMap.range D.saddle) ∧
  Shifts (S.x.weight P.x) (S.y.weight P.y) D.ih 1 ∧
  Shifts (S.y.weight P.y) (S.z.weight P.z) D.unzip 1 ∧
  Shifts (S.z.weight P.z) (S.w.weight P.w) D.saddle 2 ∧
  Shifts (S.w.weight P.w) (S.x.weight P.x) D.zip 1 ∧
  ((M.det = 1 ∧ Dimensions S P D wSmall wRanks wHom ∧
    ProfileAt (S.x.weight P.x) D.zip D.ih #[] ∧
    ProfileAt (S.y.weight P.y) D.ih D.unzip #[-4] ∧
    ProfileAt (S.z.weight P.z) D.unzip D.saddle #[] ∧
    ProfileAt (S.w.weight P.w) D.saddle D.zip #[4]) ∨
   ((∃ V, Integral.Replaced M V first) ∧ Dimensions S P D wDims wGeneric acyclic))

set_option maxHeartbeats 800000 in
theorem both (p : wFrames = some (t,s,e)) (h : S.Spans P) :
    Both S P p (S.maps P (Interface.w4 p).1 h) := by
  let ok := (Interface.w4 p).1
  let g := P.grading ok
  obtain ⟨dim,vanish,alts⟩ := P.w_graded p
  refine ⟨(piece_rank h.x g.x (-1)).trans dim,?_,shifts h.x h.y g.ih,
    shifts h.y h.z g.unzip,shifts h.z h.w g.saddle,shifts h.w h.x g.zip,?_⟩
  · exact degree_zero h.z h.w h.x g.w (P.diagram ok).c (P.diagram ok).d vanish
  · rcases alts with ⟨det,o,a⟩|⟨rep,o⟩
    · exact .inl ⟨det,dimensions S P ok h o,profile h.w h.x h.y _ _ a.1,
        profile h.x h.y h.z _ _ a.2.1,profile h.y h.z h.w _ _ a.2.2.1,
        profile h.z h.w h.x _ _ a.2.2.2⟩
    · exact .inr ⟨rep,dimensions S P ok h o⟩

end

variable (p : wFrames = some (t,s,e))

def sites : Sites (w_geometry p) (w_corners p) := by
  have eq := (w_input p).2.2
  obtain ⟨a,m,x,y,z⟩ := t
  obtain ⟨b,n,u,v,k⟩ := e
  change a = b at eq
  subst b
  let E : Frame := ⟨a,n,u,v,k⟩
  let R := (w_rows p).2.2
  exact ⟨site (t:=E) (w_corners p).x R.x (by decide) (w_drawings p).x,
    site (t:=E) (w_corners p).y R.y (by decide) (w_drawings p).y,
    site (t:=E) (w_corners p).z R.z (by decide) (w_drawings p).z,
    site (t:=E) (w_corners p).w R.w (by decide) (w_drawings p).w⟩

def ClosedInput := AtCorners (w_geometry p) (start chosen.extend) (w_corners p) External

theorem physical : AtCorners (w_geometry p) (start chosen.extend) (w_corners p) Physical :=
  all_pairs (w_realized p) (w_corners p)
    (film_views _ (w_realized p) (w_drawings p))
    (film_cuts _ (w_realized p) (w_corners p) (w_drawings p))

theorem kr (h : ClosedInput p) : KR (w_geometry p) chosen.extend (w_corners p) :=
  standard_input (physical p) h

def theory (h : ClosedInput p) :=
  let L := Cellular.Intrinsic.laws (w_realized p) (w_corners p) (kr p h)
  L.theory (L.w_ranks p)

def Conclusion (h : ClosedInput p) :=
  let S := sites p
  let P := theory p h
  ∃ D : S.Maps P, S.ClosedValues P (Interface.w4 p).1 D ∧ S.Composes P D ∧ Both S P p D

theorem from_words (r : Sites.RealizedWords (w_geometry p)) (h : ClosedInput p) :
    Conclusion p h := by
  let S := sites p
  let P := theory p h
  have a := spans S P p r
  have x := Stage.initial S.x (w_rows p).1 (by decide) r.1
  exact ⟨_,S.closed_values P (Interface.w4 p).1 a (w_realized p) (kr p h),
    S.composes P (Interface.w4 p).1 a (w_realized p) (physical p) (w_fans p) x,both S P p a⟩

theorem proposition_5_4 :
    ∃ (t s e : Frame) (p : wFrames = some (t,s,e)),
      Notebook.Matches t.input ∧ Tables.census t.input.web = Oblique.census ∧
      ∀ (o : Splice.Directed.Order), Splice.Atlas.Triangulation →
        Splice.Atlas.Separation o → Splice.Atlas.Cyclic o → Splice.Atlas.Collars o →
        (sites p).Compatible o → Sites.RealizedWords (w_geometry p) ∧
          ∀ h : ClosedInput p, Conclusion p h := by
  obtain ⟨t,s,e,p⟩ := actual_frames.2
  refine ⟨t,s,e,p,w_notebook p,(data p).1,?_⟩
  intro o ds sep cyc collars a
  have r := (sites p).realize ds sep cyc collars a
  exact ⟨r,from_words p r⟩

end Oblique

end
end JFlat.Disk.MarkedInput.CutTests
