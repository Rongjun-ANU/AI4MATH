/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.DiskNeighborhood
import JFlat.RegisteredDisk

/-! The projected part of every selected body is homeomorphic to
the coefficient complex. Its added product collar has exactly the
regular locus specified by the open boundary edges. -/
namespace JFlat.Disk.Spherical.Fixed
noncomputable section
open Set Rays Radial Ordinary
namespace Common
open Crush
variable {w : Web} {a : Table} {ts : Web} {d : Grid} {s : Soup} {n : Nat}
  (H : Common w a ts d s n) (V : View w)

theorem contracted (x : H.spatial.surface.Dom) :
    squash (H.baseHeight V) ((H.slab V).pt x) = (H.belowPlane V).pt x := by
  rw [squash,low ((H.slab V).level x).2]
  change PL.atLevel (PL.xy ((H.belowPlane V).pt x))
    ((H.baseHeight V + PL.up ((H.belowPlane V).pt x)) - H.baseHeight V) = _
  rw [add_sub_cancel_left]
  rfl

theorem core : range (H.slab V).pt =
    H.sheet V ∩ {x | PL.up x ≤ H.baseHeight V} := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    have hi := ((H.slab V).level x).2
    exact ⟨(H.sheet_iff V _).mpr ⟨by linarith,_,(H.contracted V x).symm⟩,hi⟩
  · rintro ⟨k,t⟩
    obtain ⟨x,hx⟩ := ((H.sheet_iff V _).mp k).2
    have eq := (H.contracted V x).trans hx
    rw [squash,squash,low ((H.slab V).level x).2,low t] at eq
    simp only [PL.atLevel,PL.xy,PL.up,Prod.mk.injEq,sub_left_inj] at eq
    exact ⟨x,Prod.ext eq.1 (Prod.ext eq.2.1 eq.2.2)⟩

theorem core_smooth (x : H.spatial.surface.Dom) :
    (H.slab V).pt x ∈ H.planarHalf V ↔ H.spatial.surface.pt x ∈ regular a d := by
  have hs : (H.slab V).pt x ∈ H.sheet V :=
    ((H.core V).subset (mem_range_self x)).1
  change _ ∧ squash (H.baseHeight V) ((H.slab V).pt x) ∈ H.faceRegion V ↔ x ∈ H.smooth
  rw [H.contracted,and_iff_right hs,faceRegion]
  exact (H.belowPlane V).inj.mem_set_image

theorem collar_smooth (u : PL.Plane) {t : ℝ} (lo : H.baseHeight V ≤ t)
    (hi : t ≤ H.baseHeight V + 1) :
    PL.atLevel u t ∈ H.planarHalf V ↔ PL.atLevel u (H.baseHeight V + 1) ∈ H.planarHalf V := by
  have same (z : ℝ) (hl : H.baseHeight V ≤ z) (hu : z ≤ H.baseHeight V + 1) :
      PL.atLevel u z ∈ H.planarHalf V ↔ PL.atLevel u 0 ∈ H.faceRegion V := by
    have eq : squash (H.baseHeight V) (PL.atLevel u z) = PL.atLevel u 0 := by
      change PL.atLevel u (level (H.baseHeight V) z) = _
      rw [mid hl (by linarith)]
    rw [planarHalf,mem_inter_iff,mem_preimage,H.sheet_iff,eq]
    exact ⟨And.right,fun k => ⟨⟨hu,H.face_subset V k⟩,k⟩⟩
  exact (same t lo hi).trans (same _ (by linarith) le_rfl).symm

/-- At a point of the projected complex, exclude every nonincident
polygon by one open neighborhood in three-space. -/
theorem incident_neighborhood (x : H.spatial.surface.Dom) :
    ∃ U : Set XYZ, IsOpen U ∧ (H.slab V).pt x ∈ U ∧
      ∀ y : H.spatial.surface.Dom, (H.slab V).pt y ∈ U →
        ∀ i : Page d, y.val ∈ Radial.Closed a (face i) → x.val ∈ Radial.Closed a (face i) := by
  obtain ⟨N,op,atx,sub⟩ := VertexLink.isolated a d x.val
  let closed : Set H.spatial.surface.Dom := {y | y.val ∉ N}
  have cl : IsClosed closed := op.isClosed_compl.preimage continuous_subtype_val
  have out := (H.slab V).embedded.isClosedMap _ cl
  refine ⟨_,out.isOpen_compl,?_,?_⟩
  · rintro ⟨y,hy,e⟩
    have eq := (H.slab V).inj e
    exact hy (eq.symm ▸ atx)
  intro y hy
  have y_mem : y.val ∈ N := by
    by_contra h
    exact hy ⟨y,h,rfl⟩
  exact sub _ y_mem

end Common

namespace Supported
open Radial.VertexLink
variable {w : Web} {b : Bool} {e : Expression} (P : Supported w b e)
  (V : View w) (u : Index e)

theorem projected_links (z : XYZ) (hz : z ∈ (P.exhibit V u).support)
    (core : PL.up z ≤ (P.exhibit V u).height) :
    let H := (P.alignment u).common
    ∃ x : H.spatial.surface.Dom, (H.slab V).pt x = z ∧
      (z ∈ (P.exhibit V u).regular ↔ H.spatial.surface.pt x ∈ regular (coords (P.atlas u)) (P.atlas u).grid) ∧
      (VertexLink.Face (coords (P.atlas u)) (P.atlas u).grid x.val ∨
       VertexLink.Side (coords (P.atlas u)) (P.atlas u).grid (Fixed.top (P.atlas u)) x.val ∨
       VertexLink.Center (coords (P.atlas u)) (P.atlas u).grid (Fixed.top (P.atlas u)) x.val) ∧
      ∃ U : Set XYZ, IsOpen U ∧ z ∈ U ∧
        ∀ y : H.spatial.surface.Dom, (H.slab V).pt y ∈ U →
          ∀ i : Page (P.atlas u).grid, y.val ∈ Radial.Closed (coords (P.atlas u)) (face i) →
            x.val ∈ Radial.Closed (coords (P.atlas u)) (face i) := by
  let H := (P.alignment u).common
  obtain ⟨x,rfl⟩ := (H.core V).symm.subset (show z ∈ H.sheet V ∩ {z | PL.up z ≤ H.baseHeight V}
    from ⟨hz,core⟩)
  exact ⟨x,rfl,H.core_smooth V x,VertexLink.point H.spatial
    (marked_stars P.marked (P.paths _ u.property) (P.atlas u)) x.property,
    H.incident_neighborhood V x⟩

theorem collar_links {z : ℝ} (a : PL.Plane)
    (lo : (P.exhibit V u).height ≤ z) (hi : z ≤ (P.exhibit V u).height + 1) :
    PL.atLevel a z ∈ (P.exhibit V u).regular ↔ ∃ i ∈ edges w, rim V i a :=
  ((P.alignment u).common.collar_smooth V a lo hi).trans ((P.traced V u).top a)

end Supported
end
end JFlat.Disk.Spherical.Fixed
