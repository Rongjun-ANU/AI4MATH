/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.SpatialColors
import JFlat.FlatCells
import JFlat.RegularLocus

/-! Pathwise PL realization in three-space. The domain is the union
of the closed cells in radial coordinates, before applying the linear
map to XYZ. No routing or ambient drawing is assumed. -/
namespace JFlat.Disk.Spherical
noncomputable section
open Set Topology

namespace Radial.Spatial
variable {a : Rays.Table} {ts : Web} {d : Grid} {s : Soup}

def domain (a : Rays.Table) (d : Grid) := ⋃ i : Page d, Closed a (face i)

theorem domain_compact (a : Rays.Table) (d : Grid) : IsCompact (domain a d) :=
  isCompact_iUnion fun i => compact a (face i)

theorem restricted (H : Spatial a ts d s) : InjOn (Rays.collapse a) (domain a d) := by
  apply (Rays.faithful H.rays).mono
  exact iUnion_subset fun i => closed_in_cone (H.grid.shape _ i.property)

def surface (H : Spatial a ts d s) : PL.Surface :=
  letI : CompactSpace (domain a d) := isCompact_iff_compactSpace.mp (domain_compact a d)
  { Dom := domain a d
    pt := fun x => Rays.collapse a x.val
    cont := (Rays.continuous_collapse a).comp continuous_subtype_val
    inj := fun x y e => Subtype.ext (H.restricted x.property y.property e) }

theorem image (H : Spatial a ts d s) : range H.surface.pt = carrier a d := by
  change range (Rays.collapse a ∘ ((↑) : domain a d → Rays.Coeff)) = _
  rw [range_comp,Subtype.range_val,domain,image_iUnion]
  rfl

theorem finite_union {ι : Type} [Finite ι] {P : ι → Set PL.Space}
    (h : ∀ i, PL.Polyhedral (P i)) : PL.Polyhedral (⋃ i, P i) := by
  classical
  have step (t : Set ι) (f : t.Finite) : PL.Polyhedral (⋃ i ∈ t, P i) := by
    induction t, f using Set.Finite.induction_on with
    | empty => simpa using PL.Polyhedral.empty
    | @insert i t _ _ ih =>
      rw [biUnion_insert]
      exact .join (h i) ih
  simpa using step univ (finite_univ : (univ : Set ι).Finite)

theorem polyhedral (H : Spatial a ts d s) : PL.Polyhedral (carrier a d) :=
  finite_union fun i => Affine.flat H.rays (H.grid.shape _ i.property)

theorem embedded (H : Spatial a ts d s) :
    IsClosedEmbedding H.surface.pt ∧ H.surface.flat ∧ range H.surface.pt = carrier a d :=
  ⟨H.surface.embedded,by rw [PL.Surface.flat,H.image]; exact H.polyhedral,H.image⟩

end Radial.Spatial

open Radial
variable {w : Web} {p : Path} {b : Bool}

/-- Every generated marked path has a concrete PL realization, a
complement for each move and a geometric coloring classification. -/
theorem marked_spatial_atlas (hw : (w,b) ∈ marked) (hp : p ∈ paths w b) :
    ∃ (A : Atlas w p) (h : A.Placed),
      IsClosedEmbedding h.spatial.surface.pt ∧ h.spatial.surface.flat ∧
      range h.spatial.surface.pt = carrier A.table A.grid ∧
      regular A.table A.grid = range h.spatial.surface.pt \ singular A.table A.grid ∧
      (∀ l ∈ A.globe.floors, Nonempty (Chart A.globe.net l)) ∧
      Nonempty (Facet w p ≃ Atlas.Placed.Objects A) ∧
      ∀ c ∈ (enumerate w).toList,
        Nonempty ({f // h.Admissible c f} ≃ {f // Agrees w p c f}) := by
  obtain ⟨A,h⟩ := marked_placement hw hp
  obtain ⟨u,v,k⟩ := h.spatial.embedded
  exact ⟨A,h,u,v,k,by rw [k]; exact h.spatial.complement,
    A.charts,⟨h.facets⟩,fun _ hc => ⟨h.colorEquiv hc⟩⟩

end
end JFlat.Disk.Spherical
