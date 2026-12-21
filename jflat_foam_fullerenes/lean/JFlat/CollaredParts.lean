/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.PressCylinder

/-! Regular loci of the actual reflected stack with two product
collars. A vertical segment over a seam vertex is deleted in full. -/
namespace JFlat.Disk.Spherical.Fixed
noncomputable section
open Set Topology

namespace Crush
open PL
variable {h k z : ℝ} {U : Set PL.Plane}

def twice (A : Band ∅ U h) (B : Band ∅ U k) :=
  A.straighten.stack B.straighten.reflect

theorem slice (A : Band ∅ U h) (B : Band ∅ U k) (z : ℝ) :
    (twice A B).toSurface.slice z =
      A.straighten.toSurface.slice z ∪ B.straighten.toSurface.slice (k+(h+2-z)) := by
  refine (Surface.join_slice (A.straighten.contact B.straighten.reflect) _).trans ?_
  rw [shifted]
  change _ ∪ (B.straighten.toSurface.mirror (k+1)).slice (z-(h+1)) = _
  rw [mirrored,show k+1-(z-(h+1)) = k+(h+2-z) by ring]

theorem join_plane (A : Band ∅ U h) (B : Band ∅ U k) (u : h ≤ z) (v : z ≤ h+2) :
    (twice A B).toSurface.slice z = U := by
  rw [slice]
  rcases lt_trichotomy z (h+1) with a|a|a
  · rw [new_slice A u a.le,empty_above B.straighten (by linarith),union_empty]
  · rw [new_slice A u a.le,new_slice B (by linarith) (by linarith),union_self]
  · rw [empty_above A.straighten a,new_slice B (by linarith) (by linarith),empty_union]

theorem joined (A : Band ∅ U h) (B : Band ∅ U k) (z : ℝ) :
    (twice A B).toSurface.slice z =
    A.toSurface.slice (h+level h z) ∪ B.toSurface.slice (k+(-level h z)) := by
  rcases lt_or_ge z h with l|l
  · rw [low l.le,slice,old_slice A l,empty_above B.straighten (by linarith),
      empty_above B (by linarith),show h+(z-h) = z by ring]
  rcases lt_or_ge (h+2) z with r|r
  · rw [high r.le,slice,empty_above A.straighten (by linarith),
      old_slice B (by linarith),empty_above A (by linarith),neg_sub]
  · rw [join_plane A B l r,mid l r,neg_zero,add_zero,add_zero,A.roof,B.roof,union_self]

end Crush

namespace Common
open Crush Rays Radial
variable {w : Web} {a a' : Table} {ts ts' : Web} {d d' : Grid} {s s' : Soup} {n n' : Nat}
  (H : Common w a ts d s n) (G : Common w a' ts' d' s' n') (V : View w)

def stacked := twice (H.slab V) (G.slab V)

theorem same_at (z : ℝ) :
    (H.stacked G V).toSurface.slice z =
      (H.pressed G V).slice (Crush.level (H.baseHeight V) z) := by
  rw [stacked,Crush.joined,H.pressed_slice,mirrored,zero_sub]
  exact congrArg₂ (· ∪ ·) ((H.belowPlane V).translated_slice _ _)
    ((G.belowPlane V).translated_slice _ _)

theorem contract : Collapse (range (H.stacked G V).pt) (squash (H.baseHeight V))
    (range (H.pressed G V).pt) := by
  apply full _ (isCompact_range (H.stacked G V).cont)
  ext x
  change PL.xy x ∈ (H.stacked G V).toSurface.slice (PL.up x) ↔
    PL.xy x ∈ (H.pressed G V).slice (Crush.level (H.baseHeight V) (PL.up x))
  rw [H.same_at]

def collaredRegular :=
  range (H.stacked G V).pt \ squash (H.baseHeight V) ⁻¹' H.planarSeams G V

theorem regular_eq : H.collaredRegular G V = range (H.stacked G V).pt ∩
    squash (H.baseHeight V) ⁻¹' H.planarRegular G V := by
  ext x
  constructor
  · rintro ⟨h,u⟩
    exact ⟨h,(H.contract G V).onto.subset (mem_image_of_mem _ h),u⟩
  · exact fun h => ⟨h.1,h.2.2⟩

def moveParts {U W : Set XYZ} (e : U = W) : Components U ≃ Components W :=
  ⟨fun C => ⟨C.val,by rw [← e]; exact C.property⟩,
    fun C => ⟨C.val,by rw [e]; exact C.property⟩,fun _ => rfl,fun _ => rfl⟩

def added : Components (H.planarRegular G V) ≃ Components (H.collaredRegular G V) :=
  ((H.contract G V).components (u:=H.planarRegular G V) sdiff_subset).trans
    (moveParts (H.regular_eq G V).symm)

theorem added_at {x : XYZ} (hx : x ∈ H.collaredRegular G V)
    (hy : squash (H.baseHeight V) x ∈ H.planarRegular G V) :
    H.added G V (atom hy) = atom hx := by
  have k := (H.regular_eq G V).subset hx
  apply Subtype.ext
  change range (H.stacked G V).pt ∩ squash (H.baseHeight V) ⁻¹'
    connectedComponentIn (H.planarRegular G V) (squash (H.baseHeight V) x) =
    connectedComponentIn (H.collaredRegular G V) x
  rw [H.regular_eq G V]
  exact ((H.contract G V).component sdiff_subset k).symm

def changeOfParts : Components (H.joinedRegular G) ≃ Components (H.collaredRegular G V) :=
  (H.projectParts G V).trans (H.added G V)

end Common
end
end JFlat.Disk.Spherical.Fixed
