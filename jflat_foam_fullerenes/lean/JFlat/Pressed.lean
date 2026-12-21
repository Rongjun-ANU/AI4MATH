/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.ProjectedFlat
import JFlat.RimSeams

/-! Use precisely the same identification of the two domains before
and after projecting. The upper domain is reflected across the plane.
The same triples are deleted in the two carriers. -/
namespace JFlat.Disk.Spherical.Fixed
noncomputable section
open Set Topology Rays Radial Radial.Spatial

namespace Common
variable {w : Web} {a a' : Table} {ts ts' : Web} {d d' : Grid} {s s' : Soup} {n n' : Nat}
  (H : Common w a ts d s n) (G : Common w a' ts' d' s' n') (V : View w)

theorem fixed_at {o : Bool} {x : (H.half o).Dom}
    (k : (H.half o).pt x ∈ dilate 64 (drawing w)) :
    (H.half true).pt x = (H.half false).pt x := by
  rw [← H.boundary o] at k
  have z := (H.depth_level o x).unique k.2
  let y : domain a d := x
  change Fixed.height o n (radius a y.val) = 64 at z
  change locate true n a y.val = locate false n a y.val
  rw [locate_eq,locate_eq]
  have e : Fixed.height true n (radius a y.val) = Fixed.height false n (radius a y.val) := by
    cases o <;> simp only [Fixed.height,Bool.false_eq_true,ite_false,ite_true] at z ⊢ <;>
      linarith
  rw [e]

theorem flush (x : (H.half false).Dom) (k : (H.half false).pt x ∈ dilate 64 (drawing w)) :
    ((H.belowPlane V).mirror 0).pt x = (H.belowPlane V).pt x := by
  have e := (H.plane_top V x).mpr k
  change PL.atLevel _ (0-PL.up ((H.belowPlane V).pt x)) = _
  rw [e,sub_zero,← e]
  rfl

theorem press_eq (x : (H.half false).Dom) (y : (G.half true).Dom) :
    (H.belowPlane V).pt x = ((G.belowPlane V).mirror 0).pt y ↔
    (H.half false).pt x = (G.half true).pt y := by
  constructor
  · intro e
    have h : PL.up ((H.belowPlane V).pt x) = 0 - PL.up ((G.belowPlane V).pt y) :=
      congrArg PL.up e
    have k := (G.plane_top V y).mp (by linarith [H.plane_side V x,G.plane_side V y])
    rw [G.flush V y k] at e
    rw [G.fixed_at (o:=false) k]
    exact V.faithful (H.gap_pos V x) (G.gap_pos V y) e
  · intro e
    have k : (G.half true).pt y ∈ dilate 64 (drawing w) := by
      rw [← H.intersection G]
      exact ⟨⟨x,e⟩,y,rfl⟩
    have q := G.fixed_at (o:=true) k
    rw [q] at e k
    rw [G.flush V y k]
    exact congrArg V.project e

theorem press_contact :
    (H.belowPlane V).touches ((G.belowPlane V).mirror 0)
      (seam w (H.half false) (G.half true)) :=
  fun x y => (H.press_eq G V x y).trans (H.matched G x y)

def imagePair : (H.half false).Dom ⊕ (G.half true).Dom → XYZ :=
  Sum.elim (H.belowPlane V).pt ((G.belowPlane V).mirror 0).pt

theorem image_iff (x y : (H.half false).Dom ⊕ (G.half true).Dom) :
    H.imagePair G V x = H.imagePair G V y ↔
      (H.half false).pairs (G.half true) (seam w (H.half false) (G.half true)) x y := by
  cases x <;> cases y
  · exact (H.belowPlane V).inj.eq_iff
  · exact H.press_contact G V _ _
  · exact eq_comm.trans (H.press_contact G V _ _)
  · exact ((G.belowPlane V).mirror 0).inj.eq_iff

def pressed : PL.Surface where
  Dom := (H.glued G).Dom
  pt := PL.sew (H.imagePair G V) (H.image_iff G V)
  inj := (PL.sew _ (H.image_iff G V)).injective
  cont := by
    have hc : Continuous (H.imagePair G V) :=
      continuous_sum_dom.mpr ⟨(H.belowPlane V).cont,((G.belowPlane V).mirror 0).cont⟩
    exact continuous_quot_lift (fun x y h => (H.image_iff G V x y).mpr h) hc

theorem pieces :
    range (H.pressed G V).pt =
    range (H.belowPlane V).pt ∪ range ((G.belowPlane V).mirror 0).pt := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    induction x using Quot.inductionOn with
    | _ x =>
      cases x with
      | inl a => exact Or.inl ⟨a,rfl⟩
      | inr b => exact Or.inr ⟨b,rfl⟩
  · rintro (⟨x,rfl⟩|⟨y,rfl⟩)
    · exact ⟨Quot.mk _ (.inl x),rfl⟩
    · exact ⟨Quot.mk _ (.inr y),rfl⟩

theorem pressed_slice (z : ℝ) :
    (H.pressed G V).slice z =
      (H.belowPlane V).slice z ∪ ((G.belowPlane V).mirror 0).slice z :=
  Set.ext fun x => Set.ext_iff.mp (H.pieces G V) (PL.atLevel x z)

theorem pressed_flat : (H.pressed G V).flat := by
  rw [PL.Surface.flat,H.pieces G V]
  exact .join (H.planar_flat V) (PL.Surface.flip (G.planar_flat V) 0)

theorem line_of_press : (H.pressed G V).slice 0 = V.diagram := by
  have e := (G.belowPlane V).mirror_slice 0 0
  rw [sub_zero] at e
  rw [H.pressed_slice,e,H.plane_slice,G.plane_slice,union_self]

def excluded := H.spatial.surface.pt ⁻¹' singular a d

def omitted : Set (H.glued G).Dom :=
  (fun x : (H.half false).Dom => (Quot.mk _ (.inl x) : (H.glued G).Dom)) '' H.excluded ∪
    (fun y : (G.half true).Dom => (Quot.mk _ (.inr y) : (H.glued G).Dom)) '' G.excluded

def planarSeams :=
  (H.belowPlane V).pt '' H.excluded ∪ ((G.belowPlane V).mirror 0).pt '' G.excluded

def planarRegular := range (H.pressed G V).pt \ H.planarSeams G V

theorem old_omit : (H.glued G).pt '' (H.omitted G) = H.seamsAt false ∪ G.seamsAt true := by
  erw [omitted,image_union,image_image,image_image]
  rfl

theorem new_omit : (H.pressed G V).pt '' (H.omitted G) = H.planarSeams G V := by
  erw [omitted,image_union,image_image,image_image]
  rfl

theorem before : (H.glued G).pt '' (H.omitted G)ᶜ = H.joinedRegular G := by
  rw [image_compl_eq_range_sdiff_image (H.glued G).inj,H.old_omit]
  rfl

theorem after : (H.pressed G V).pt '' (H.omitted G)ᶜ = H.planarRegular G V := by
  erw [image_compl_eq_range_sdiff_image (H.pressed G V).inj,H.new_omit]
  rfl

def projectParts : Components (H.joinedRegular G) ≃ Components (H.planarRegular G V) :=
  (transfer (H.glued G).embedded.isEmbedding (H.before G)).symm.trans
    (transfer (H.pressed G V).embedded.isEmbedding (H.after G V))

theorem project_at (x : (H.glued G).Dom) (hx : x ∉ H.omitted G)
    (hz : (H.glued G).pt x ∈ H.joinedRegular G)
    (hy : (H.pressed G V).pt x ∈ H.planarRegular G V) :
    H.projectParts G V (atom hz) = atom hy := by
  have e := transfer_at (H.glued G).embedded.isEmbedding (H.before G) hx hz
  simp only [atom,projectParts,Equiv.trans_apply,← e,Equiv.symm_apply_apply]
  exact transfer_at (H.pressed G V).embedded.isEmbedding (H.after G V) hx hy

end Common
end
end JFlat.Disk.Spherical.Fixed
