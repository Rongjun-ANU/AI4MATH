/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.PlanarTrace
import JFlat.ProjectivePages

/-! The planar construction has polygonal boundary and polyhedral
carriers. Perspective need not preserve the affine parameter of an
edge. These results concern the full images, including ties. -/
namespace JFlat.Disk.Spherical.Fixed
noncomputable section
open Set Rays Topology

namespace Tri

theorem diagonal (p v w : XYZ) :
    PL.face p v w false = PL.face p v w true ∪ PL.face p w v true := by
  have e (s t : ℝ) : PL.affinePoint p v w s t = PL.affinePoint p w v t s := by
    simp [PL.affinePoint]
    constructor <;> first | ring1 | constructor <;> ring1
  ext x
  constructor
  · rintro ⟨s,t,i,j,_,rfl⟩
    rcases le_total t s with q|q
    · exact Or.inl ⟨s,t,i,j,fun _ => q,rfl⟩
    · exact Or.inr ⟨t,s,j,i,fun _ => q,(e _ _).symm⟩
  · rintro (⟨s,t,i,j,_,rfl⟩|⟨s,t,i,j,_,rfl⟩)
    · exact ⟨s,t,i,j,by simp,rfl⟩
    · exact ⟨t,s,j,i,by simp,e _ _⟩

theorem all_pages {S : Set XYZ} (poly : PL.Polyhedral S) (F : XYZ → XYZ)
    (g : ∀ a b c, page a b c ⊆ S → PL.Polyhedral (F '' page a b c)) :
    PL.Polyhedral (F '' S) := by
  induction poly with
  | empty => rw [image_empty]; exact .empty
  | join _ _ u v =>
    rw [image_union]
    exact .join (u fun a b c h => g a b c (h.trans subset_union_left))
      (v fun a b c h => g a b c (h.trans subset_union_right))
  | page p v w flag =>
    have h (a b : XYZ) : PL.face p a b true = page p (a+p) (b+(a+p)) := by
      rw [as_face,add_sub_cancel_right,add_sub_cancel_right]
    cases flag
    · rw [diagonal,h,h] at g ⊢
      rw [image_union]
      exact .join (g _ _ _ subset_union_left) (g _ _ _ subset_union_right)
    · rw [h] at g ⊢
      exact g _ _ _ Subset.rfl

theorem edge (a b : XYZ) : page a b b = mix a b '' Icc (0:ℝ) 1 := by
  ext x
  constructor
  · rintro ⟨r,s,t,u,v,w,e,rfl⟩
    refine ⟨s+t,⟨by linarith,by linarith⟩,?_⟩
    rw [mix,show 1-(s+t)=r by linarith,add_smul,bary,add_assoc]
  · rintro ⟨t,⟨u,v⟩,rfl⟩
    exact ⟨1-t,t,0,sub_nonneg.mpr v,u,le_rfl,by linarith,by simp [bary,mix]⟩

theorem polygon_edge (a b : XYZ) : PL.Polygonal (PL.xy '' page a b b) := by
  have e (t : ℝ) : PL.xy (mix a b t) = PL.line (PL.xy a) (PL.xy b - PL.xy a) t := by
    simp [PL.xy,PL.line,mix]
    constructor <;> ring1
  have eq : PL.xy '' page a b b = PL.interval (PL.xy a) (PL.xy b - PL.xy a) := by
    rw [edge,image_image]
    ext x
    constructor
    · rintro ⟨t,h,rfl⟩
      exact ⟨t,h,(e t).symm⟩
    · rintro ⟨t,h,rfl⟩
      exact ⟨t,h,e t⟩
  rw [eq]
  exact .segment _ _

theorem projections (v : Rays.Vec) : Linear (proj v) := by
  intro a b c r s t _
  simp [proj,bary]
  ring

theorem const (k : ℝ) : Linear (fun _ => k) := by
  intro a b c r s t e
  rw [← add_mul,← add_mul,e,one_mul]

theorem ratings (p : Plane) : Linear (score p) := by
  intro a b c r s t e
  unfold score
  split
  · rw [projections p.v _ _ _ _ _ _ e]; ring
  · ring

theorem high {g : XYZ → ℝ} (l : List Plane) (x : XYZ) (hg : -64 ≤ g x) :
    maximum g (l.map (fun p y => score p y - 64)) x = max (g x) (envelope l x - 64) := by
  induction l generalizing g with
  | nil => simpa [envelope,maximum] using (max_eq_left hg).symm
  | cons p l ih =>
    rw [List.map_cons,maximum,ih (hg.trans (le_max_left _ _)),envelope,
      max_assoc,max_sub_sub_right]

end Tri

namespace View
open Tri
variable {w : Web} (V : View w)

theorem horizontal : Linear (fun x => x.1 - V.apex.1) ∧
    Linear (fun x => x.2.1 - V.apex.2.1) ∧ Linear V.gap := by
  refine ⟨linear_sub ?_ (const _),linear_sub ?_ (const _),linear_sub
    (const _) (projections V.front.v)⟩ <;>
    intro a b c r s t e <;> simp [bary]

theorem flat_image {S : Set XYZ} (poly : PL.Polyhedral S)
    (pos : ∀ x ∈ S, 0 < V.gap x) : PL.Polyhedral (V.project '' S) := by
  let l := V.rear.map (fun p y => score p y - 64)
  have eq : V.project = frac (fun x => x.1-V.apex.1) (fun x => x.2.1-V.apex.2.1)
      (maximum (fun _ => -64) l) V.gap := by
    funext x
    have b : 0 ≤ envelope V.rear x := by
      induction V.rear with
      | nil => exact le_rfl
      | cons _ _ ih => exact ih.trans (le_max_right _ _)
    unfold l
    rw [project,frac,Tri.high (g:=fun _ => -64) V.rear x le_rfl,
      max_eq_right (by linarith : (-64:ℝ) ≤ envelope V.rear x - 64)]
    rfl
  rw [eq]
  obtain ⟨p,q,d⟩ := V.horizontal
  apply all_pages poly
  intro a b c sub
  refine max_triangle p q d ?_ (const _) (fun x h => pos x (sub h))
  intro u hu
  obtain ⟨m,_,rfl⟩ := List.mem_map.mp hu
  exact linear_sub (ratings m) (const _)

theorem polygon {a b : XYZ} (pos : ∀ x ∈ page a b b, 0 < V.gap x) :
    PL.Polygonal ((PL.xy ∘ V.project) '' page a b b) := by
  let F := frac (fun x => x.1-V.apex.1) (fun x => x.2.1-V.apex.2.1)
    (fun _ => 0) V.gap
  change PL.Polygonal ((PL.xy ∘ F) '' page a b b)
  have e : F '' page a b b = page (F a) (F b) (F b) :=
    triangle V.horizontal.1 V.horizontal.2.1 (const _) V.horizontal.2.2 pos
  rw [image_comp,e]
  exact polygon_edge _ _

theorem single (e : Edge) :
    dilate 64 (line e) = page ((64:ℝ) • point e.1) ((64:ℝ) • point e.2) ((64:ℝ) • point e.2) := by
  rw [dilate,line,image_image,edge]
  apply image_congr
  intro t _
  simp [mix,smul_add,smul_smul,mul_comm (64:ℝ)]

theorem boundary_shape (pos : ∀ x ∈ dilate 64 (drawing w), 0 < V.gap x) :
    PL.Polygonal V.diagram := by
  let U (es : List Nat) := {x | ∃ i ∈ es, x ∈ line (endpoints w i)}
  have each (es : List Nat) (sub : es ⊆ edges w) :
      PL.Polygonal ((PL.xy ∘ V.project) '' dilate 64 (U es)) := by
    induction es with
    | nil =>
      have e : U [] = ∅ := by ext; simp [U]
      rw [e,dilate,image_empty,image_empty]
      exact .empty
    | cons i es ih =>
      have e : U (i::es) = line (endpoints w i) ∪ U es := by
        ext
        simp [U,or_and_right,exists_or]
      have u : line (endpoints w i) ⊆ drawing w := fun _ h => ⟨i,sub List.mem_cons_self,h⟩
      have k := image_mono (f:=fun x : XYZ => (64:ℝ) • x) u
      change dilate 64 (line (endpoints w i)) ⊆ dilate 64 (drawing w) at k
      rw [single] at k
      rw [e,dilate,image_union,image_union]
      refine .join ?_ (ih fun _ h => sub (List.mem_cons_of_mem _ h))
      change PL.Polygonal ((PL.xy ∘ V.project) '' dilate 64 (line (endpoints w i)))
      rw [single]
      exact V.polygon fun x h => pos x (k h)
  exact each (edges w) (fun _ h => h)

end View

namespace Common
variable {w : Web} {a : Table} {ts : Web} {d : Radial.Grid} {s : Soup} {n : Nat}
  (H : Common w a ts d s n) (V : View w)

include H in
theorem polygonal : PL.Polygonal V.diagram := by
  apply V.boundary_shape
  intro x hx
  rw [← H.boundary false] at hx
  exact V.positive hx.2 le_rfl

theorem planar_flat : (H.belowPlane V).flat := by
  change PL.Polyhedral (range (V.project ∘ (H.half false).pt))
  rw [range_comp]
  apply V.flat_image (H.flat false)
  rintro _ ⟨x,rfl⟩
  exact H.gap_pos V x

theorem collar_flat : (H.slab V).straighten.toSurface.flat :=
  PL.Band.straight_flat (PL.Surface.slide (H.planar_flat V) _) (H.polygonal V)

end Common

theorem marked_flat_double {w : Web} {b : Bool} (hw : (w,b) ∈ marked) :
    ∃ V : View w, ∀ p ∈ paths w b, ∀ q ∈ paths w b,
      ∃ (A : Atlas w p) (B : Atlas w q) (h : Aligned A) (g : Aligned B),
        let C := (h.common.slab V).straighten.stack (g.common.slab V).straighten.reflect
        PL.Polygonal V.diagram ∧ C.toSurface.flat ∧ IsClosedEmbedding C.pt ∧
          C.toSurface.slice (h.common.baseHeight V+1) = V.diagram := by
  obtain ⟨V⟩ := View.marked_view hw
  refine ⟨V,fun p hp q hq => ?_⟩
  obtain ⟨A,h⟩ := marked_aligned hw hp
  obtain ⟨B,g⟩ := marked_aligned hw hq
  have d := reflected_bands (h.common.slab V) (g.common.slab V)
  exact ⟨A,B,h,g,h.common.polygonal V,PL.Band.stack_flat (h.common.collar_flat V)
    (PL.Surface.flip (g.common.collar_flat V) _),d.1,d.2.2.2⟩

end
end JFlat.Disk.Spherical.Fixed
