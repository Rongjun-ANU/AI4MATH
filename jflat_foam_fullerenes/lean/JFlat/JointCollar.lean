/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.Surround

/-! Straighten a full open shell of the ambient solid, with its web
and both carriers. The central level has height 64. -/
namespace JFlat.Disk.Spherical.Fixed
noncomputable section
open Set Topology Radial

namespace Solid
variable (D : Solid)

abbrev UnitSkin (D : Solid) := {x : Rays.XYZ // D.level x = 1}
abbrev Strip := {t : ℝ // 63 < t ∧ t < 65}
abbrev Shell (D : Solid) := {x : Rays.XYZ // 63 < D.level x ∧ D.level x < 65}

theorem strip_pos (t : Strip) : 0 < t.val := by linarith [t.property.1]

def stretch (p : D.UnitSkin × Strip) : D.Shell :=
  ⟨p.2.val • p.1.val,by
    rw [D.scaling _ (strip_pos p.2).le,p.1.property,mul_one]
    exact p.2.property⟩

def flatten (x : D.Shell) : D.UnitSkin × Strip :=
  (⟨(D.level x.val)⁻¹ • x.val,by
    have k : 0 < D.level x.val := by linarith [x.property.1]
    rw [D.scaling _ (inv_pos.mpr k).le,inv_mul_cancel₀ k.ne']⟩,⟨D.level x.val,x.property⟩)

theorem stretched (p : D.UnitSkin × Strip) :
    D.level (D.stretch p).val = p.2.val := by
  change D.level (p.2.val • p.1.val) = _
  rw [D.scaling _ (strip_pos p.2).le,p.1.property,mul_one]

def collar : D.UnitSkin × Strip ≃ₜ D.Shell where
  toFun := D.stretch
  invFun := D.flatten
  left_inv p := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext (D.stretched p))
    change (D.level (D.stretch p).val)⁻¹ • (p.2.val • p.1.val) = _
    rw [D.stretched,inv_smul_smul₀ (strip_pos _).ne']
  right_inv x := by
    have k : 0 < D.level x.val := by linarith [x.property.1]
    apply Subtype.ext
    exact smul_inv_smul₀ k.ne' x.val
  continuous_toFun := (continuous_snd.subtype_val.smul continuous_fst.subtype_val).subtype_mk _
  continuous_invFun := by
    have c : Continuous (fun x : D.Shell => D.level x.val) := D.cont.comp continuous_subtype_val
    have nz (x : D.Shell) : D.level x.val ≠ 0 := by linarith [x.property.1]
    exact (((c.inv₀ nz).smul continuous_subtype_val).subtype_mk _).prodMk (c.subtype_mk _)

theorem line_iff (p : D.UnitSkin × Strip) (s : Set Rays.XYZ) :
    (D.collar p).val ∈ dilate p.2.val s ↔ p.1.val ∈ s := by
  constructor
  · rintro ⟨x,hx,h⟩
    have e : x = p.1.val := scale_injective (strip_pos p.2).ne' h
    exact e ▸ hx
  · exact fun h => ⟨_,h,rfl⟩

end Solid

namespace Common
variable {w : Web} {a a' : Rays.Table} {ts ts' : Web} {d d' : Grid} {s s' : Soup} {n n' : Nat}
  (H : Common w a ts d s n) (G : Common w a' ts' d' s' n')
  {D : Solid}

theorem skin (m : H.Fits false D) {x : Rays.XYZ} (hx : x ∈ drawing w) :
    D.level x = 1 := by
  have h : (64:ℝ) • x ∈ dilate 64 (drawing w) := ⟨x,hx,rfl⟩
  rw [← H.ambient_boundary m] at h
  have e : D.level ((64:ℝ) • x) = 64 := h.2
  rw [D.scaling _ (by norm_num)] at e
  linarith

theorem layers (o : Bool) (m : H.Fits o D) (p : D.UnitSkin × Solid.Strip) :
    (D.collar p).val ∈ range (H.half o).pt ↔
      p.1.val ∈ drawing w ∧ (if o then 64 ≤ p.2.val else p.2.val ≤ 64) := by
  have eq : D.level (D.collar p).val = p.2.val := D.stretched p
  have side (h : (D.collar p).val ∈ range (H.half o).pt) :
      if o then 64 ≤ p.2.val else p.2.val ≤ 64 := by
    obtain ⟨x,hx⟩ := h
    rw [← eq,← hx,m x]
    exact H.depth_side o x
  have slice (h : if o then 64 ≤ p.2.val else p.2.val ≤ 64) :
      range (H.half o).pt ∩ {z | D.level z = p.2.val} = dilate p.2.val (drawing w) := by
    have u : (n:ℝ)-1 < back o n p.2.val ∧ back o n p.2.val ≤ n := by
      cases o <;> simp only [back,Bool.false_eq_true,ite_false,ite_true] at h ⊢ <;>
        constructor <;> linarith [p.2.property.1,p.2.property.2]
    simpa only [height_back] using H.ambient_slice m u.1 u.2
  constructor
  · intro h
    refine ⟨(D.line_iff p _).mp ?_,side h⟩
    rw [← slice (side h)]
    exact ⟨h,eq⟩
  · rintro ⟨a,b⟩
    have y := (D.line_iff p _).mpr a
    rw [← slice b] at y
    exact y.1

theorem tube (u : H.Fits false D) (v : G.Fits true D) (p : D.UnitSkin × Solid.Strip) :
    (D.collar p).val ∈ range (H.glued G).pt ↔ p.1.val ∈ drawing w := by
  rw [(H.closed_pair G).2.2.1,mem_union,H.layers false u,G.layers true v]
  simp only [Bool.false_eq_true,ite_false,ite_true,← and_or_left,le_total p.2.val 64,and_true]

end Common

open Radial
variable {w : Web} {p q : Path} {b : Bool}

theorem marked_in_ball (hw : (w,b) ∈ marked) (hp : p ∈ paths w b) (hq : q ∈ paths w b) :
    ∃ (A : Atlas w p) (B : Atlas w q) (h : Aligned A) (g : Aligned B) (D : Solid)
      (u : h.common.Fits false D) (_ : g.common.Fits true D),
      D.sides = planes w ∧ (h.common.glued g.common).flat ∧
      IsClosedEmbedding (h.common.packed u) ∧
      (∀ y, PL.BallMap.boundary y ∈ range (h.common.packed u) ↔
        (D.standard.symm (PL.BallMap.boundary y)).val ∈ dilate 64 (drawing w)) ∧
      (∀ z ∈ drawing w, D.level z = 1) ∧
      (∀ x, (D.collar x).val ∈ range (h.common.glued g.common).pt ↔ x.1.val ∈ drawing w) := by
  obtain ⟨A,h⟩ := marked_aligned hw hp
  obtain ⟨B,g⟩ := marked_aligned hw hq
  obtain ⟨D,e,u,v⟩ := h.common.surround g.common
  exact ⟨A,B,h,g,D,u,v,e,(h.common.closed_pair g.common).2.1,
    h.common.pack_embedding u,h.common.pack_trace u,fun _ hz => h.common.skin u hz,
    h.common.tube g.common u v⟩

end
end JFlat.Disk.Spherical.Fixed
