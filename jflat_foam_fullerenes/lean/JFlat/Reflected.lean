/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.JointCollar

/-! One involution of the ambient annulus exchanges the two
placements of each movie. It fixes exactly the common sphere. -/
namespace JFlat.Disk.Spherical.Fixed
noncomputable section
open Set Radial Radial.Spatial Topology

namespace Solid
variable (D : Solid)

abbrev Annulus (D : Solid) := {x : Rays.XYZ // 0 < D.level x ∧ D.level x < 128}

def turnOver (y : Rays.XYZ) := ((128 - D.level y) / D.level y) • y

theorem reversed (x : D.Annulus) : D.level (D.turnOver x.val) = 128 - D.level x.val := by
  have p := sub_pos.mpr x.property.2
  rw [turnOver,D.scaling _ (div_pos p x.property.1).le,div_mul_cancel₀ _ x.property.1.ne']

def flip (x : D.Annulus) : D.Annulus := ⟨D.turnOver x.val,by
  rw [D.reversed]
  exact ⟨sub_pos.mpr x.property.2,sub_lt_self _ x.property.1⟩⟩

theorem involutive : Function.Involutive D.flip := by
  intro x
  have u := x.property.1
  have v := sub_pos.mpr x.property.2
  apply Subtype.ext
  change ((128 - D.level (D.turnOver x.val)) / D.level (D.turnOver x.val)) •
    D.turnOver x.val = x.val
  rw [D.reversed,turnOver,smul_smul,sub_sub_cancel]
  have k : D.level x.val / (128 - D.level x.val) * ((128 - D.level x.val) / D.level x.val)
      = 1 := by field_simp
  rw [k,one_smul]

theorem continuous_flip : Continuous D.flip := by
  have c : Continuous (fun x : D.Annulus => D.level x.val) := D.cont.comp continuous_subtype_val
  exact (((continuous_const.sub c).div c (fun x => x.property.1.ne')).smul
    continuous_subtype_val).subtype_mk _

def mirror : D.Annulus ≃ₜ D.Annulus where
  toFun := D.flip
  invFun := D.flip
  left_inv := D.involutive
  right_inv := D.involutive
  continuous_toFun := D.continuous_flip
  continuous_invFun := D.continuous_flip

theorem fixed (x : D.Annulus) : D.mirror x = x ↔ D.level x.val = 64 := by
  constructor
  · intro h
    have e : D.turnOver x.val = x.val := congrArg Subtype.val h
    have k := D.reversed x
    rw [e] at k
    linarith
  · intro h
    apply Subtype.ext
    change D.turnOver x.val = _
    rw [turnOver,h]
    norm_num

end Solid

namespace Common
variable {w : Web} {a : Rays.Table} {ts : Web} {d : Grid} {s : Soup} {n : Nat}
  (H : Common w a ts d s n) {D : Solid} {o : Bool}

theorem opposite (x : (H.half o).Dom) :
    H.depth (!o) x = 128 - H.depth o x := by
  cases o <;> simp only [depth,Fixed.height,Bool.not_false,Bool.not_true,
    Bool.false_eq_true,ite_false,ite_true] <;> ring

theorem inverted (m : H.Fits o D) (x : (H.half o).Dom) :
    D.turnOver ((H.half o).pt x) = (H.half (!o)).pt x := by
  let z : domain a d := x
  rw [Solid.turnOver,m x,← H.opposite x]
  change (H.depth (!o) x / H.depth o x) • locate o n a z.val = locate (!o) n a z.val
  rw [locate_eq,locate_eq,smul_smul]
  change (H.depth (!o) x / H.depth o x * (H.depth o x / radius a z.val)) •
    Rays.collapse a z.val = (H.depth (!o) x / radius a z.val) • Rays.collapse a z.val
  rw [← mul_div_assoc,div_mul_cancel₀ _ (H.depth_pos o x).ne']

def lifted (m : H.Fits o D) (x : (H.half o).Dom) : D.Annulus :=
  ⟨(H.half o).pt x,by
    rw [m x]
    exact ⟨H.depth_pos o x,sub_pos.mp ((H.opposite x) ▸ H.depth_pos (!o) x)⟩⟩

theorem other (m : H.Fits o D) : H.Fits (!o) D := by
  intro x
  rw [← H.inverted m x]
  exact (D.reversed (H.lifted m x)).trans (by
    change 128 - D.level ((H.half o).pt x) = _
    rw [m x]
    exact (H.opposite (o:=o) x).symm)

theorem reflection (m : H.Fits o D) (x : (H.half o).Dom) :
    D.mirror (H.lifted m x) = H.lifted (H.other m) x := Subtype.ext (H.inverted m x)

theorem turn_inside (m : H.Fits true D) : H.Fits false D := by
  have v := H.other (o:=true) (D:=D) m
  rw [Bool.not_true] at v
  exact v

theorem turn_outside (m : H.Fits false D) (x : (H.half false).Dom) :
    (D.mirror (H.lifted m x)).val = (H.half true).pt x := H.inverted m x

variable {a' : Rays.Table} {ts' : Web} {d' : Grid} {s' : Soup} {n' : Nat}
  (G : Common w a' ts' d' s' n')

def Exchange : Prop :=
  ∃ (D : Solid) (u : H.Fits false D) (v : G.Fits false D),
    IsClosedEmbedding (H.packed u) ∧ IsClosedEmbedding (G.packed v) ∧
    (∀ y, PL.BallMap.boundary y ∈ range (H.packed u) ↔
      PL.BallMap.boundary y ∈ range (G.packed v)) ∧
    (∀ x : (G.half false).Dom, (D.mirror (G.lifted v x)).val = (G.half true).pt x) ∧
    (∀ x, D.mirror x = x ↔ D.level x.val = 64) ∧
    (∀ x, (D.collar x).val ∈ range (H.glued G).pt ↔ x.1.val ∈ drawing w)

theorem exchange : H.Exchange G := by
  obtain ⟨D,_,u,k⟩ := H.surround G
  have v := G.turn_inside k
  exact ⟨D,u,v,H.pack_embedding u,G.pack_embedding v,
    fun y => (H.pack_trace u y).trans (G.pack_trace v y).symm,
    G.turn_outside v,D.fixed,H.tube G u k⟩

end Common

variable {w : Web} {p q : Path} {b : Bool}

theorem marked_reflection (hw : (w,b) ∈ marked) (hp : p ∈ paths w b) (hq : q ∈ paths w b) :
    ∃ (A : Atlas w p) (B : Atlas w q) (h : Aligned A) (g : Aligned B),
      h.common.Exchange g.common := by
  obtain ⟨A,h⟩ := marked_aligned hw hp
  obtain ⟨B,g⟩ := marked_aligned hw hq
  exact ⟨A,B,h,g,h.common.exchange g.common⟩

end
end JFlat.Disk.Spherical.Fixed
