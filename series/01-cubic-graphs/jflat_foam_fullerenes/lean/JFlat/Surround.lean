/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.Solid
import JFlat.Glued

/-! Choose one sufficiently large truncation for both halves.
On every point of a half, its ambient level is its movie height. -/
namespace JFlat.Disk.Spherical.Fixed
noncomputable section
open Set Topology Radial Radial.Spatial PL.BallMap

namespace Common
variable {w : Web} {a a' : Rays.Table} {ts ts' : Web} {d d' : Grid} {s s' : Soup} {n n' : Nat}
  (H : Common w a ts d s n) (G : Common w a' ts' d' s' n')

def depth (o : Bool) (x : (H.half o).Dom) :=
  Fixed.height o n (radius a (show domain a d from x).val)

theorem depth_pos (o : Bool) (x : (H.half o).Dom) : 0 < H.depth o x := by
  let z : domain a d := x
  have k := H.bounds z.property
  exact height_pos o H.limit k.1 k.2

theorem depth_cont (o : Bool) : Continuous (H.depth o) := by
  change Continuous (fun x : domain a d => Fixed.height o n (radius a x.val))
  cases o <;> simp only [Fixed.height,Bool.false_eq_true,ite_false,ite_true,Radial.radius] <;>
    fun_prop

theorem depth_side (o : Bool) (x : (H.half o).Dom) :
    if o then 64 ≤ H.depth o x else H.depth o x ≤ 64 := by
  let z : domain a d := x
  have h := (H.bounds z.property).2
  change if o then 64 ≤ Fixed.height o n (radius a z.val)
    else Fixed.height o n (radius a z.val) ≤ 64
  cases o <;> simp only [Fixed.height,Bool.false_eq_true,ite_false,ite_true] <;> linarith

theorem depth_level (o : Bool) (x : (H.half o).Dom) :
    Level (planes w) (H.depth o x) ((H.half o).pt x) :=
  H.elevation o (show domain a d from x).property

def room (o : Bool) (c : ℝ) : Prop :=
  ∀ x : (H.half o).Dom, size ((H.half o).pt x) ≤ H.depth o x * c

theorem exists_room (o : Bool) : ∃ c, H.room o c := by
  have cont : Continuous (fun x => size ((H.half o).pt x)) := by
    have h := (H.half o).cont
    exact (h.fst.abs.add h.snd.fst.abs).add h.snd.snd.abs
  have ratio := cont.div (H.depth_cont o) (fun x => (H.depth_pos o x).ne')
  obtain ⟨c,hc⟩ := (isCompact_range ratio).bddAbove
  refine ⟨c,fun x => ?_⟩
  rw [mul_comm]
  exact (div_le_iff₀ (H.depth_pos o x)).mp (hc (mem_range_self x))

def Fits (o : Bool) (D : Solid) :=
  ∀ x : (H.half o).Dom, D.level ((H.half o).pt x) = H.depth o x

theorem fits_of_room (o : Bool) {c : ℝ} (h : H.room o c)
    (D : Solid) (e : D.sides = planes w) (b : c ≤ D.width) : H.Fits o D := by
  intro x
  have p := H.depth_pos o x
  exact D.read_level (by rw [e]; exact H.depth_level o x) p.le
    ((h x).trans (mul_le_mul_of_nonneg_left b p.le))

theorem surround : ∃ D : Solid, D.sides = planes w ∧ H.Fits false D ∧ G.Fits true D := by
  obtain ⟨u,hu⟩ := H.exists_room false
  obtain ⟨v,hv⟩ := G.exists_room true
  let D : Solid := ⟨planes w,max 1 (max u v),zero_lt_one.trans_le (le_max_left _ _)⟩
  exact ⟨D,rfl,H.fits_of_room _ hu D rfl ((le_max_left _ _).trans (le_max_right _ _)),
    G.fits_of_room _ hv D rfl ((le_max_right _ _).trans (le_max_right _ _))⟩

variable {D : Solid} {o : Bool} {r : ℝ}

theorem ambient_slice (m : H.Fits o D) (l : (n:ℝ)-1 < r) (u : r ≤ n) :
    range (H.half o).pt ∩ {y | D.level y = Fixed.height o n r} =
      dilate (Fixed.height o n r) (drawing w) := by
  rw [← H.slice o l u]
  ext y
  constructor
  · rintro ⟨⟨x,rfl⟩,k⟩
    have e : H.depth o x = Fixed.height o n r := (m x).symm.trans k
    exact ⟨⟨x,rfl⟩,e ▸ H.depth_level o x⟩
  · rintro ⟨⟨x,rfl⟩,k⟩
    exact ⟨⟨x,rfl⟩,(m x).trans ((H.depth_level o x).unique k)⟩

theorem ambient_boundary (m : H.Fits o D) :
    range (H.half o).pt ∩ {y | D.level y = 64} = dilate 64 (drawing w) := by
  have k : Fixed.height o n (n:ℝ) = 64 := by cases o <;> simp [Fixed.height]
  simpa only [k] using H.ambient_slice m (r:=n) (by linarith) le_rfl

theorem inside (m : H.Fits false D) (x : (H.half false).Dom) :
    D.level ((H.half false).pt x) ≤ 64 := (m x).trans_le (H.depth_side false x)

theorem outside (m : H.Fits true D) (x : (H.half true).Dom) :
    64 ≤ D.level ((H.half true).pt x) := (m x).symm ▸ H.depth_side true x

def packed (m : H.Fits false D) (x : (H.half false).Dom) : Ball :=
  D.standard ⟨_,H.inside m x⟩

theorem pack_embedding (m : H.Fits false D) : IsClosedEmbedding (H.packed m) := by
  have c : Continuous (H.packed m) :=
    D.standard.continuous.comp ((H.half false).cont.subtype_mk (H.inside m))
  exact c.isClosedEmbedding (fun _ _ e =>
    (H.half false).inj (congrArg Subtype.val (D.standard.injective e)))

theorem pack_trace (m : H.Fits false D) (y : Sphere) :
    PL.BallMap.boundary y ∈ range (H.packed m) ↔
      (D.standard.symm (PL.BallMap.boundary y)).val ∈ dilate 64 (drawing w) := by
  rw [← H.ambient_boundary m]
  constructor
  · rintro ⟨x,hx⟩
    rw [← hx,packed,Homeomorph.symm_apply_apply]
    refine ⟨⟨x,rfl⟩,?_⟩
    have e := D.radial_standard ⟨_,H.inside m x⟩
    have p : size (H.packed m x).val = 1 := by rw [hx]; exact y.property
    exact e.symm.trans (by change 64 * size (H.packed m x).val = 64; rw [p,mul_one])
  · rintro ⟨⟨x,hx⟩,_⟩
    refine ⟨x,?_⟩
    apply D.standard.symm.injective
    rw [packed,Homeomorph.symm_apply_apply]
    exact Subtype.ext hx

end Common
end
end JFlat.Disk.Spherical.Fixed
