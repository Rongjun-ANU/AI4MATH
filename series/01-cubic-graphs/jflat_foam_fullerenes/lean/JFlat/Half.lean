/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.Relevel
import JFlat.CommonBoundary

namespace JFlat.Disk.Spherical.Fixed
noncomputable section
open Set Topology Rays Radial Radial.Spatial
variable {w : Web} {a : Table} {ts : Web} {d : Grid} {s : Soup} {n : Nat}
  {r : ℝ} {x : Coeff}

def locate (o : Bool) (n : ℕ) (a : Table) (x : Coeff) :=
  Rays.collapse a (move o n a x)

theorem locate_eq (o : Bool) (n : ℕ) (a : Table) (x : Coeff) :
    locate o n a x = (Fixed.height o n (radius a x) / radius a x) • Rays.collapse a x :=
  collapse_scale _ _ _

namespace Common
variable (H : Common w a ts d s n)
include H

theorem elevation (o : Bool) (hx : x ∈ domain a d) :
    Level (planes w) (Fixed.height o n (radius a x)) (locate o n a x) := by
  obtain ⟨p,q⟩ := H.bounds hx
  have g := (H.measureAt hx).scale _
    (div_pos (height_pos o H.limit p q) p).le
  rw [div_mul_cancel₀ _ p.ne'] at g
  rw [locate_eq]
  exact g

theorem faithful (o : Bool) : InjOn (locate o n a) (domain a d) := by
  intro x hx y hy e
  have k := H.elevation o hx
  rw [e] at k
  have m := congrArg (back o n) (k.unique (H.elevation o hy))
  rw [back_height,back_height] at m
  obtain ⟨p,q⟩ := H.bounds hy
  have u := div_pos (height_pos o H.limit p q) p
  rw [locate_eq,locate_eq,m] at e
  apply H.spatial.restricted hx hy
  have f := congrArg (fun z : XYZ => (Fixed.height o n (radius a y) / radius a y)⁻¹ • z) e
  simpa only [inv_smul_smul₀ u.ne'] using f

theorem continuous (o : Bool) :
    Continuous (fun x : domain a d => locate o n a x.val) := by
  have k : Continuous (fun x : domain a d => radius a x.val) := by
    unfold radius
    fun_prop
  have v : Continuous (fun x : domain a d => Fixed.height o n (radius a x.val)) := by
    cases o <;> simp only [Fixed.height,Bool.false_eq_true,ite_false,ite_true] <;> fun_prop
  have g := v.div k (fun x => (H.bounds x.property).1.ne')
  exact (Rays.continuous_collapse a).comp (g.smul continuous_subtype_val)

def half (H : Common w a ts d s n) (o : Bool) : PL.Surface :=
  letI : CompactSpace (domain a d) := isCompact_iff_compactSpace.mp (domain_compact a d)
  { Dom := domain a d
    pt := fun x => locate o n a x.val
    cont := H.continuous o
    inj := fun x y e => Subtype.ext (H.faithful o x.property y.property e) }

theorem half_range (o : Bool) :
    range (H.half o).pt = locate o n a '' domain a d := by
  change range (locate o n a ∘ ((↑) : domain a d → Coeff)) = _
  rw [range_comp,Subtype.range_val]

theorem flat (o : Bool) : (H.half o).flat := by
  rw [PL.Surface.flat,H.half_range,domain,image_iUnion]
  apply Spatial.finite_union
  intro i
  have h := H.spatial.grid.shape _ i.property
  have b := H.below _ i.property
  change PL.Polyhedral ((Rays.collapse a ∘ move o n a) '' Radial.Closed a (d.cell i.val))
  rw [image_comp,move_image o H.limit b H.spatial.rays h]
  exact Affine.flat H.spatial.rays (shift_shape o H.limit b h)

theorem slice (o : Bool) (l : (n:ℝ)-1 < r) (u : r ≤ n) :
    range (H.half o).pt ∩ {y | Level (planes w) (Fixed.height o n r) y} =
      dilate (Fixed.height o n r) (drawing w) := by
  have q : (2:ℝ) ≤ n := by exact_mod_cast H.height
  have pos : 0 < r := by linarith
  rw [H.half_range]
  ext y
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,g⟩
    have m := congrArg (back o n) ((H.elevation o hx).unique g)
    rw [back_height,back_height] at m
    have f : Rays.collapse a x ∈ sectionAt a d r := ⟨x,hx,m,rfl⟩
    rw [H.collar_section l u] at f
    obtain ⟨z,hz,k⟩ := f
    exact ⟨z,hz,by rw [locate_eq,m,← k,smul_smul,div_mul_cancel₀ _ pos.ne']⟩
  · rintro ⟨z,hz,rfl⟩
    have f : r • z ∈ sectionAt a d r := by
      rw [H.collar_section l u]; exact ⟨z,hz,rfl⟩
    obtain ⟨x,hx,m,k⟩ := f
    have e : locate o n a x = Fixed.height o n r • z := by
      rw [locate_eq,m,k,smul_smul,div_mul_cancel₀ _ pos.ne']
    have v := H.elevation o hx
    rw [e,m] at v
    exact ⟨⟨x,hx,e⟩,v⟩

theorem boundary (o : Bool) :
    range (H.half o).pt ∩ {y | Level (planes w) 64 y} = dilate 64 (drawing w) := by
  have eq : Fixed.height o n (n:ℝ) = 64 := by cases o <;> simp [Fixed.height]
  simpa only [eq] using H.slice o (r:=n) (by linarith) le_rfl

end Common
end
end JFlat.Disk.Spherical.Fixed
