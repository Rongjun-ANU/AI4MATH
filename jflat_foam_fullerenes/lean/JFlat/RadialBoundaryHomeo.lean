/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.RadialBoundaryContact

/-! A single homeomorphism from the radially collared source. Contract
each new ray to its foot, apply the camera, and restore the excess
radius as vertical height. -/
namespace JFlat.Disk.Unbounded.Shell.Boundary
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space Plane xy up atLevel)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {x y : Space} {r : ℝ}

variable {Z V : Set Space} {t : ℝ}

def wide (r : ℝ) (S T : Set Space) := S ∪ sweep T r (r+1)

def foot (r : ℝ) (x : Space) := (r / max r (size x)) • x

theorem foot_core (a : 0 < r) (h : size x ≤ r) : foot r x = x := by
  rw [foot,max_eq_left h,div_self a.ne',one_smul]

theorem foot_wall (a : 0 < r) (h : size x = 1) (l : r ≤ t) :
    foot r (t • x) = r • x := by
  have p := a.trans_le l
  rw [foot,Shell.radial h p.le,max_eq_right l,smul_smul,div_mul_cancel₀ _ p.ne']

theorem foot_cont (a : 0 < r) : Continuous (foot r) := by
  have m : Continuous (fun x : Space => max r (size x)) := by unfold size; fun_prop
  exact (continuous_const.div m (fun x => (a.trans_le (le_max_left _ _)).ne')).smul continuous_id

namespace Camera
variable (C : Camera r)

def extend (x : Space) : Space :=
  atLevel (xy (C.map (foot r x))) (PL.up (C.map (foot r x)) + max (size x-r) 0)

theorem extend_core (a : 0 < r) (h : size x ≤ r) : C.extend x = C.map x := by
  rw [extend,foot_core a h,max_eq_right (sub_nonpos.mpr h),add_zero]
  rfl

theorem extend_wall (a : 0 < r) (H : C.Fits S (level T r)) (g : OnSphere T)
    (hx : x ∈ T) (ht : t ∈ Icc r (r+1)) :
    C.extend (t • x) = atLevel (xy (C.map (r • x))) (3+t-r) := by
  have k := (H.iff_top.mp (show r • x ∈ level T r from ⟨_,hx,rfl⟩)).2
  rw [extend,foot_wall a (g x hx) ht.1,Shell.radial (g x hx) (a.le.trans ht.1),k,
    max_eq_left (sub_nonneg.mpr ht.1),add_sub_assoc]

theorem foot_in (a : 0 < r) (H : C.Fits S (level T r)) (g : OnSphere T)
    (m : x ∈ wide r S T) : foot r x ∈ S := by
  rcases m with h|⟨y,h,t,l,rfl⟩
  · rwa [foot_core a (H.inside h)]
  · rw [foot_wall a (g y h) l.1]
    exact H.sub ⟨_,h,rfl⟩

theorem extend_cont (a : 0 < r) (H : C.Fits S (level T r)) (g : OnSphere T) :
    ContinuousOn C.extend (wide r S T) := by
  have k := C.cont.comp (foot_cont a).continuousOn
    (show MapsTo (foot r) (wide r S T) (solid r) from fun _ m =>
      H.inside (C.foot_in a H g m))
  have p : Continuous (fun x => max (size x-r) 0) := by unfold size; fun_prop
  exact k.fst.prodMk (k.snd.fst.prodMk (k.snd.snd.add p.continuousOn))

theorem extend_lt (a : 0 < r) (H : C.Fits S (level T r)) (g : OnSphere T)
    (m : x ∈ wide r S T) : PL.up (C.extend x) < 4 ↔ size x < r+1 := by
  rcases m with h|⟨y,h,t,l,rfl⟩
  · have j : size x ≤ r := H.inside h
    rw [C.extend_core a j]
    constructor <;> intro <;> linarith [(C.bounds j).2]
  · rw [C.extend_wall a H g h l,Shell.radial (g _ h) (a.le.trans l.1)]
    change 3+t-r < 4 ↔ _
    constructor <;> intro <;> linarith

theorem extend_height (a : 0 < r) (H : C.Fits S (level T r)) (g : OnSphere T)
    (m : x ∈ wide r S T) :
    PL.up (C.extend x) ≤ 3+1 ∧ Extension.flatten 3 (C.extend x) = C.map (foot r x) := by
  rcases m with h|⟨y,h,t,l,rfl⟩
  · have j : size x ≤ r := H.inside h
    have u := (C.bounds j).2
    rw [C.extend_core a j,foot_core a j,Extension.fixed u]
    exact ⟨by linarith,rfl⟩
  · rw [C.extend_wall a H g h l,foot_wall a (g _ h) l.1]
    have k := (H.iff_top.mp (show r • y ∈ level T r from ⟨_,h,rfl⟩)).2
    change 3+t-r ≤ 3+1 ∧ atLevel (xy (C.map (r • y))) (min (3+t-r) 3) = _
    rw [min_eq_right (by linarith [l.1] : 3 ≤ 3+t-r),← k]
    exact ⟨by linarith [l.2],rfl⟩

theorem restore (a : 0 < r) (H : C.Fits S (level T r)) (g : OnSphere T)
    (m : x ∈ wide r S T) :
    ((r + max (PL.up (C.extend x)-3) 0) / r) • foot r x = x := by
  rcases m with h|⟨y,h,t,l,rfl⟩
  · have j : size x ≤ r := H.inside h
    rw [C.extend_core a j,foot_core a j,max_eq_right (sub_nonpos.mpr (C.bounds j).2),
      add_zero,div_self a.ne',one_smul]
  · rw [C.extend_wall a H g h l,foot_wall a (g _ h) l.1]
    change ((r + max (3+t-r-3) 0) / r) • r • y = _
    rw [max_eq_left (by linarith [l.1] : 0 ≤ 3+t-r-3),smul_smul,div_mul_cancel₀ _ a.ne',
      show r + (3+t-r-3) = t by ring]

theorem extend_to (a : 0 < r) (H : C.Fits S (level T r)) (g : OnSphere T) :
    MapsTo C.extend (wide r S T) (C.collared S) := by
  intro x m
  obtain ⟨u,e⟩ := C.extend_height a H g m
  exact ⟨u,_,C.foot_in a H g m,e.symm⟩

theorem extend_inj (a : 0 < r) (H : C.Fits S (level T r)) (g : OnSphere T) :
    InjOn C.extend (wide r S T) := by
  intro x m y n k
  have p := (C.extend_height a H g m).2
  have q := (C.extend_height a H g n).2
  rw [k,q] at p
  have eq := C.inj (H.inside (C.foot_in a H g n)) (H.inside (C.foot_in a H g m)) p
  have u := C.restore a H g n
  rw [eq,← k,C.restore a H g m] at u
  exact u

theorem extend_onto (a : 0 < r) (H : C.Fits S (level T r)) (g : OnSphere T) :
    SurjOn C.extend (wide r S T) (C.collared S) := by
  rintro y ⟨u,x,m,e⟩
  rcases le_total (PL.up y) 3 with l|l
  · rw [Extension.fixed l] at e
    exact ⟨x,Or.inl m,(C.extend_core a (H.inside m)).trans e⟩
  · rw [Extension.flatten,min_eq_right l] at e
    obtain ⟨v,h,rfl⟩ := H.iff_top.mpr ⟨m,congrArg PL.up e⟩
    have b : r+(PL.up y-3) ∈ Icc r (r+1) := ⟨by linarith,by linarith⟩
    refine ⟨_,Or.inr ⟨v,h,_,b,rfl⟩,?_⟩
    rw [C.extend_wall a H g h b,e,show 3+(r+(PL.up y-3))-r = PL.up y by ring]
    rfl

theorem compact_wide (a : 0 < r) (H : C.Fits S (level T r)) :
    IsCompact (wide r S T) := by
  have e : (fun x : Space => r⁻¹ • x) '' level T r = T := by
    rw [level,image_image]
    simp [smul_smul,a.ne']
  have k : IsCompact T := by
    rw [← e]
    exact (PL.Cone.uniform H.rim.poly 0).1.image (by fun_prop)
  exact (PL.Cone.uniform H.flat 0).1.union (Shell.compact k _ _)

def homeo (a : 0 < r) (H : C.Fits S (level T r)) (g : OnSphere T) :
    wide r S T ≃ₜ C.collared S := by
  let _ : CompactSpace (wide r S T) := isCompact_iff_compactSpace.mp (C.compact_wide a H)
  let f : wide r S T → C.collared S := fun x => ⟨C.extend x.val,C.extend_to a H g x.2⟩
  have cont : Continuous f := (C.extend_cont a H g).domRestrict.subtype_mk _
  have b : Function.Bijective f := by
    refine ⟨fun x y k => Subtype.ext (C.extend_inj a H g x.2 y.2 (congrArg Subtype.val k)),?_⟩
    intro y
    obtain ⟨x,m,e⟩ := C.extend_onto a H g y.2
    exact ⟨⟨x,m⟩,Subtype.ext e⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f b) cont

theorem homeo_apply (a : 0 < r) (H : C.Fits S (level T r)) (g : OnSphere T)
    (x : wide r S T) : (C.homeo a H g x).val = C.extend x.val := rfl

theorem foot_mem (a : 0 < r) (H : C.Fits S (level T r)) (g : OnSphere T)
    (s : Z ⊆ S) (v : V ⊆ T) (e : level V r = Z ∩ level T r)
    (m : x ∈ wide r S T) : foot r x ∈ Z ↔ x ∈ wide r Z V := by
  rcases m with h|⟨y,h,t,l,rfl⟩
  · rw [foot_core a (H.inside h)]
    refine ⟨Or.inl,?_⟩
    rintro (j|⟨y,n,t,u,rfl⟩)
    · exact j
    have m : size (t • y) ≤ r := H.inside h
    rw [Shell.radial (g _ (v n)) (a.le.trans u.1)] at m
    rw [le_antisymm m u.1]
    exact (e.subset ⟨_,n,rfl⟩).1
  · rw [foot_wall a (g y h) l.1]
    constructor
    · intro j
      have n := (Shell.level_iff a).mp (e.symm.subset ⟨j,⟨_,h,rfl⟩⟩)
      exact Or.inr ⟨y,n,t,l,rfl⟩
    · rintro (j|j)
      · have k : size (t • y) ≤ r := H.inside (s j)
        rw [Shell.radial (g y h) (a.le.trans l.1)] at k
        rwa [le_antisymm k l.1] at j
      · have n := ((Shell.slice (g.mono v) a (g y h) (a.trans_le l.1)).mp j).1
        exact (e.subset ⟨_,n,rfl⟩).1

theorem extend_mem (a : 0 < r) (H : C.Fits S (level T r)) (g : OnSphere T)
    (s : Z ⊆ S) (v : V ⊆ T) (e : level V r = Z ∩ level T r)
    (m : x ∈ wide r S T) : C.extend x ∈ C.collared Z ↔ x ∈ wide r Z V := by
  obtain ⟨u,d⟩ := C.extend_height a H g m
  rw [← C.foot_mem a H g s v e m]
  constructor
  · rintro ⟨_,z,h,j⟩
    exact C.inj (H.inside (s h)) (H.inside (C.foot_in a H g m)) (j.trans d) ▸ h
  · intro h
    exact ⟨u,_,h,d.symm⟩

theorem extend_regular (a : 0 < r) (H : C.Fits S (level T r)) (g : OnSphere T)
    (s : Z ⊆ S) (v : V ⊆ T) (e : level V r = Z ∩ level T r)
    (m : x ∈ wide r S T) :
    C.extend x ∈ C.collared (S \ Z) ↔ x ∈ wide r S T \ wide r Z V := by
  rw [← C.difference H.inside s,mem_sdiff,mem_sdiff,C.extend_mem a H g s v e m,
    and_iff_right (C.extend_to a H g m),and_iff_right m]

end Camera
end
end JFlat.Disk.Unbounded.Shell.Boundary
