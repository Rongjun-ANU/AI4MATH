/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellTruncate
import JFlat.ShellGenericClass

/-! An incoming filling for every actual closed cut. Compress the
part of the same closed foam below its first cut into the unit slab.
The old lower plane becomes the new upper plane. -/

namespace JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab
noncomputable section
open Set Topology
open JFlat.PL (Space Plane atLevel xy)
open JFlat.Disk.Spherical.Fixed (Components atom transfer transfer_at)
open JFlat.Disk.Spherical.Fixed.Ordinary.Cellular
open Sweep
open scoped Classical
variable {S Z T U : Set Space} {P : Prescribed.Diagram} {W : Set Plane}
  {A B : Representative P W} {K : Type} [Field K]

namespace Scene.Incoming
open Straighten
variable {d : ℝ} {F G : WebEnd} {a : Scene} {x : Space}

def raise (h : 0 < d) : Space ≃ₜ Space where
  toFun := PL.axis 1 d⁻¹
  invFun x := atLevel (xy x) ((PL.up x-1)*d)
  left_inv x := by
    ext <;> simp [PL.axis,xy,PL.up,atLevel]
    field_simp
  right_inv x := by
    ext <;> simp [PL.axis,xy,PL.up,atLevel]
    field_simp
    ring
  continuous_toFun := by unfold PL.axis xy atLevel PL.up; fun_prop
  continuous_invFun := by unfold PL.up xy atLevel; fun_prop

theorem wires (h : 0 < d) (p : Wires S) : Wires (raise h '' S) := by
  induction p with
  | nil => rw [image_empty]; exact .nil
  | cons q _ ih =>
    obtain ⟨x,y,rfl⟩ := q
    have e : raise h '' Between x y = Between (raise h x) (raise h y) := by
      rw [Between,Between,image_image]
      apply EqOn.image_eq
      intro s _
      ext <;> simp [raise,PL.axis,PL.Cone.ray,PL.up,xy,atLevel]
      ring
    rw [image_union,e]
    exact .cons ⟨_,_,rfl⟩ ih

def below (h : 0 < d) (S : Set Space) := (raise h '' S) ∩ slab

def part (h : 0 < d) (S Z : Set Space) : Scene :=
  ⟨below h S,below h Z,[],fun _ p => p.2,fun _ p => p.2,by simp⟩

theorem foam (h : 0 < d) {l : List Space} (p : ClosedOn S Z l) : Foam (part h S Z) := by
  refine ⟨Truncate.poly_slab (p.full.axis_image 1 d⁻¹),Truncate.wires_slab (wires h p.graph),
    inter_subset_inter_left slab (image_mono p.singular),?_,List.nodup_nil⟩
  rintro _ ⟨⟨x,u,rfl⟩,_⟩ m
  refine carry (p.neighborhoods _ u) (raise h) ?_ ?_
  · filter_upwards [(raise h).continuous.continuousAt (in_slab m)] with y n
    change y ∈ S ↔ raise h y ∈ raise h '' S ∧ raise h y ∈ slab
    rw [and_iff_left (show raise h y ∈ slab from n),(raise h).injective.mem_set_image]
  · change x ∈ Z ↔ raise h x ∈ raise h '' Z ∧ raise h x ∈ slab
    rw [and_iff_left (show raise h x ∈ slab from ⟨m.1.le,m.2.le⟩),(raise h).injective.mem_set_image]

theorem bound (p : IsCompact S) : ∃ d, ∃ h : 0 < d, ∀ x ∈ below h S, 1/2 < PL.up x := by
  obtain ⟨l,k⟩ := (p.image level).bddBelow
  let d := 2*(|l|+1)
  have h : 0 < d := by unfold d; positivity
  refine ⟨d,h,?_⟩
  rintro _ ⟨⟨x,u,rfl⟩,_⟩
  have j : l ≤ PL.up x := k (mem_image_of_mem _ u)
  change 1/2 < 1 + d⁻¹ * PL.up x
  rw [← div_eq_inv_mul,← sub_lt_iff_lt_add',lt_div_iff₀ h]
  unfold d
  linarith [neg_le_abs l]

def shift (h : 0 < d) (e : OpenPartialHomeomorph Space Space) :
    OpenPartialHomeomorph Space Space where
  toFun x := raise h (e ((slideBy 1).symm x))
  invFun x := slideBy 1 (e.symm ((raise h).symm x))
  source := (slideBy 1).symm ⁻¹' e.source
  target := (raise h).symm ⁻¹' e.target
  map_source' x m := by simpa using e.map_source (show (slideBy 1).symm x ∈ e.source from m)
  map_target' x m := by simpa using e.map_target (show (raise h).symm x ∈ e.target from m)
  left_inv' x m := by simp [e.left_inv (show (slideBy 1).symm x ∈ e.source from m)]
  right_inv' x m := by simp [e.right_inv (show (raise h).symm x ∈ e.target from m)]
  continuousOn_toFun := (raise h).continuous.comp_continuousOn
    (e.continuousOn.comp (slideBy 1).symm.continuous.continuousOn (fun _ m => m))
  continuousOn_invFun := (slideBy 1).continuous.comp_continuousOn
    (e.symm.continuousOn.comp (raise h).symm.continuous.continuousOn (fun _ m => m))
  open_source := e.open_source.preimage (slideBy 1).symm.continuous
  open_target := e.open_target.preimage (raise h).symm.continuous

theorem planeDown (m : x ∈ Straighten.plane true) :
    (slideBy 1).symm x ∈ Straighten.plane false := by
  change 1 - PL.up x = 0 at m
  change PL.up x - 1 = 0
  linarith

theorem planeUp (h : 0 < d) (m : x ∈ Straighten.plane false) :
    raise h x = slideBy 1 x := by
  change PL.up x = 0 at m
  change atLevel (xy x) (1 + d⁻¹ * PL.up x) = atLevel (xy x) (PL.up x + 1)
  rw [m,mul_zero,add_zero,zero_add]

theorem planeSlide (m : x ∈ Straighten.plane false) :
    slideBy 1 x ∈ Straighten.plane true := by
  change PL.up x = 0 at m
  change 1 - (PL.up x + 1) = 0
  rw [m,zero_add,sub_self]

theorem section_at (h : 0 < d) (m : x ∈ Straighten.plane true) :
    x ∈ below h S ↔ (slideBy 1).symm x ∈ S := by
  have e := (planeUp h (planeDown m)).trans ((slideBy 1).apply_symm_apply x)
  rw [below,mem_inter_iff,and_iff_left (zero_mem (b:=true) m),in_image,
    show (raise h).symm x = (slideBy 1).symm x from (raise h).symm_apply_eq.mpr e.symm]

theorem top (p : GenericPlane false S Z F) (h : 0 < d) :
    GenericAt true (part h S Z) F := by
  let e := shift h p.e
  have b : e '' Straighten.plane true = Straighten.plane true := by
    ext x
    constructor
    · rintro ⟨y,m,rfl⟩
      have v : p.e ((slideBy 1).symm y) ∈ Straighten.plane false :=
        p.base ▸ mem_image_of_mem p.e (planeDown m)
      change raise h _ ∈ _
      rw [planeUp h v]
      exact planeSlide v
    · intro m
      have v := planeDown m
      rw [← p.base] at v
      obtain ⟨y,k,u⟩ := v
      refine ⟨slideBy 1 y,planeSlide k,?_⟩
      change raise h (p.e ((slideBy 1).symm (slideBy 1 y))) = _
      rw [Homeomorph.symm_apply_apply,u,planeUp h (planeDown m),Homeomorph.apply_symm_apply]
  have u {T : Set Space} (k : ∀ y ∈ p.e.source,
      p.e y ∈ T ↔ p.e (point false y 0) ∈ T)
      (y : Space) (m : y ∈ e.source) (n : e y ∈ slab) :
      e y ∈ below h T ↔ e (point true y 0) ∈ below h T := by
    have j : e (point true y 0) ∈ Straighten.plane true := b ▸ mem_image_of_mem e
      (show point true y 0 ∈ Straighten.plane true from point_depth true y 0)
    rw [below,mem_inter_iff,mem_inter_iff,and_iff_left n,and_iff_left (zero_mem (b:=true) j)]
    change raise h (p.e ((slideBy 1).symm y)) ∈ _ ↔
      raise h (p.e ((slideBy 1).symm (point true y 0))) ∈ _
    rw [(raise h).injective.mem_set_image,(raise h).injective.mem_set_image]
    have l : (slideBy 1).symm (point true y 0) = point false ((slideBy 1).symm y) 0 := by
      simp [slideBy,Straighten.point,xy,PL.up,atLevel]
    rw [l]
    exact k _ m
  refine pairChart_iff.mp ⟨⟨e,fun _ m => p.domain (planeDown m),b,?_,u p.body,u p.seam⟩⟩
  intro y m
  exact ⟨(section_at h m).trans (p.sections _ (planeDown m)).1,
    (section_at h m).trans (p.sections _ (planeDown m)).2⟩

theorem floor (h : 0 < d) {l : List Space} (p : ClosedOn S Z l)
    (m : ∀ x ∈ below h S, 1/2 < PL.up x) : EdgeAt false (part h S Z) emptyEnd := by
  have j {T : Set Space} (i : T ⊆ S) : Collar false (1/2) (below h T) ∅ := by
    intro x _ v
    exact ⟨fun b => ((m x ⟨image_mono i b.1,b.2⟩).not_ge v).elim,fun a => a.elim⟩
  exact ⟨1/2,by norm_num,by norm_num,j Subset.rfl,j p.singular⟩

end Scene.Incoming

namespace WebObject
open Scene.Incoming
variable {a : Scene} {G H : Oriented}

def Admits (G : Oriented) := Nonempty (Arrow empty G)

theorem incoming (p : Scene.ClosedCut a G.forget.val H.forget.val) : Admits G := by
  obtain ⟨S,Z,k,_,_,⟨m⟩,_⟩ := p
  obtain ⟨d,h,i⟩ := bound k.compact
  have t : InSlab empty G (part h S Z) :=
    ⟨foam h k,Scene.Straighten.generic (Scene.Incoming.floor h k i),top m h⟩
  exact ⟨t.arrow⟩

theorem admit_empty : Admits empty := ⟨Arrow.identity empty⟩

theorem Admits.next (p : Admits G) (V : Arrow G H) : Admits H :=
  p.elim fun C => ⟨Arrow.comp V C⟩

theorem closed_iff {V : Arrow G H} (m : Arrow.Represents a V) :
    Scene.ClosedCut a G.forget.val H.forget.val ↔ Admits G :=
  ⟨fun p => incoming (G:=G) (H:=H) p,fun p => (Arrow.closed p.some m).closed⟩

end WebObject

end
end JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab
