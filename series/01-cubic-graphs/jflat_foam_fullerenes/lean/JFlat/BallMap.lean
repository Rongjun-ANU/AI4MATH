/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.CapDisk
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.LinearMap.Defs

/-! Extend an identification of the boundary of a polyhedral ball
radially. This handles the extension after the web has been matched. -/
namespace JFlat.PL.BallMap
noncomputable section
open Topology Set

def size (x : Space) := |x.1| + |x.2.1| + |x.2.2|
abbrev Sphere := {x : Space // size x = 1}
abbrev Ball := {x : Space // size x ≤ 1}
abbrev Rays := Sphere × Segment ℝ

theorem nonneg (x : Space) : 0 ≤ size x :=
  add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)

instance : CompactSpace Sphere := by
  have h : IsCompact (Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  suffices k : IsCompact {x : Space | size x = 1} from isCompact_iff_compactSpace.mp k
  apply h.of_isClosed_subset (isClosed_eq (by unfold size; fun_prop) continuous_const)
  intro p eq
  change |p.1| + |p.2.1| + |p.2.2| = 1 at eq
  exact ⟨abs_le.mp (by linarith [abs_nonneg p.2.1,abs_nonneg p.2.2]),
    abs_le.mp (by linarith [abs_nonneg p.1,abs_nonneg p.2.2]),
    abs_le.mp (by linarith [abs_nonneg p.1,abs_nonneg p.2.1])⟩

def tip (x y : Rays) := x = y ∨ (x.2.val = 0 ∧ y.2.val = 0)

def scale (s : ℝ) (x : Space) : Space := (s*x.1,s*x.2.1,s*x.2.2)
def path (h : Sphere ≃ₜ Sphere) (x : Rays) := scale x.2.val (h x.1).val

theorem radius (h : Sphere ≃ₜ Sphere) (x : Rays) : size (path h x) = x.2.val := by
  unfold path size scale
  simp only [abs_mul,abs_of_nonneg x.2.property.1,← mul_add]
  change x.2.val * size (h x.1).val = x.2.val
  rw [(h x.1).property,mul_one]

theorem contact (h : Sphere ≃ₜ Sphere) (x y : Rays) : path h x = path h y ↔ tip x y := by
  constructor
  · intro eq
    have e : x.2.val = y.2.val := by rw [← radius h x,← radius h y,eq]
    by_cases hz : x.2.val = 0
    · exact Or.inr ⟨hz,e.symm.trans hz⟩
    simp only [path,scale,Prod.mk.injEq,← e] at eq
    exact Or.inl (Prod.ext (h.injective (Subtype.ext
      (Prod.ext (mul_left_cancel₀ hz eq.1) (Prod.ext (mul_left_cancel₀ hz eq.2.1)
        (mul_left_cancel₀ hz eq.2.2))))) (Subtype.ext e))
  · rintro (rfl|⟨a,b⟩)
    · rfl
    · simp [path,scale,a,b]

theorem onto (h : Sphere ≃ₜ Sphere) (x : Ball) : ∃ z : Rays, path h z = x.val := by
  have nn := nonneg x.val
  by_cases zero : size x.val = 0
  · have a : x.val.1 = 0 := abs_eq_zero.mp (by
      unfold size at zero; linarith [abs_nonneg x.val.1,abs_nonneg x.val.2.1,abs_nonneg x.val.2.2])
    have b : x.val.2.1 = 0 := abs_eq_zero.mp (by
      unfold size at zero; linarith [abs_nonneg x.val.1,abs_nonneg x.val.2.1,abs_nonneg x.val.2.2])
    have c : x.val.2.2 = 0 := abs_eq_zero.mp (by
      unfold size at zero; linarith [abs_nonneg x.val.1,abs_nonneg x.val.2.1,abs_nonneg x.val.2.2])
    let r : Sphere := ⟨(1,0,0),by simp [size]⟩
    exact ⟨(r,⟨0,le_rfl,zero_le_one⟩),by simp [path,scale,Prod.ext_iff,a,b,c]⟩
  let r : Sphere := ⟨(x.val.1/size x.val,x.val.2.1/size x.val,x.val.2.2/size x.val),by
    change |x.val.1/size x.val| + |x.val.2.1/size x.val| + |x.val.2.2/size x.val| = 1
    simp only [abs_div,abs_of_nonneg nn,← add_div]
    exact div_self zero⟩
  refine ⟨(h.symm r,⟨size x.val,nn,x.property⟩),?_⟩
  simp [path,scale,r,mul_div_cancel₀ _ zero]

def chart (h : Sphere ≃ₜ Sphere) : Quot tip → Ball := fun x =>
  ⟨sew (path h) (contact h) x,by
    induction x using Quot.inductionOn with
    | _ p => change size (path h p) ≤ 1; rw [radius]; exact p.2.property.2⟩

def model (h : Sphere ≃ₜ Sphere) : Quot tip ≃ₜ Ball := by
  have bi : Function.Bijective (chart h) := by
    refine ⟨fun _ _ eq => (sew (path h) (contact h)).injective (congrArg Subtype.val eq),?_⟩
    intro x
    obtain ⟨z,e⟩ := onto h x
    exact ⟨Quot.mk _ z,Subtype.ext e⟩
  apply Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective (chart h) bi)
  have c : Continuous (path h) := by unfold path scale; fun_prop
  exact (closed_sew c (contact h)).continuous.subtype_mk _

def extend (h : Sphere ≃ₜ Sphere) : Ball ≃ₜ Ball :=
  (model (Homeomorph.refl Sphere)).symm.trans (model h)

def ray (x : Sphere) (s : Segment ℝ) : Ball :=
  model (Homeomorph.refl Sphere) (Quot.mk _ (x,s))

theorem on_ray (h : Sphere ≃ₜ Sphere) (x : Sphere) (s : Segment ℝ) :
    (extend h (ray x s)).val = scale s.val (h x).val := by
  unfold extend ray
  rw [Homeomorph.trans_apply,Homeomorph.symm_apply_apply]
  rfl

def boundary (x : Sphere) : Ball := ⟨x.val,x.property.le⟩

theorem on_sphere (h : Sphere ≃ₜ Sphere) (x : Sphere) : extend h (boundary x) = boundary (h x) := by
  let one : Segment ℝ := ⟨1,zero_le_one,le_rfl⟩
  have e : boundary x = ray x one := by
    apply Subtype.ext
    change x.val = scale 1 x.val
    simp [scale]
  rw [e]
  apply Subtype.ext
  rw [on_ray]
  simp [one,scale,boundary]

/-- An affine formula Lx + c on a facet given by u(x)=1 extends
on its entire cone by the linear formula Lx + u(x)c. -/
theorem on_sector (h : Sphere ≃ₜ Sphere) (S : Set Sphere) (L : Space →ₗ[ℝ] Space)
    (u : Space →ₗ[ℝ] ℝ) (c : Space) (facet : ∀ x ∈ S, u x.val = 1)
    (aff : ∀ x ∈ S, (h x).val = L x.val + c) (x : Sphere) (hx : x ∈ S) (s : Segment ℝ) :
    (extend h (ray x s)).val = L (ray x s).val + u (ray x s).val • c := by
  have e : (ray x s).val = s.val • x.val := rfl
  rw [on_ray,aff x hx,e,map_smul,map_smul,facet x hx,smul_eq_mul,mul_one]
  exact smul_add s.val (L x.val) c

/-- A prescribed trace is carried to exactly its new position. -/
theorem transport {X : Type} [TopologicalSpace X] [CompactSpace X]
    {f : X → Ball} (c : Continuous f) (i : Function.Injective f)
    (A : Set Sphere) (tr : ∀ z, boundary z ∈ range f ↔ z ∈ A)
    (h : Sphere ≃ₜ Sphere) :
    IsClosedEmbedding (extend h ∘ f) ∧
    ∀ z, boundary z ∈ range (extend h ∘ f) ↔ z ∈ h '' A := by
  refine ⟨((extend h).continuous.comp c).isClosedEmbedding ((extend h).injective.comp i),?_⟩
  intro z
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨h.symm z,(tr _).mp ⟨x,?_⟩,h.apply_symm_apply z⟩
    apply (extend h).injective
    rw [on_sphere,h.apply_symm_apply]
    exact hx
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨x,e⟩ := (tr y).mpr hy
    exact ⟨x,by rw [Function.comp_apply,e,on_sphere]⟩

end
end JFlat.PL.BallMap
