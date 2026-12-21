/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellRealization
import Mathlib.Topology.TietzeExtension

/-! A parametrized link is a simple closed curve of *unit directions*.
Tietze extends its coordinates and the inverse independently. Radial
extension then gives continuous maps on the whole ambient space. -/

namespace JFlat.Disk.Unbounded.Shell.Joint.Splice
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.BallMap (size)
open PL.Cone (ray)
open Exhaust Cells
open scoped Classical

namespace Atlas
variable {S T D V M E : Set Space} {x y : Space}

open Spherical.Fixed.Solid (size_pos size_scale)

def extend (f : Space → Space) (v : Space) :=
  size v • f ((size v)⁻¹ • v)

theorem homogeneous (f : Space → Space) (v : Space) (a : ℝ) (h : 0 ≤ a) :
    extend f (a • v) = a • extend f v := by
  rcases h.eq_or_lt with h|h
  · simp [← h,extend,size]
  unfold extend
  rw [size_scale _ h.le,smul_smul,mul_inv_rev,mul_assoc,inv_mul_cancel₀ h.ne',
    mul_one,mul_smul]

theorem unit_value (f : Space → Space) (u : size x = 1) : extend f x = f x := by
  simp [extend,u]

theorem extend_continuous {f : Space → Space} (c : Continuous f) :
    Continuous (extend f) := by
  have cs : Continuous size := by unfold size; fun_prop
  apply continuous_iff_continuousAt.mpr
  intro v
  by_cases h : v = 0
  · subst v
    have k : IsCompact {y : Space | size y = 1} :=
      isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace PL.BallMap.Sphere)
    obtain ⟨b,hb⟩ := (k.insert 0).exists_bound_of_continuousOn c.continuousOn
    have n : size (0 : Space) = 0 := by simp [size]
    have p : extend f 0 = 0 := by simp [extend,n]
    rw [ContinuousAt,p,tendsto_iff_dist_tendsto_zero]
    simp only [dist_zero_right]
    apply squeeze_zero (fun _ => norm_nonneg _) (g := fun y => size y * b)
    · intro y
      rw [extend,norm_smul,Real.norm_eq_abs,abs_of_nonneg (PL.BallMap.nonneg _)]
      apply mul_le_mul_of_nonneg_left _ (PL.BallMap.nonneg _)
      apply hb
      by_cases t : y = 0
      · simp [t]
      right
      exact (size_scale _ (inv_pos.mpr (size_pos t)).le).trans
        (inv_mul_cancel₀ (size_pos t).ne')
    simpa [n] using (cs.tendsto (0:Space)).mul (tendsto_const_nhds (x := b))
  have nz := (size_pos h).ne'
  exact cs.continuousAt.smul (c.continuousAt.comp
    ((cs.continuousAt.inv₀ nz).smul continuousAt_id))

def side (i j : ℕ) := Between (spoke i) (spoke j)
def cycle := side 0 1 ∪ side 1 2 ∪ side 2 0

theorem compact_cycle : IsCompact cycle := by
  have k (i j) : IsCompact (side i j) :=
    isCompact_Icc.image (by unfold ray; fun_prop)
  exact ((k 0 1).union (k 1 2)).union (k 2 0)

theorem unit_cycle : OnSphere cycle := by
  rintro _ ((⟨t,⟨a,b⟩,rfl⟩|⟨t,⟨a,b⟩,rfl⟩)|⟨t,⟨a,b⟩,rfl⟩) <;>
    simp [ray,spoke,size,abs_of_nonneg a,abs_of_nonneg (sub_nonneg.mpr b)]

structure Loop where
  map : Space → Space
  cont : ContinuousOn map cycle
  inj : InjOn map cycle
  unit : ∀ x ∈ cycle, size (map x) = 1

structure Coordinates (L : Loop) where
  f : Space → Space
  g : Space → Space
  cont : Continuous f
  inv : Continuous g
  radial : ∀ v : Space, ∀ a : ℝ, 0 ≤ a → f (a • v) = a • f v
  recover : ∀ v : Space, ∀ a : ℝ, 0 ≤ a → g (a • v) = a • g v
  fromLink : ∀ x ∈ cycle, f (L.map x) = x
  toLink : ∀ x ∈ cycle, g x = L.map x

theorem Loop.coordinates (L : Loop) : Nonempty (Coordinates L) := by
  let : CompactSpace cycle := isCompact_iff_compactSpace.mp compact_cycle
  have e : IsClosedEmbedding (cycle.domRestrict L.map) :=
    L.cont.domRestrict.isClosedEmbedding (fun a b h => Subtype.ext (L.inj a.2 b.2 h))
  obtain ⟨f,h⟩ := ContinuousMap.exists_extension' e
    (⟨Subtype.val,continuous_subtype_val⟩ : ContinuousMap cycle Space)
  obtain ⟨g,k⟩ := ContinuousMap.exists_restrict_eq compact_cycle.isClosed
    (⟨_,L.cont.domRestrict⟩ : ContinuousMap cycle Space)
  refine ⟨extend f,extend g,extend_continuous f.continuous,extend_continuous g.continuous,
    homogeneous f,homogeneous g,?_,?_⟩
  · intro x a
    rw [unit_value _ (L.unit _ a)]
    exact congrFun h ⟨x,a⟩
  intro x a
  rw [unit_value _ (unit_cycle _ a)]
  exact DFunLike.congr_fun k ⟨x,a⟩

def cone (S : Set Space) := {v | ∃ y ∈ S, ∃ t : ℝ, 0 ≤ t ∧ v = t • y}
def Loop.span (L : Loop) (S : Set Space) := cone (L.map '' S)

variable {L : Loop}

theorem Coordinates.fix (c : Coordinates L) (h : S ⊆ cycle) (u : x ∈ L.span S) :
    c.g (c.f x) = x := by
  obtain ⟨_,⟨y,a,rfl⟩,t,b,rfl⟩ := u
  rw [c.radial _ t b,c.fromLink _ (h a),c.recover _ t b,c.toLink _ (h a)]

theorem Coordinates.image (c : Coordinates L) (h : S ⊆ cycle) :
    c.f '' L.span S = cone S := by
  ext x
  constructor
  · rintro ⟨_,⟨_,⟨y,a,rfl⟩,t,b,rfl⟩,rfl⟩
    exact ⟨y,a,t,b,by rw [c.radial _ _ b,c.fromLink _ (h a)]⟩
  rintro ⟨y,a,t,b,rfl⟩
  exact ⟨_,⟨_,⟨_,a,rfl⟩,t,b,rfl⟩,by rw [c.radial _ _ b,c.fromLink _ (h a)]⟩

end Atlas
end
end JFlat.Disk.Unbounded.Shell.Joint.Splice
