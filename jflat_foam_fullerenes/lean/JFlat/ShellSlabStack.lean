/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellSlabClass

/-! Stack two boundary-relative slab isotopies. Both motions extend by
the identity, so their compressed copies meet at a fixed plane. -/
namespace JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab
noncomputable section
open Set Topology Filter
open JFlat.PL (Space Plane atLevel xy)
open JFlat.Disk.Spherical.Fixed (Components atom transfer transfer_at)
open JFlat.Disk.Spherical.Fixed.Ordinary.Cellular
open Sweep
open scoped Classical
variable {S Z U : Set Space} {P : Prescribed.Diagram} {W : Set Plane}
  {A B : Representative P W} {K : Type} [Field K]

variable {x y : Space}

/-- Rescale either half of a concatenation, with offset zero or one. -/
def half (a : ℝ) : Space ≃ₜ Space where
  toFun x := atLevel (xy x) ((a + PL.up x)/2)
  invFun x := atLevel (xy x) (2 * PL.up x - a)
  left_inv := by intro x; ext <;> simp [atLevel,xy,PL.up]; ring
  right_inv := by intro x; ext <;> simp [atLevel,xy,PL.up]
  continuous_toFun := by unfold atLevel xy PL.up; fun_prop
  continuous_invFun := by unfold atLevel xy PL.up; fun_prop

theorem high (a : ℝ) (x : Space) : PL.up (half a x) = (a + PL.up x)/2 := rfl
theorem low (a : ℝ) (x : Space) : PL.up ((half a).symm x) = 2*PL.up x-a := rfl

theorem half_in {a : ℝ} (l : a ∈ Icc (0:ℝ) 1) (m : x ∈ slab) : half a x ∈ slab := by
  change 0 ≤ PL.up x ∧ PL.up x ≤ 1 at m
  change 0 ≤ PL.up (half a x) ∧ PL.up (half a x) ≤ 1
  rw [high]
  constructor <;> linarith [l.1,l.2,m.1,m.2]

theorem affine (a : ℝ) : LinearOn (half a) univ := by
  intro x _ y _ t _
  ext <;> simp [half,atLevel,xy,PL.up,PL.Cone.ray]
  ring

def paste (S T : Set Space) := half 0 '' S ∪ half 1 '' T

theorem contact {T : Set Space} (s : S ⊆ slab) (t : T ⊆ slab) :
    half 0 '' S ∩ half 1 '' T = {x | PL.up x = 1/2 ∧
      atLevel (xy x) 1 ∈ S ∧ atLevel (xy x) 0 ∈ T} := by
  ext x
  constructor
  · rintro ⟨⟨y,h,rfl⟩,z,k,e⟩
    have d := congrArg PL.up e
    rw [high,high] at d
    have m : PL.up y ≤ 1 := (s h).2
    have n : 0 ≤ PL.up z := (t k).1
    have u : PL.up y = 1 := by linarith
    have v : PL.up z = 0 := by linarith
    refine ⟨by rw [high,u]; norm_num,?_,?_⟩
    · rw [← u]
      exact h
    · rw [← e,← v]
      exact k
  · rintro ⟨a,b,c⟩
    exact ⟨⟨_,b,by change atLevel (xy x) ((0+1)/2) = x; rw [zero_add,← a]; rfl⟩,
      ⟨_,c,by change atLevel (xy x) ((1+0)/2) = x; rw [add_zero,← a]; rfl⟩⟩

namespace Isotopy
variable (D E : Isotopy)

def scale (a t : ℝ) := ((half a).symm.trans (D.lift t)).trans (half a)
def pair (t : ℝ) := (D.scale 0 t).trans (E.scale 1 t)

theorem scale_at (a t : ℝ) (x : Space) :
    D.scale a t (half a x) = half a (D.lift t x) := by
  simp [scale]

theorem scale_out (a t : ℝ) (m : 2*PL.up x ≤ a ∨ a+1 ≤ 2*PL.up x) :
    D.scale a t x = x := by
  have e : D.lift t ((half a).symm x) = (half a).symm x := by
    by_cases b : (half a).symm x ∈ slab
    · apply D.lift_fixed
      have h := b.1
      have k := b.2
      change 0 ≤ PL.up ((half a).symm x) at h
      change PL.up ((half a).symm x) ≤ 1 at k
      rw [low] at h k
      unfold Boundary
      rw [low]
      exact m.elim (fun l => .inl (by linarith)) (fun l => .inr (by linarith))
    exact D.lift_out _ b
  exact (congrArg (half a) e).trans ((half a).apply_symm_apply x)

theorem left (t : ℝ) (m : x ∈ slab) :
    D.pair E t (half 0 x) = half 0 (D.lift t x) := by
  rw [pair,Homeomorph.trans_apply,D.scale_at]
  apply E.scale_out
  have u : PL.up (D.lift t x) ≤ 1 :=
    ((D.lift_slab t).subset (mem_image_of_mem _ m)).2
  exact .inl (by rw [high]; linarith)

theorem right (t : ℝ) (m : x ∈ slab) :
    D.pair E t (half 1 x) = half 1 (E.lift t x) := by
  have u : 0 ≤ PL.up x := m.1
  rw [pair,Homeomorph.trans_apply,D.scale_out _ _ (.inr (by rw [high]; linarith)),E.scale_at]

theorem away (t : ℝ) (m : PL.up x ≤ 0 ∨ 1 ≤ PL.up x) : D.pair E t x = x := by
  rw [pair,Homeomorph.trans_apply,
    D.scale_out _ _ (m.imp (fun h => by linarith) (fun h => by linarith))]
  exact E.scale_out _ _ (m.imp (fun h => by linarith) (fun h => by linarith))

theorem slab_iff (t : ℝ) (x : Space) : x ∈ slab ↔ D.pair E t x ∈ slab := by
  have g (z : Space) (m : z ∉ slab) : D.pair E t z = z := by
    apply D.away
    rcases le_total (PL.up z) 0 with h|h
    · exact .inl h
    exact .inr (le_of_not_ge (fun e => m ⟨h,e⟩))
  by_cases m : x ∈ slab
  · refine iff_of_true m ?_
    by_contra n
    exact n ((D.pair E t).injective (g _ n) |>.symm ▸ m)
  rw [g _ m]

private theorem scale_joint (a : ℝ) {f : ℝ → Space ≃ₜ Space}
    (h : Continuous (fun p : ℝ × Space => f p.1 p.2)) :
    Continuous (fun p : ℝ × Space => half a (f p.1 ((half a).symm p.2))) :=
  (half a).continuous.comp (h.comp (continuous_fst.prodMk
    ((half a).symm.continuous.comp continuous_snd)))

private theorem compose_joint (f g : ℝ → Space ≃ₜ Space)
    (u : Continuous (fun p : ℝ × Space => f p.1 p.2))
    (v : Continuous (fun p : ℝ × Space => g p.1 p.2)) :
    Continuous (fun p : ℝ × Space => g p.1 (f p.1 p.2)) :=
  v.comp (continuous_fst.prodMk u)

theorem direct_pair : Continuous (fun p : ℝ × Space => D.pair E p.1 p.2) := by
  have d := scale_joint 0 (f:=D.lift) (continuous_family D.direct)
  have e := scale_joint 1 (f:=E.lift) (continuous_family E.direct)
  exact compose_joint (D.scale 0) (E.scale 1) d e

theorem inverse_pair : Continuous (fun p : ℝ × Space => (D.pair E p.1).symm p.2) := by
  have d := scale_joint 0 (f:=fun t => (D.lift t).symm)
    (continuous_family (f:=fun t => (D.stage t).symm) D.inverse)
  have e := scale_joint 1 (f:=fun t => (E.lift t).symm)
    (continuous_family (f:=fun t => (E.stage t).symm) E.inverse)
  exact compose_joint (fun t => (E.scale 1 t).symm) (fun t => (D.scale 0 t).symm) e d

def stack : Isotopy where
  stage t := (D.pair E t.val).subtype (D.slab_iff E t.val)
  direct := by
    have k := D.direct_pair E
    exact (k.comp (show Continuous (fun p : Time × slab => (p.1.val,p.2.val)) by
      fun_prop)).subtype_mk _
  inverse := by
    have k := D.inverse_pair E
    exact (k.comp (show Continuous (fun p : Time × slab => (p.1.val,p.2.val)) by
      fun_prop)).subtype_mk _
  start x := by
    apply Subtype.ext
    change D.pair E (clip 0).val x.val = x.val
    rw [clip_eq (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩)]
    simp [pair,scale,lift_zero]
  fixed t x a := Subtype.ext
    (D.away E t.val (a.imp (fun l => l.le) (fun l => l.ge)))

theorem lift_stack (m : x ∈ slab) : (D.stack E).lift 1 x = D.pair E 1 x := by
  rw [(D.stack E).lift_in 1 m]
  change D.pair E (clip 1).val x = _
  rw [clip_eq (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)]

theorem bottom (m : x ∈ slab) :
    (D.stack E).lift 1 (half 0 x) = half 0 (D.lift 1 x) :=
  (D.lift_stack E (half_in ⟨le_rfl,zero_le_one⟩ m)).trans (D.left E _ m)

theorem top (m : x ∈ slab) :
    (D.stack E).lift 1 (half 1 x) = half 1 (E.lift 1 x) :=
  (D.lift_stack E (half_in ⟨zero_le_one,le_rfl⟩ m)).trans (D.right E _ m)

end Isotopy
end
end JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab
