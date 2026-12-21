/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.EdgeTrace
import JFlat.Polyhedra
import Mathlib.Algebra.Module.Prod

/-! Splitting a triangular page by an affine inequality. Both
subtriangles include the cut, so the argument works at a tie
and for degenerate faces. -/
namespace JFlat.Disk.Spherical.Fixed.Tri
noncomputable section
open Rays Set

def bary (a b c : XYZ) (r s t : ℝ) := r • a + s • b + t • c
def page (a b c : XYZ) : Set XYZ :=
  {p | ∃ r s t : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ 0 ≤ t ∧ r+s+t = 1 ∧ p = bary a b c r s t}

variable {a b c : XYZ} {r s t : ℝ}

theorem point_eq (a b c : XYZ) (h : r+s+t = 1) :
    bary a b c r s t = PL.affinePoint a (b-a) (c-b) (s+t) t := by
  have k : r = 1-s-t := by linarith
  apply Prod.ext
  · simp [bary,PL.affinePoint,k]; ring
  apply Prod.ext <;> simp [bary,PL.affinePoint,k]
  all_goals ring

theorem as_face (a b c : XYZ) :
    page a b c = PL.face a (b-a) (c-b) true := by
  ext p
  constructor
  · rintro ⟨r,s,t,u,v,w,h,rfl⟩
    exact ⟨s+t,t,⟨by linarith,by linarith⟩,⟨w,by linarith⟩,fun _ => by linarith,
      (point_eq a b c h).symm⟩
  · rintro ⟨s,t,⟨u,v⟩,⟨w,x⟩,m,rfl⟩
    refine ⟨1-s,s-t,t,by linarith,sub_nonneg.mpr (m rfl),w,by ring,?_⟩
    rw [point_eq _ _ _ (by ring),sub_add_cancel]

theorem flat (a b c : XYZ) : PL.Polyhedral (page a b c) := by
  rw [as_face]
  exact .page _ _ _ _

theorem left : a ∈ page a b c := ⟨1,0,0,zero_le_one,le_rfl,le_rfl,by norm_num,by simp [bary]⟩
theorem mid : b ∈ page a b c := ⟨0,1,0,le_rfl,zero_le_one,le_rfl,by norm_num,by simp [bary]⟩
theorem right : c ∈ page a b c := ⟨0,0,1,le_rfl,le_rfl,zero_le_one,by norm_num,by simp [bary]⟩

theorem swap (a b c : XYZ) : page a b c = page b a c := by
  ext p
  constructor <;> rintro ⟨r,s,t,u,v,w,h,rfl⟩ <;>
    exact ⟨s,r,t,v,u,w,by linarith,by rw [bary,bary,add_comm (r • _)]⟩

theorem flip (a b c : XYZ) : page a b c = page a c b := by
  ext p
  constructor <;> rintro ⟨r,s,t,u,v,w,h,rfl⟩ <;>
    exact ⟨r,t,s,u,w,v,by linarith,by unfold bary; ac_rfl⟩

theorem left_split (a b c : XYZ) {k : ℝ} (hk : 0 < k)
    (s₀ : 0 ≤ s) (t₀ : 0 ≤ t) (eq : r+s+t = 1) (u : s ≤ (r+s)*k) :
    bary a b c r s t ∈ page a (mix a b k) c := by
  have f : s / k * k = s := div_mul_cancel₀ _ hk.ne'
  refine ⟨r+s-s/k,s/k,t,sub_nonneg.mpr ((div_le_iff₀ hk).mpr u),
    div_nonneg s₀ hk.le,t₀,by linarith,?_⟩
  rw [bary,bary,mix,smul_add _ _ _,smul_smul,smul_smul,← add_assoc,← add_smul,f]
  rw [show r+s-s/k+s/k*(1-k) = r by linarith]

theorem contained (a b c : XYZ) {k : ℝ} (lo : 0 ≤ k) (hi : k ≤ 1) :
    page a (mix a b k) c ⊆ page a b c := by
  rintro _ ⟨r,s,t,u,v,w,h,rfl⟩
  refine ⟨r+s*(1-k),s*k,t,add_nonneg u (mul_nonneg v (sub_nonneg.mpr hi)),
    mul_nonneg v lo,w,by linarith,?_⟩
  rw [bary,bary,mix,smul_add,smul_smul,smul_smul,← add_assoc,← add_smul]

theorem divide (a b c : XYZ) {k : ℝ} (lo : 0 < k) (hi : k < 1) :
    page a b c = page a (mix a b k) c ∪ page b (mix a b k) c := by
  have e : mix a b k = mix b a (1-k) := by rw [mix,mix,sub_sub_cancel,add_comm]
  apply Subset.antisymm
  · rintro _ ⟨r,s,t,u,v,w,h,rfl⟩
    rcases le_total s ((r+s)*k) with x|x
    · exact Or.inl (left_split _ _ _ lo v w h x)
    · right
      rw [e,bary,add_comm (r • a)]
      exact left_split b a c (r:=s) (s:=r) (t:=t) (sub_pos.mpr hi) u w
        (by linarith) (by linarith)
  · apply union_subset (contained _ _ _ lo.le hi.le)
    rw [e,swap a b c]
    exact contained _ _ _ (sub_nonneg.mpr hi.le) (sub_le_self _ lo.le)

def Linear (f : XYZ → ℝ) := ∀ a b c r s t, r+s+t = 1 →
  f (bary a b c r s t) = r * f a + s * f b + t * f c

variable {F : XYZ → XYZ} {f : XYZ → ℝ}

theorem constant_sign (h : Linear f) (x : 0 ≤ f a) (y : 0 ≤ f b) (z : 0 ≤ f c) :
    ∀ p ∈ page a b c, 0 ≤ f p := by
  rintro _ ⟨r,s,t,u,v,w,e,rfl⟩
  rw [h _ _ _ _ _ _ e]
  exact add_nonneg (add_nonneg (mul_nonneg u x) (mul_nonneg v y)) (mul_nonneg w z)

theorem neg (h : Linear f) : Linear (fun x => -f x) := by
  intro a b c r s t u
  dsimp only
  rw [h _ _ _ _ _ _ u]
  ring

theorem zero_at (h : Linear f) (x : 0 < f a) (y : f b < 0) :
    ∃ k : ℝ, 0 < k ∧ k < 1 ∧ f (mix a b k) = 0 := by
  have p : 0 < f a - f b := by linarith
  let k := f a / (f a - f b)
  have e : k * (f a - f b) = f a := div_mul_cancel₀ _ p.ne'
  refine ⟨k,div_pos x p,(div_lt_one p).mpr (by linarith),?_⟩
  have g := h a b a (1-k) k 0 (by ring)
  rw [bary,zero_smul,add_zero] at g
  rw [mix,g]
  linarith

def FixedSign (f : XYZ → ℝ) (S : Set XYZ) :=
  (∀ x ∈ S, 0 ≤ f x) ∨ (∀ x ∈ S, f x ≤ 0)

theorem other_sign (h : Linear f) (x : f a ≤ 0) (y : f b ≤ 0) (z : f c ≤ 0) :
    FixedSign f (page a b c) :=
  Or.inr fun p hp => neg_nonneg.mp (constant_sign (neg h)
    (neg_nonneg.mpr x) (neg_nonneg.mpr y) (neg_nonneg.mpr z) p hp)

def OnPieces (f : XYZ → ℝ) (F : XYZ → XYZ) (S : Set XYZ) :=
  ∀ x y z, page x y z ⊆ S → FixedSign f (page x y z) → PL.Polyhedral (F '' page x y z)

theorem restrict {S T : Set XYZ} (h : OnPieces f F S) (i : T ⊆ S) : OnPieces f F T :=
  fun x y z q => h x y z (q.trans i)

theorem one_zero (h : Linear f) (x : 0 ≤ f a) (y : f b ≤ 0) (z : f c = 0)
    (g : OnPieces f F (page a b c)) : PL.Polyhedral (F '' page a b c) := by
  rcases x.eq_or_lt with m|m
  · exact g _ _ _ Subset.rfl (other_sign h m.ge y z.le)
  rcases y.eq_or_lt with l|l
  · exact g _ _ _ Subset.rfl (.inl (constant_sign h x l.ge z.ge))
  obtain ⟨k,u,v,e⟩ := zero_at h m l
  rw [divide a b c u v] at g ⊢
  rw [image_union]
  exact .join (g _ _ _ subset_union_left (.inl (constant_sign h x e.ge z.ge)))
    (g _ _ _ subset_union_right (other_sign h y e.le z.le))

theorem cross (h : Linear f) (x : 0 < f a) (y : f b < 0)
    (g : OnPieces f F (page a b c)) : PL.Polyhedral (F '' page a b c) := by
  obtain ⟨k,u,v,e⟩ := zero_at h x y
  rw [divide a b c u v] at g ⊢
  rw [image_union]
  rcases le_total 0 (f c) with t|t
  · refine .join (g _ _ _ subset_union_left (.inl (constant_sign h x.le e.ge t))) ?_
    have d := restrict g subset_union_right
    rw [flip,swap b c] at d ⊢
    exact one_zero h t y.le e d
  · refine .join ?_ (g _ _ _ subset_union_right (other_sign h y.le e.le t))
    have d := restrict g subset_union_left
    rw [flip] at d ⊢
    exact one_zero h x.le t e d

theorem subdivision (h : Linear f) (g : OnPieces f F (page a b c)) :
    PL.Polyhedral (F '' page a b c) := by
  by_cases x : 0 ≤ f a ∧ 0 ≤ f b ∧ 0 ≤ f c
  · exact g _ _ _ Subset.rfl (.inl (constant_sign h x.1 x.2.1 x.2.2))
  by_cases y : f a ≤ 0 ∧ f b ≤ 0 ∧ f c ≤ 0
  · exact g _ _ _ Subset.rfl (other_sign h y.1 y.2.1 y.2.2)
  have k : (0 < f a ∧ f b < 0) ∨ (0 < f b ∧ f a < 0) ∨
      (0 < f a ∧ f c < 0) ∨ (0 < f c ∧ f a < 0) ∨
      (0 < f b ∧ f c < 0) ∨ (0 < f c ∧ f b < 0) := by grind
  rcases k with k|k|k|k|k|k
  · exact cross h k.1 k.2 g
  · rw [swap] at g ⊢
    exact cross h k.1 k.2 g
  · rw [flip] at g ⊢
    exact cross h k.1 k.2 g
  · rw [flip,swap] at g ⊢
    exact cross h k.1 k.2 g
  · rw [swap,flip] at g ⊢
    exact cross h k.1 k.2 g
  · rw [swap,flip,swap] at g ⊢
    exact cross h k.1 k.2 g

end
end JFlat.Disk.Spherical.Fixed.Tri
