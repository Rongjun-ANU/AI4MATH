/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.Blocks
namespace JFlat.Disk.Spherical.Radial
noncomputable section
open Set Rays
variable {b : Block} {a : Table} {ts : Web} {x y : Coeff}

def mix (x y : Coeff) (t : ℝ) : Coeff := fun i => (1-t)*x i + t*y i

theorem mix_level (x y : Coeff) (a : Table) (t : ℝ) :
    radius a (mix x y t) = (1-t)*radius a x + t*radius a y := by
  simp only [radius,mix,Finset.sum_add_distrib,Finset.mul_sum]

theorem weak_mix {p q m t : ℝ} (l : 0 ≤ t) (r : t ≤ 1) (u : p ≤ m) (v : q ≤ m) :
    (1-t)*p + t*q ≤ m := by
  have h := add_le_add (mul_le_mul_of_nonneg_left u (sub_nonneg.mpr r))
    (mul_le_mul_of_nonneg_left v l)
  linarith

theorem strong_mix {p q m t : ℝ} (l : 0 < t) (r : t ≤ 1) (u : p ≤ m) (v : q < m) :
    (1-t)*p + t*q < m := by
  have h := add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left u (sub_nonneg.mpr r))
    (mul_lt_mul_of_pos_left v l)
  linarith

theorem internal (h : x ∈ Closed a b) (k : Inner a b y) {t : ℝ} (l : 0 < t) (r : t ≤ 1) :
    Inner a b (mix x y t) := by
  obtain ⟨px,qx,lx,hx,zx⟩ := closed_iff.mp h
  obtain ⟨py,qy,ly,hy,zy⟩ := closed_iff.mp k.1
  refine ⟨closed_iff.mpr ⟨fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr r) (px i))
    (mul_nonneg l.le (py i)),fun i => weak_mix l.le r (qx i) (qy i),?_,?_,?_⟩,?_,?_⟩
  · rw [mix_level]
    linarith [weak_mix l.le r (neg_le_neg lx) (neg_le_neg ly)]
  · rw [mix_level]
    exact weak_mix l.le r hx hy
  · intro i hi
    simp [mix,zx i hi,zy i hi]
  · exact fun i hi => add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr r) (px i))
      (mul_pos l (k.2.1 i hi))
  · rcases k.2.2 with eq|⟨p,q⟩
    · exact Or.inl eq
    right
    rw [mix_level]
    exact ⟨by linarith [strong_mix l r (neg_le_neg lx) (neg_lt_neg p)],strong_mix l r hx q⟩

theorem to_center {S : Set XYZ} (h : x ∈ Closed a b) (v : Rays.collapse a x ∈ S)
    (c : Ready a b) (inside : ∀ z, Inner a b z → Rays.collapse a z ∈ S) :
    connectedComponentIn S (Rays.collapse a x) = connectedComponentIn S (Rays.collapse a (center b)) := by
  let path := Rays.collapse a ∘ mix x (center b)
  have cont : Continuous path := by
    apply (continuous_collapse a).comp
    unfold mix
    fun_prop
  have k : mix x (center b) 0 = x := by funext i; simp [mix]
  have m : mix x (center b) 1 = center b := by funext i; simp [mix]
  have sub : path '' Icc (0:ℝ) 1 ⊆ S := by
    rintro _ ⟨t,⟨lo,hi⟩,rfl⟩
    rcases lo.eq_or_lt with rfl|lt
    · simpa only [path,Function.comp_apply,k] using v
    · exact inside _ (internal h (central c) lt hi)
  have h0 : Rays.collapse a x ∈ path '' Icc (0:ℝ) 1 :=
    ⟨0,⟨le_rfl,zero_le_one⟩,congrArg (Rays.collapse a) k⟩
  have h1 : Rays.collapse a (center b) ∈ path '' Icc (0:ℝ) 1 :=
    ⟨1,⟨zero_le_one,le_rfl⟩,congrArg (Rays.collapse a) m⟩
  exact connectedComponentIn_eq
    ((isPreconnected_Icc.image _ cont.continuousOn).subset_connectedComponentIn h0 sub h1)
end
end JFlat.Disk.Spherical.Radial
