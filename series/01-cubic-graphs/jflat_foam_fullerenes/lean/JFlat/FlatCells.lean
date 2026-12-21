/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.AffinePages

namespace JFlat.Disk.Spherical.Radial.Affine
noncomputable section
open Set Rays
variable {b : Block} {a : Table} {x : Coeff} {i j k : ℕ}

theorem horizontal (r : Ready a b) (e : b.keys = [i,j,k])
    (ord : b.keys.Pairwise (· < ·)) (level : b.lo = b.hi) :
    PL.Polyhedral (Rays.collapse a '' Closed a b) := by
  let l : ℝ := b.lo
  have lt : 0 < l := by unfold l; exact_mod_cast r.1
  have le : l ≤ b.hi := by unfold l; exact_mod_cast level.le
  rw [e] at ord
  simp at ord
  have ij : i ≠ j := by omega
  have ik : i ≠ k := by omega
  have jk : j ≠ k := by omega
  have eq : Closed a b = hull (atRay i l) (atRay j l) (atRay k l) := by
    refine Subset.antisymm ?_ (inside (vertex r (by simp [e]) le_rfl le)
      (vertex r (by simp [e]) le_rfl le) (vertex r (by simp [e]) le_rfl le))
    intro x hx
    obtain ⟨p,_,lo,hi,z⟩ := closed_iff.mp hx
    have h := sum_keys r hx
    simp [e,ij,ik,jk] at h
    have l' : l = (b.hi:ℝ) := by unfold l; exact_mod_cast level
    have s : x i + x j + x k = l := by unfold l at *; linarith
    refine ⟨x i / l,x j / l,x k / l,div_nonneg (p i) lt.le,div_nonneg (p j) lt.le,
      div_nonneg (p k) lt.le,?_,?_⟩
    · rw [← add_div,← add_div,s,div_self lt.ne']
    funext t
    by_cases ti : t = i
    · subst t; simp [combination,atRay,ij,ik,div_mul_cancel₀ _ lt.ne']
    by_cases tj : t = j
    · subst t; simp [combination,atRay,ti,jk,div_mul_cancel₀ _ lt.ne']
    by_cases tk : t = k
    · subst t; simp [combination,atRay,ti,tj,div_mul_cancel₀ _ lt.ne']
    simp [combination,atRay,ti,tj,tk,z t (by simp [e,ti,tj,tk])]
  rw [eq]
  exact triangular _ _ _ _

/-- Split the radial wall along its diagonal, from the low end of i
to the high end of j. The two coefficient sums are adjacent integers. -/
theorem vertical (r : Ready a b) (e : b.keys = [i,j]) (ij : i ≠ j)
    (level : b.hi = b.lo+1) : PL.Polyhedral (Rays.collapse a '' Closed a b) := by
  let l : ℝ := b.lo
  let h : ℝ := b.hi
  have lp : 0 < l := by unfold l; exact_mod_cast r.1
  have ht : h = l+1 := by unfold h l; exact_mod_cast level
  have le : l ≤ h := by linarith
  have hp := lp.trans_le le
  have low (t : ℕ) (v : t ∈ b.keys) : atRay t l ∈ Closed a b := vertex r v le_rfl le
  have high (t : ℕ) (v : t ∈ b.keys) : atRay t h ∈ Closed a b := vertex r v le le_rfl
  have eq : Closed a b =
      hull (atRay i l) (atRay j l) (atRay j h) ∪ hull (atRay i l) (atRay i h) (atRay j h) := by
    have vi : i ∈ b.keys := by simp [e]
    have vj : j ∈ b.keys := by simp [e]
    refine Subset.antisymm ?_ (union_subset (inside (low i vi) (low j vj) (high j vj))
      (inside (low i vi) (high i vi) (high j vj)))
    intro x hx
    obtain ⟨pos,_,lo,hi,z⟩ := closed_iff.mp hx
    let u := h-radius a x
    let v := radius a x-l
    have up : 0 ≤ u := sub_nonneg.mpr hi
    have vp : 0 ≤ v := sub_nonneg.mpr lo
    have uv : u+v = 1 := by unfold u v; linarith
    have ht' := sum_keys r hx
    simp [e,ij] at ht'
    have total : u*l + v*h = x i+x j := by
      unfold u v
      rw [ht]
      linarith
    by_cases cmp : x i ≤ u*l
    · left
      let t := x i / l
      have et : t*l = x i := div_mul_cancel₀ _ lp.ne'
      have t0 : 0 ≤ t := div_nonneg (pos _) lp.le
      have tu : t ≤ u := (div_le_iff₀ lp).mpr cmp
      refine ⟨t,u-t,v,t0,sub_nonneg.mpr tu,vp,by linarith,?_⟩
      funext n
      by_cases ni : n = i
      · subst n; simp [combination,atRay,ij,et]
      by_cases nj : n = j
      · subst n; simp [combination,atRay,ni]; linarith
      simp [combination,atRay,ni,nj,z n (by simp [e,ni,nj])]
    · right
      let t := x j / h
      have et : t*h = x j := div_mul_cancel₀ _ hp.ne'
      have t0 : 0 ≤ t := div_nonneg (pos _) hp.le
      have tv : t ≤ v := (div_le_iff₀ hp).mpr (by linarith)
      refine ⟨u,v-t,t,up,sub_nonneg.mpr tv,t0,by linarith,?_⟩
      funext n
      by_cases ni : n = i
      · subst n; simp [combination,atRay,ij]; linarith
      by_cases nj : n = j
      · subst n; simp [combination,atRay,ni,et]
      simp [combination,atRay,ni,nj,z n (by simp [e,ni,nj])]
  rw [eq,image_union]
  exact .join (triangular _ _ _ _) (triangular _ _ _ _)

theorem flat {ts : Web} (ok : valid a ts = true) (h : b.sane ts = true) :
    PL.Polyhedral (Rays.collapse a '' Closed a b) := by
  obtain ⟨ord,_,sz,_⟩ := sizes h
  rcases sz with ⟨n,l⟩|⟨n,l⟩
  · obtain ⟨i,j,k,e⟩ := List.length_eq_three.mp n
    exact horizontal (ready ok h) e ord l
  · obtain ⟨i,j,e⟩ := List.length_eq_two.mp n
    rw [e] at ord
    simp at ord
    exact vertical (ready ok h) e (by omega) l

end
end JFlat.Disk.Spherical.Radial.Affine
