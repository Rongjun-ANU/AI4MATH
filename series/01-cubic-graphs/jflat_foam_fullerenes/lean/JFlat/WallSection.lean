/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.EdgeTrace
import JFlat.AffinePages

namespace JFlat.Disk.Spherical.Fixed
noncomputable section
open Set Rays Radial Radial.Affine
variable {a : Table} {b : Block} {r : ℝ} {i j : ℕ}

def dilate (r : ℝ) (v : Set XYZ) := (fun y => r • y) '' v
def fiber (a : Table) (b : Block) (r : ℝ) : Set XYZ :=
  {p | ∃ x ∈ Closed a b, radius a x = r ∧ Rays.collapse a x = p}

theorem spike (h : i < a.size) (r : ℝ) :
    Rays.collapse a (atRay i r) = r • point (ray a i) := by
  simp [Rays.collapse,atRay,ite_mul,h,point]

def between (i j : ℕ) (r t : ℝ) :=
  combination (atRay i r) (atRay j r) (atRay i r) (1-t) t 0

theorem between_image (hi : i < a.size) (hj : j < a.size) (r t : ℝ) :
    Rays.collapse a (between i j r t) =
      r • mix (point (ray a i)) (point (ray a j)) t := by
  unfold between
  rw [collapse_mix _ _ _ _ _ _ _ (by ring),spike hi,spike hj]
  ext <;> simp [PL.affinePoint,mix] <;> ring

theorem two_keys (h : Ready a b) (e : b.keys = [i,j]) (ij : i ≠ j)
    (l : (b.lo:ℝ) ≤ r) (u : r ≤ b.hi) :
    fiber a b r = dilate r (line (ray a i,ray a j)) := by
  have fi : i ∈ b.keys := by simp [e]
  have fj : j ∈ b.keys := by simp [e]
  have hi := h.2.2.2.2 i fi
  have hj := h.2.2.2.2 j fj
  have hp : 0 < r := lt_of_lt_of_le (by exact_mod_cast h.1) l
  ext p
  constructor
  · rintro ⟨x,hx,ex,rfl⟩
    have m := sum_keys h hx
    simp [e,ij,ex] at m
    have pos := (closed_iff.mp hx).1
    let t := x j / r
    have tj : t*r = x j := div_mul_cancel₀ _ hp.ne'
    have ti : (1-t)*r = x i := by linarith
    have eq : x = between i j r t := by
      funext k
      by_cases u : k = i
      · subst k; simp [between,combination,atRay,ij,ti]
      by_cases v : k = j
      · subst k; simp [between,combination,atRay,u,tj]
      simp [between,combination,atRay,u,v,
        (closed_iff.mp hx).2.2.2.2 k (by simp [e,u,v])]
    refine ⟨_,⟨t,⟨div_nonneg (pos j) hp.le,(div_le_iff₀ hp).mpr (by linarith [pos i])⟩,rfl⟩,?_⟩
    rw [eq]; exact (between_image hi hj _ _).symm
  · rintro ⟨_,⟨t,⟨lt,ut⟩,rfl⟩,rfl⟩
    have vi := vertex h fi l u
    have vj := vertex h fj l u
    refine ⟨between i j r t,inside vi vj vi
      ⟨1-t,t,0,sub_nonneg.mpr ut,lt,le_rfl,by ring,rfl⟩,?_,between_image hi hj _ _⟩
    simp only [radius,between,combination,Finset.sum_add_distrib,← Finset.mul_sum]
    simp [atRay,hi,hj]
    ring

end
end JFlat.Disk.Spherical.Fixed
