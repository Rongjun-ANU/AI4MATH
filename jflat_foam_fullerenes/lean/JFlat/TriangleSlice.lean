/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.EulerEdge

namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep
noncomputable section
open Rays Set Filter Topology
open scoped Classical

/-! Put the three distinct heights in increasing order. For a
level y write β for its relative height and λ for that of the
middle vertex. The middle barycentric coordinate ranges over
(0, min (β/λ) ((1−β)/(1−λ))). -/

open Tri Sewn.Film

def region (a b c : XYZ) : Piece :=
  {x | ∃ r s t : ℝ, 0 < r ∧ 0 < s ∧ 0 < t ∧ r+s+t = 1 ∧ x = bary a b c r s t}

theorem rotate (a b c : XYZ) : region a b c = region b c a := by
  ext x
  constructor
  · rintro ⟨u,v,w,p,q,r,k,rfl⟩
    exact ⟨v,w,u,q,r,p,by linarith,by unfold bary; ac_rfl⟩
  · rintro ⟨u,v,w,p,q,r,k,rfl⟩
    exact ⟨w,u,v,r,p,q,by linarith,by unfold bary; ac_rfl⟩

theorem swap (a b c : XYZ) : region a b c = region b a c := by
  ext x
  constructor <;> rintro ⟨u,v,w,p,q,r,k,rfl⟩ <;>
    exact ⟨v,u,w,q,p,r,by linarith,by unfold bary; ac_rfl⟩

variable {a b c : XYZ} {t : ℝ}

theorem flip (d : Independent a b c) : Independent b a c := by
  intro u v w h m
  have k := d v u w (by linarith) (by rw [bary,← m,bary]; ac_rfl)
  exact ⟨k.2.1,k.1,k.2.2⟩

theorem ne (d : Independent a b c) : a ≠ b := by
  rintro rfl
  have h := (d 1 (-1) 0 (by norm_num) (by simp [bary])).1
  norm_num at h

theorem ordered (d : Independent a b c) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ u v w : XYZ, Independent u v w ∧ region a b c = region u v w ∧
      height t u < height t v ∧ height t v < height t w := by
  filter_upwards [separates (ne d),separates (ne d.rotate),separates (ne d.rotate.rotate)]
    with t x y z
  rcases lt_or_gt_of_ne x with i|i
  · rcases lt_or_gt_of_ne y with j|j
    · exact ⟨a,b,c,d,rfl,i,j⟩
    · rcases lt_or_gt_of_ne z with k|k
      · exact ⟨c,a,b,d.rotate.rotate,(rotate _ _ _).symm,k,i⟩
      · exact ⟨a,c,b,(flip d.rotate).rotate.rotate,(rotate a b c).trans ((swap b c a).trans
          (rotate a c b).symm),k,j⟩
  · rcases lt_or_gt_of_ne z with k|k
    · rcases lt_or_gt_of_ne y with j|j
      · exact ⟨b,c,a,d.rotate,rotate _ _ _,j,k⟩
      · exact ⟨c,b,a,flip d.rotate,(rotate _ _ _).trans (swap _ _ _),j,i⟩
    · exact ⟨b,a,c,flip d,swap _ _ _,i,k⟩

def sectionPoint (a b c : XYZ) (l u s : ℝ) :=
  bary a b c (1-u-(1-l)*s) s (u-l*s)

theorem interpolate (a b c : XYZ) (l u s v : ℝ) :
    sectionPoint a b c l u (v*s) =
      (1-v) • sectionPoint a b c l u 0 + v • sectionPoint a b c l u s := by
  apply Prod.ext
  · simp [sectionPoint,bary]; ring
  apply Prod.ext <;> simp [sectionPoint,bary] <;> ring

theorem ends (d : Independent a b c) (l u : ℝ) {m : ℝ} (p : 0 < m) :
    sectionPoint a b c l u 0 ≠ sectionPoint a b c l u m := by
  intro e
  have k : bary a b c ((1-l)*m) (-m) (l*m) = 0 := by
    rw [← sub_self (sectionPoint a b c l u m),← e]
    conv_rhs => rhs; rw [e]
    apply Prod.ext
    · simp [sectionPoint,bary]; ring
    apply Prod.ext <;> simp [sectionPoint,bary] <;> ring
  exact p.ne' (neg_eq_zero.mp (d _ _ _ (by ring) k).2.1)

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep
