/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.Blocks
import JFlat.GlobalPL

/-! Triangles of the sphere and radial trapezoids are polyhedral
in the same sense as the collared templates of GlobalPL. -/
namespace JFlat.Disk.Spherical.Radial.Affine
noncomputable section
open Set Rays
variable {b : Block} {a : Table} {x y z : Coeff}

def atRay (i : ℕ) (t : ℝ) : Coeff := fun j => if j = i then t else 0
def combination (x y z : Coeff) (r s t : ℝ) : Coeff := fun i => r*x i + s*y i + t*z i
def hull (x y z : Coeff) : Set Coeff := {v | ∃ r s t : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ 0 ≤ t ∧
  r+s+t = 1 ∧ combination x y z r s t = v}

theorem collapse_mix (a : Table) (x y z : Coeff) (r s t : ℝ) (e : r+s+t = 1) :
    Rays.collapse a (combination x y z r s t) =
    PL.affinePoint (Rays.collapse a x) (Rays.collapse a y - Rays.collapse a x)
      (Rays.collapse a z - Rays.collapse a y) (s+t) t := by
  have f (i : ℕ) (j : ℝ) : combination x y z r s t i * j =
      r * (x i*j) + s * (y i*j) + t * (z i*j) := by unfold combination; ring
  have u : r = 1 - s - t := by linarith
  simp only [Rays.collapse,f,Finset.sum_add_distrib,← Finset.mul_sum,PL.affinePoint,
    Prod.fst_sub,Prod.snd_sub,Prod.mk.injEq]
  rw [u]
  constructor
  · ring
  · constructor <;> ring

theorem triangular (a : Table) (x y z : Coeff) :
    PL.Polyhedral (Rays.collapse a '' hull x y z) := by
  let f := Rays.collapse a
  have e : f '' hull x y z = PL.face (f x) (f y - f x) (f z - f y) true := by
    ext p
    constructor
    · rintro ⟨_,⟨r,s,t,hr,hs,ht,eq,rfl⟩,rfl⟩
      exact ⟨s+t,t,⟨by linarith,by linarith⟩,⟨ht,by linarith⟩,
        fun _ => by linarith,(collapse_mix a x y z r s t eq).symm⟩
    · rintro ⟨s,t,⟨_,hu⟩,⟨ht,_⟩,hle,rfl⟩
      refine ⟨_,⟨1-s,s-t,t,sub_nonneg.mpr hu,sub_nonneg.mpr (hle rfl),ht,by ring,rfl⟩,?_⟩
      rw [show f = Rays.collapse a from rfl,collapse_mix _ _ _ _ _ _ _ (by ring),sub_add_cancel]
  change PL.Polyhedral (f '' _)
  rw [e]
  exact .page _ _ _ _

theorem weighted {r s t p q u m : ℝ} (l : 0 ≤ r) (k : 0 ≤ s) (j : 0 ≤ t)
    (e : r+s+t = 1) (v : p ≤ m) (w : q ≤ m) (h : u ≤ m) : r*p+s*q+t*u ≤ m := by
  calc
    _ ≤ r*m+s*m+t*m := add_le_add (add_le_add (mul_le_mul_of_nonneg_left v l)
      (mul_le_mul_of_nonneg_left w k)) (mul_le_mul_of_nonneg_left h j)
    _ = m := by rw [← add_mul,← add_mul,e,one_mul]

theorem inside (hx : x ∈ Closed a b) (hy : y ∈ Closed a b) (hz : z ∈ Closed a b) :
    hull x y z ⊆ Closed a b := by
  obtain ⟨px,qx,lx,ux,zx⟩ := closed_iff.mp hx
  obtain ⟨py,qy,ly,uy,zy⟩ := closed_iff.mp hy
  obtain ⟨pz,qz,lz,uz,zz⟩ := closed_iff.mp hz
  rintro _ ⟨r,s,t,l,k,j,e,rfl⟩
  have eq : radius a (combination x y z r s t) =
      r * radius a x + s * radius a y + t * radius a z := by
    simp only [radius,combination,Finset.sum_add_distrib,Finset.mul_sum]
  refine closed_iff.mpr ⟨fun i => add_nonneg (add_nonneg (mul_nonneg l (px i))
    (mul_nonneg k (py i))) (mul_nonneg j (pz i)),
    fun i => weighted l k j e (qx i) (qy i) (qz i),?_,?_,?_⟩
  · rw [eq]
    linarith [weighted l k j e (neg_le_neg lx) (neg_le_neg ly) (neg_le_neg lz)]
  · rw [eq]
    exact weighted l k j e ux uy uz
  · intro i hi
    simp [combination,zx i hi,zy i hi,zz i hi]

theorem vertex (h : Ready a b) {i : ℕ} (hi : i ∈ b.keys) {t : ℝ}
    (l : (b.lo:ℝ) ≤ t) (u : t ≤ b.hi) : atRay i t ∈ Closed a b := by
  have pos : (0:ℝ) ≤ t := (Nat.cast_nonneg b.lo).trans l
  have r : radius a (atRay i t) = t := by
    simp [radius,atRay,h.2.2.2.2 i hi]
  rw [closed_iff,r]
  refine ⟨?_,?_,l,u,?_⟩
  · intro j; unfold atRay; split <;> simp [pos]
  · intro j; unfold atRay; split <;> simp [u]
  · intro j hj
    exact ite_eq_right (fun (e : j = i) => hj (e.symm ▸ hi))

theorem sum_keys (h : Ready a b) (p : x ∈ Closed a b) :
    radius a x = ∑ i ∈ b.keys.toFinset, x i := by
  symm
  exact Finset.sum_subset (fun i hi => Finset.mem_range.mpr (h.2.2.2.2 i (List.mem_toFinset.mp hi)))
    (fun i _ hi => (closed_iff.mp p).2.2.2.2 i (by simpa using hi))

end
end JFlat.Disk.Spherical.Radial.Affine
