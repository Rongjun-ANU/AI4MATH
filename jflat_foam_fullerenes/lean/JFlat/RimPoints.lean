/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.HalfComponents

/-! A point of a labelled edge has an actual incident page, even
when the edge is subdivided in only one of the two atlases. -/
namespace JFlat.Disk.Spherical.Fixed
noncomputable section
open Set Rays Radial Radial.Spatial Radial.Affine

variable {w : Web} {a : Table} {ts : Web} {d : Grid} {s : Soup} {n : Nat}
  {x : Coeff} {z : XYZ} {e : Nat} {u : Block} {j : Nat}

theorem single_ray (r : Ready a u) (h : u.keys = [j]) (m : x ∈ Radial.Closed a u) :
    x = atRay j (radius a x) := by
  have e := sum_keys r m
  simp only [h,List.toFinset_cons,List.toFinset_nil,insert_empty_eq,Finset.sum_singleton] at e
  funext i
  by_cases hi : i = j
  · simp [atRay,hi,e]
  · simp [atRay,hi,(closed_iff.mp m).2.2.2.2 i (by simp [h,hi])]

def middle (v : Edge) := mix (point v.1) (point v.2) (1/2)

theorem middle_mem (v : Edge) : middle v ∈ line v :=
  ⟨1/2,by constructor <;> norm_num,rfl⟩

theorem middle_eq {v : Edge} {k : Rays.Vec} (h : middle v = point k) :
    mul 2 k = plus v.1 v.2 := by
  simp [middle,mix,point] at h
  obtain ⟨r,t,u⟩ := h
  have a1 : (2:ℝ)*k.1 = v.1.1 + v.2.1 := by linarith
  have a2 : (2:ℝ)*k.2.1 = v.1.2.1 + v.2.2.1 := by linarith
  have a3 : (2:ℝ)*k.2.2 = v.1.2.2 + v.2.2.2 := by linarith
  simp only [mul,plus,Prod.mk.injEq]
  exact ⟨by exact_mod_cast a1,by exact_mod_cast a2,by exact_mod_cast a3⟩

namespace Common
variable (H : Common w a ts d s n)
include H

theorem at_top (o : Bool) (hr : radius a x = n) (hy : Rays.collapse a x = (n:ℝ) • z) :
    locate o n a x = (64:ℝ) • z := by
  have p : (0:ℝ) < n := by exact_mod_cast (show 0 < n from lt_of_lt_of_le (by decide) H.height)
  have eq : Fixed.height o n (n:ℝ) = 64 := by cases o <;> simp [Fixed.height]
  rw [locate_eq,hr,hy,eq,smul_smul,div_mul_cancel₀ _ p.ne']

theorem hit (o : Bool) (he : e ∈ edges w) (hz : z ∈ line (endpoints w e)) :
    ∃ x : domain a d, locate o n a x.val = (64:ℝ) • z ∧ radius a x.val = n ∧
      ∃ i : Page d, (e,d.owner i.val) ∈ s.top ∧ x.val ∈ Radial.Closed a (face i) := by
  have u : (n:ℝ) • z ∈ labelled a d s e n := by
    rw [H.edge he (by linarith) le_rfl]
    exact ⟨z,hz,rfl⟩
  obtain ⟨i,hi,v,x,m,r,k⟩ := u
  exact ⟨⟨x,mem_iUnion.mpr ⟨⟨i,hi⟩,m⟩⟩,H.at_top o r k,r,⟨i,hi⟩,v,m⟩

theorem side_info (i : Page d) (hu : u ∈ (face i).sides) :
    u.incl (face i) = true ∧ Ready a u := by
  have b := H.spatial.grid.side _ i.property _ hu
  have inc := (b.2.2.2 _ b.1).2.1
  exact ⟨inc,side_ready (H.spatial.admissible i)
    (List.mem_filter.mp (List.mem_eraseDups.mp hu)).2 inc⟩

theorem seam_side (o : Bool) (hz : z ∈ drawing w) (hy : (64:ℝ) • z ∈ H.seamsAt o) :
    ∃ i : Page d, ∃ u ∈ (face i).sides, u.hi = n ∧ (d.index u).length = 3 ∧
      ∃ x ∈ Radial.Closed a u, radius a x = n ∧ locate o n a x = (64:ℝ) • z := by
  obtain ⟨e,he,hm⟩ := hz
  obtain ⟨x,k,r,_⟩ := H.hit o he hm
  obtain ⟨y,j,hy⟩ := hy
  have eq : y = x := (H.half o).inj (hy.trans k.symm)
  subst y
  obtain ⟨i,u,hu,tri,t,ht,et⟩ := j
  have bound := (H.side_info i hu).1
  have zt : t = x.val :=
    H.spatial.restricted (mem_iUnion.mpr ⟨i,Radial.mono bound ht⟩) x.property et
  subst t
  have l := (closed_iff.mp ht).2.2.2.1
  rw [r] at l
  have le : n ≤ u.hi := by exact_mod_cast l
  have v := (included.mp bound).2.1.trans (H.below _ i.property)
  exact ⟨i,u,hu,le_antisymm v le,tri,x.val,ht,r,k⟩

end Common
end
end JFlat.Disk.Spherical.Fixed
