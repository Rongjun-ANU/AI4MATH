/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.FiberComponents
import JFlat.Pressed

/-! The two added unit collars shrink to the central plane.
Every preimage in that plane is a closed interval. -/
namespace JFlat.Disk.Spherical.Fixed
noncomputable section
open Set Topology

namespace Crush
open PL
def level (h z : ℝ) := min (z-h) 0 + max (z-(h+2)) 0
def squash (h : ℝ) (x : Space) := atLevel (xy x) (level h (PL.up x))

variable {h z u : ℝ} {y : Space}

theorem low (e : z ≤ h) : level h z = z-h := by
  rw [level,min_eq_left (by linarith),max_eq_right (by linarith),add_zero]

theorem high (e : h+2 ≤ z) : level h z = z-(h+2) := by
  rw [level,min_eq_right (by linarith),max_eq_left (by linarith),zero_add]

theorem mid (l : h ≤ z) (r : z ≤ h+2) : level h z = 0 := by
  rw [level,min_eq_right (by linarith),max_eq_right (by linarith),zero_add]

theorem interval_iff : level h z = 0 ↔ h ≤ z ∧ z ≤ h+2 := by
  constructor
  · intro t
    constructor
    · by_contra! l
      rw [low l.le] at t
      linarith
    · by_contra! l
      rw [high l.le] at t
      linarith
  · exact fun e => mid e.1 e.2

theorem inverse_neg (u₀ : u < 0) : level h z = u ↔ z = h+u := by
  constructor
  · intro k
    rcases le_total z h with a|a
    · rw [low a] at k
      linarith
    rcases le_total z (h+2) with b|b
    · rw [mid a b] at k
      linarith
    rw [high b] at k
    linarith
  · rintro rfl
    rw [low (by linarith)]
    ring

theorem inverse_pos (u₀ : 0 < u) : level h z = u ↔ z = h+2+u := by
  constructor
  · intro k
    rcases le_total (h+2) z with a|a
    · rw [high a] at k
      linarith
    rcases le_total z h with b|b
    · rw [low b] at k
      linarith
    rw [mid b a] at k
    linarith
  · rintro rfl
    rw [high (by linarith)]
    ring

theorem continuous (h : ℝ) : Continuous (squash h) := by
  unfold squash atLevel xy PL.up level
  fun_prop

theorem pre (h : ℝ) (y : Space) : IsConnected (squash h ⁻¹' {y}) := by
  obtain ⟨a,b,u⟩ := y
  rcases lt_trichotomy u 0 with l|l|l
  · have e : squash h ⁻¹' {(a,b,u)} = {(a,b,h+u)} := by
      ext p
      simp [squash,atLevel,xy,PL.up,Prod.ext_iff,inverse_neg l]
    rw [e]
    exact isConnected_singleton
  · subst u
    have e : squash h ⁻¹' {(a,b,0)} = (fun z => (a,b,z)) '' Icc h (h+2) := by
      ext x
      obtain ⟨p,q,z⟩ := x
      simp [squash,atLevel,xy,PL.up,interval_iff,Prod.ext_iff]
      grind
    rw [e]
    exact (isConnected_Icc (by linarith : h ≤ h+2)).image _ (by fun_prop)
  · have e : squash h ⁻¹' {(a,b,u)} = {(a,b,h+2+u)} := by
      ext p
      simp [squash,atLevel,xy,PL.up,Prod.ext_iff,inverse_pos l]
    rw [e]
    exact isConnected_singleton

theorem full (h : ℝ) {S T : Set Space} (k : IsCompact S) (e : S = squash h ⁻¹' T) :
    Collapse S (squash h) T := by
  refine ⟨k,continuous h,?_,?_⟩
  · ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact e.subset hx
    · intro hy
      obtain ⟨x,hx⟩ := (pre h y).nonempty
      have t : squash h x = y := hx
      exact ⟨x,e.symm.subset (show squash h x ∈ T by rw [t]; exact hy),t⟩
  · intro y hy
    have b : squash h ⁻¹' {y} ⊆ S := by
      rw [e]
      exact preimage_mono (singleton_subset_iff.mpr hy)
    rw [inter_eq_self_of_subset_right b]
    exact (pre h y).isPreconnected

theorem shifted (s : Surface) (h z : ℝ) : (s.translate h).slice z = s.slice (z-h) := by
  simpa only [add_sub_cancel] using s.translated_slice h (z-h)

theorem mirrored (s : Surface) (h z : ℝ) : (s.mirror h).slice z = s.slice (h-z) := by
  simpa only [sub_sub_cancel] using s.mirror_slice h (h-z)

theorem empty_above {U W : Set PL.Plane} (A : Band U W h) (l : h < z) :
    A.toSurface.slice z = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro p ⟨x,hx⟩
  have k : PL.up (A.pt x) = z := congrArg PL.up hx
  linarith [(A.level x).2]

theorem empty_below {U W : Set PL.Plane} (A : Band U W h) (l : z < 0) :
    A.toSurface.slice z = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro p ⟨x,hx⟩
  have k : PL.up (A.pt x) = z := congrArg PL.up hx
  linarith [(A.level x).1]

theorem old_slice {U W : Set PL.Plane} (A : Band U W h) (l : z < h) :
    A.straighten.toSurface.slice z = A.toSurface.slice z := by
  let B := Band.product (A.roof ▸ A.toSurface.compact_slice h : IsCompact W)
  refine (Surface.join_slice (A.contact B) z).trans ?_
  rw [shifted,empty_below B (by linarith),union_empty]

theorem new_slice {U W : Set PL.Plane} (A : Band U W h) (l : h ≤ z) (u : z ≤ h+1) :
    A.straighten.toSurface.slice z = W := by
  rcases l.eq_or_lt with rfl|k
  · let B := Band.product (A.roof ▸ A.toSurface.compact_slice _ : IsCompact W)
    refine (Surface.join_slice (A.contact B) _).trans ?_
    rw [← A.entire_join B,A.roof,union_self]
  · simpa using A.product_near_roof (sub_pos.mpr k) (by linarith : z-h ≤ 1)

end Crush
end
end JFlat.Disk.Spherical.Fixed
