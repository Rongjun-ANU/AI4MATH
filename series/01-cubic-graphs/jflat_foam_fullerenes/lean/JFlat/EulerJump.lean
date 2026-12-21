/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Mesh

namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep
noncomputable section
open Rays Set Filter Topology
open scoped Classical

/-! The right jump of the characteristic function counts a point
as +1 and a bounded open interval as −1. -/

def Mass {α : Type} (f : α → ℤ) (z : ℤ) :=
  ∀ᶠ s : Finset α in atTop, ∑ x ∈ s, f x = z

variable {α : Type} {f g : α → ℤ} {z w : ℤ}

theorem Mass.unique (a : Mass f z) (b : Mass f w) : z = w := by
  obtain ⟨s,h,k⟩ := (Filter.Eventually.and a b).exists
  exact h.symm.trans k

theorem Mass.add (a : Mass f z) (b : Mass g w) : Mass (fun x => f x + g x) (z+w) := by
  filter_upwards [a,b] with s h k
  rw [Finset.sum_add_distrib,h,k]

theorem nothing : Mass (fun _ : α => 0) 0 := by
  exact Eventually.of_forall fun _ => by simp

theorem singleton (x : α) (z : ℤ) : Mass (fun y => if y = x then z else 0) z := by
  filter_upwards [eventually_ge_atTop ({x} : Finset α)] with s h
  have m : x ∈ s := h (by simp : x ∈ ({x} : Finset α))
  simp [m]

def Jump (f : ℝ → ℤ) (z : ℤ) :=
  ∃ d : ℝ → ℤ, Mass d z ∧ ∀ x, ∀ᶠ y in 𝓝[>] x, f x - f y = d x

variable {u v : ℝ → ℤ}

theorem Jump.unique (a : Jump u z) (b : Jump u w) : z = w := by
  obtain ⟨d,h,p⟩ := a
  obtain ⟨e,k,q⟩ := b
  have r : d = e := by
    funext x
    obtain ⟨_,l,m⟩ := ((p x).and (q x)).exists
    exact l.symm.trans m
  exact h.unique (r.symm ▸ k)

theorem Jump.add (a : Jump u z) (b : Jump v w) : Jump (fun x => u x + v x) (z+w) := by
  obtain ⟨d,h,p⟩ := a
  obtain ⟨e,k,q⟩ := b
  refine ⟨_,h.add k,fun x => ?_⟩
  filter_upwards [p x,q x] with y l m
  linarith

theorem Jump.pt (a : ℝ) (z : ℤ) : Jump (fun x => if x = a then z else 0) z := by
  refine ⟨_,singleton a z,fun x => ?_⟩
  by_cases e : x = a
  · subst x
    filter_upwards [self_mem_nhdsWithin] with y (h : a < y)
    simp [h.ne']
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (eventually_ne_nhds e)] with y h
    simp [show y ≠ a from h]

theorem Jump.interval {a b : ℝ} (h : a < b) (z : ℤ) :
    Jump (fun x => if a < x ∧ x < b then z else 0) (-z) := by
  refine ⟨_,singleton a (-z),fun x => ?_⟩
  rcases lt_trichotomy x a with l|rfl|l
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (eventually_lt_nhds l)] with y (m : y < a)
    simp [l.ne,not_lt.mpr l.le,not_lt.mpr m.le]
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (eventually_lt_nhds h)]
      with y (m : x < y) (n : y < b)
    simp [m,n]
  · by_cases r : x < b
    · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (eventually_lt_nhds r)]
        with y (m : x < y) (n : y < b)
      simp [l,l.ne',l.trans m,r,n]
    · filter_upwards [self_mem_nhdsWithin] with y (m : x < y)
      simp [l.ne',r,not_lt.mpr ((le_of_not_gt r).trans m.le)]

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep
