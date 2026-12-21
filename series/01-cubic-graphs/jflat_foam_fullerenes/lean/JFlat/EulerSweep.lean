/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.EulerJump

namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep
noncomputable section
open Rays Set Filter Topology
open scoped Classical

/-! Slice twice in generic directions. The next direction may depend
on the slice. The resulting integer depends only on the multiplicity
function, and is additive. -/

def height (t : ℝ) : XYZ →ₗ[ℝ] ℝ where
  toFun p := p.1 + t * (p.2.1 + t * p.2.2)
  map_add' x y := by simp; ring
  map_smul' r x := by simp; ring

theorem separates {a b : XYZ} (d : a ≠ b) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), height t a ≠ height t b := by
  by_cases p : a.1 = b.1
  · by_cases q : a.2.1 = b.2.1
    · have m : a.2.2 ≠ b.2.2 := fun h => d (Prod.ext p (Prod.ext q h))
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp [height,p,q,ht.ne',m]
    · have l : Continuous (fun t : ℝ => a.2.1 + t * a.2.2 - (b.2.1 + t * b.2.2)) := by fun_prop
      have k := (l.continuousAt (x := 0)).eventually (eventually_ne_nhds (b := 0)
        (by simpa using sub_ne_zero.mpr q))
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds k] with t (ht : 0 < t) h
      simp [height,p,ht.ne',show a.2.1 + t * a.2.2 ≠ b.2.1 + t * b.2.2 from sub_ne_zero.mp h]
  · have l : Continuous (fun t : ℝ => height t a - height t b) := by
      simp [height]
      fun_prop
    have k := l.continuousAt (x := 0) |>.eventually (eventually_ne_nhds (b := 0)
      (by simpa [height] using sub_ne_zero.mpr p))
    filter_upwards [mem_nhdsWithin_of_mem_nhds k] with x hx
    exact sub_ne_zero.mp hx

def level (f : XYZ → ℤ) (t y : ℝ) (x : XYZ) := if height t x = y then f x else 0

def Measure : ℕ → (XYZ → ℤ) → ℤ → Prop
  | 0, f, z => Mass f z
  | n+1, f, z => ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ g : ℝ → ℤ,
      Jump g z ∧ ∀ y, Measure n (level f t y) (g y)

variable {n : ℕ} {f g : XYZ → ℤ} {z w : ℤ}

theorem Measure.unique (a : Measure n f z) (b : Measure n f w) : z = w := by
  induction n generalizing f z w with
  | zero => exact Mass.unique a b
  | succ n ih =>
    rw [Measure] at a b
    obtain ⟨t,⟨u,h,r⟩,v,k,s⟩ := (a.and b).exists
    have e : u = v := funext fun y => ih (r y) (s y)
    exact h.unique (e.symm ▸ k)

theorem Measure.add (a : Measure n f z) (b : Measure n g w) :
    Measure n (fun x => f x + g x) (z+w) := by
  induction n generalizing f g z w with
  | zero => exact Mass.add a b
  | succ n ih =>
    rw [Measure] at a b ⊢
    filter_upwards [a,b] with t h k
    obtain ⟨u,r,l⟩ := h
    obtain ⟨v,s,m⟩ := k
    refine ⟨_,r.add s,fun y => ?_⟩
    have e : level (fun x => f x + g x) t y =
        fun x => level f t y x + level g t y x := by
      ext x
      unfold level
      split <;> simp
    rw [e]
    exact ih (l y) (m y)

theorem zero (n : ℕ) : Measure n (fun _ => 0) 0 := by
  induction n with
  | zero => exact nothing
  | succ n ih =>
    rw [Measure]
    apply Eventually.of_forall
    intro t
    refine ⟨fun _ => 0,⟨_,nothing,fun x => Eventually.of_forall (by simp)⟩,fun y => ?_⟩
    convert ih using 1
    ext
    simp [level]

theorem point (n : ℕ) (a : XYZ) : Measure n (fun x => if x = a then 1 else 0) 1 := by
  induction n with
  | zero =>
    rw [Measure]
    convert singleton a 1 using 1
    ext x
    by_cases e : x = a <;> simp [e]
  | succ n ih =>
    rw [Measure]
    apply Eventually.of_forall
    intro t
    refine ⟨_,Jump.pt (height t a) 1,fun y => ?_⟩
    by_cases h : y = height t a
    · rw [ite_eq_left h]
      convert ih using 1
      ext x
      by_cases k : x = a <;> simp [level,k,h]
    · rw [ite_eq_right h]
      convert zero n using 1
      ext x
      by_cases k : x = a <;> simp [level,k,Ne.symm h]

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep
