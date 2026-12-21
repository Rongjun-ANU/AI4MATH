/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.Rays
import JFlat.Topology
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Piecewise linear radial coordinates. A point is a nonnegative
coefficient vector supported in some mesh triangle. Its level is the
sum of its coefficients, so the same result covers every height. -/
namespace JFlat.Disk.Spherical.Rays
noncomputable section
open Set Topology
abbrev Coeff := ℕ → ℝ
abbrev XYZ := ℝ × ℝ × ℝ

def collapse (a : Table) (x : Coeff) : XYZ :=
  (∑ i ∈ Finset.range a.size, x i * (ray a i).1,
   ∑ i ∈ Finset.range a.size, x i * (ray a i).2.1,
   ∑ i ∈ Finset.range a.size, x i * (ray a i).2.2)

def proj (n : Vec) (p : XYZ) : ℝ := n.1 * p.1 + n.2.1 * p.2.1 + n.2.2 * p.2.2

def Resides (t : Vertex) (x : Coeff) := ∀ i, i ∉ labels t → x i = 0
def Cone (ts : Web) : Set Coeff := {x | (∀ i, 0 ≤ x i) ∧ ∃ t ∈ ts, Resides t x}

variable {a : Table} {t u : Vertex} {x y : Coeff} {n : Vec} {ts : Web}

theorem continuous_collapse (a : Table) : Continuous (collapse a) := by
  unfold collapse
  fun_prop

theorem projected (a : Table) (n : Vec) (x : Coeff) :
    proj n (collapse a x) = ∑ i ∈ Finset.range a.size, x i * (dot n (ray a i) : ℝ) := by
  simp only [proj,collapse,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold dot
  push_cast
  ring

theorem dual {i : ℕ} (h : independent a t = true) (hi : i ∈ labels t) (hx : Resides t x) :
    proj (normal a t i) (collapse a x) = x i * (dot (normal a t i) (ray a i) : ℝ) := by
  rw [projected]
  have r := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 i hi
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,beq_iff_eq] at r
  refine Finset.sum_eq_single_of_mem _ (Finset.mem_range.mpr r.1.1) ?_
  intro j _ ne
  by_cases hj : j ∈ labels t
  · simp [(r.2 j hj).resolve_left (Ne.symm ne)]
  · simp [hx j hj]

theorem one_cone (h : independent a t = true) (hx : Resides t x) (hy : Resides t y)
    (eq : collapse a x = collapse a y) : x = y := by
  funext i
  by_cases hi : i ∈ labels t
  · have r := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 i hi
    have pos : 0 < dot (normal a t i) (ray a i) := of_decide_eq_true
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp r).1).2
    have nz : (dot (normal a t i) (ray a i) : ℝ) ≠ 0 := by exact_mod_cast pos.ne'
    exact mul_right_cancel₀ nz (by rw [← dual h hi hx,← dual h hi hy,eq])
  · rw [hx i hi,hy i hi]

/-- Equality of the 3D points forces every coefficient off the common
face to vanish. The separating plane is certified by integer tests. -/
theorem common (h : independent a t = true) (sep : separates a t u n = true)
    (px : ∀ i, 0 ≤ x i) (py : ∀ i, 0 ≤ y i)
    (hx : Resides t x) (hy : Resides u y) (eq : collapse a x = collapse a y) :
    Resides u x := by
  simp only [separates,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,
    Bool.or_eq_true,List.contains_iff_mem] at sep
  intro i no
  by_cases hi : i ∈ labels t
  · have r := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 i hi
    have lt : i < a.size := of_decide_eq_true
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp r).1).1
    have pos : (0:ℝ) < dot n (ray a i) := by exact_mod_cast ((sep.1 i hi).2.resolve_left no)
    have bound : x i * (dot n (ray a i) : ℝ) ≤ proj n (collapse a x) := by
      rw [projected]
      refine Finset.single_le_sum (f:=fun j => x j * (dot n (ray a j) : ℝ)) ?_
        (Finset.mem_range.mpr lt)
      intro j _
      by_cases hj : j ∈ labels t
      · exact mul_nonneg (px _) (by exact_mod_cast (sep.1 j hj).1)
      · simp [hx j hj]
    have ub : proj n (collapse a y) ≤ 0 := by
      rw [projected]
      refine Finset.sum_nonpos ?_
      intro j _
      by_cases hj : j ∈ labels u
      · exact mul_nonpos_of_nonneg_of_nonpos (py _) (by exact_mod_cast sep.2 j hj)
      · simp [hy j hj]
    rw [eq] at bound
    exact le_antisymm (le_of_mul_le_mul_right (by simpa using bound.trans ub) pos) (px _)
  · exact hx i hi

theorem faithful (ok : valid a ts = true) : InjOn (collapse a) (Cone ts) := by
  rintro x ⟨px,t,ht,hx⟩ y ⟨py,u,hu,hy⟩ e
  obtain ⟨h,s⟩ := Bool.and_eq_true_iff.mp ok
  have ct := List.all_eq_true.mp h t ht
  have cu := List.all_eq_true.mp h u hu
  have sep := List.all_eq_true.mp (List.all_eq_true.mp s t ht) u hu
  exact one_cone cu (common ct sep px py hx hy e) hy e

end
end JFlat.Disk.Spherical.Rays
