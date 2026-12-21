/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.StripAlignment

/-! Expand all multiplicities before comparing marks. The grading
comparison uses a coloring only in a nonempty fiber. -/
namespace JFlat.Disk.MarkedInput.CutTests
noncomputable section
open Set Topology
open Spherical.Fixed Spherical.Fixed.Ordinary Spherical.Fixed.Ordinary.Sewn
open Unbounded Unbounded.Shell Unbounded.Shell.Joint
open Standard Standard.Slab Standard.Slab.WebObject
open Cellular Cellular.Intrinsic Film.Boundary
open PL (Space Plane atLevel xy)
open scoped Classical

namespace Stage

variable {w : Web} {V : View w} {A : Raw} {D : Body V} {c : Paint}
  {b : Bool} {m : (w,b) ∈ Disk.marked} {K : Type} [Field K]

namespace Alignment
variable (h : Alignment A D)

theorem colors (f : D.Color c) :
    (A.marks.map fun x => h.pull f.val (atom x.property)) =
      D.marks.map fun x => f.val (atom x.property) := by
  let g (x : Space) := if p : x ∈ D.regular then f.val (atom p) else 0
  have q := congrArg (List.map g) h.dots
  simp only [Raw.dots,List.map_map,Function.comp_def] at q
  refine Eq.trans ?_ (q.trans ?_)
  · apply List.map_congr_left
    intro x _
    exact (h.at_point x.property (h.mem.mpr x.property) f.val).trans
      (by unfold g; rw [dite_eq_left (h.mem.mpr x.property)])
  apply List.map_congr_left
  intro x _
  exact dite_eq_left x.property

theorem expand (R : Roots K) (l : List (ℕ × ℕ)) :
    ((l.flatMap fun a => List.replicate a.2 a.1).map (fun i => R.w ^ i)).prod =
      R.dotsValue l := by
  induction l with
  | nil => simp [Roots.dotsValue]
  | cons a l ih => rw [List.flatMap_cons,List.map_append,List.prod_append,
      List.map_replicate,List.prod_replicate,ih]; rfl

theorem contribution (R : Roots K) (e : Correct D) (f : D.Color c) :
    R.contribution (D.term f) =
    Unbounded.Shell.Boundary.value (atCube R) A.marks (h.pull f.val) := by
  have g : R.w ^ (2:ℕ) = R.w + 1 := by rw [pow_two,R.square]
  rw [Unbounded.Shell.Boundary.value,h.colors f,D.expanded f,Roots.contribution,← expand]
  simp only [Body.term,Specialization.surface,atCube,g,pow_zero,pow_one,one_zpow,one_mul,
    h.count e f 1 (by decide),h.count e f 2 (by decide)]

include h in
theorem entries (T : Site V m) (t : D.Traced) (l : LocalRule D) (e : Correct D)
    (R : Roots K) (i : ℕ) (hi : i < (enumerate w).size) :
    R.entriesOf D.entries i = A.value (prescription V) w (enumerate w)[i]! (atCube R) := by
  let _ := A.enumeration (prescription V) w (enumerate w)[i]!
  rw [Roots.entriesOf,Body.entries,dite_eq_left hi,Roots.total,Body.over,List.map_ofFn,
    List.sum_ofFn,A.formula]
  have hc := enumerated hi
  apply Fintype.sum_equiv (((D.labels _ hc).2).trans (h.paints T t l hc))
  intro u
  exact h.contribution R e ((D.labels _ hc).2 u)

variable {a : Scene} {r : Scene.Foam a}

theorem weight (h : Alignment (Raw.onScene r) D) (l : LocalRule D) (e : Correct D)
    (T : Site V m) (t : D.Traced) (hc : c ∈ (enumerate w).toList) (f : D.Color c) :
    (D.term f).weight = a.degree := by
  have u := congrArg List.length ((h.colors f).trans (D.expanded f))
  have z := congrArg List.length (Raw.onScene_dots r)
  simp only [Raw.dots,List.length_map,List.length_flatMap,List.length_replicate] at u z
  have p : (D.term f).mass = a.dots.length := u.symm.trans z
  have v := (h.paints T t l hc f).property
  rw [Roots.Term.weight,p]
  simp only [Body.term,h.count e f 0 (by decide),h.count e f 1 (by decide),
    h.count e f 2 (by decide)]
  erw [Sweep.triple r.flat r.wires r.internal (h.pull f.val) v.1 v.2.1,Scene.degree]
  ring

theorem grading (h : Alignment (Raw.onScene r) D) (l : LocalRule D) (e : Correct D)
    (T : Site V m) (t : D.Traced) (g : D.Graded) (R : Roots K) :
    D.degree = a.degree ∨ ∀ i, i < (enumerate w).size → R.entriesOf D.entries i = 0 := by
  by_cases s : ∃ i, i < (enumerate w).size ∧ ∃ u, u ∈ D.entries i
  · obtain ⟨i,hi,u,hu⟩ := s
    left
    refine (g i hi u hu).symm.trans ?_
    rw [Body.entries,dite_eq_left hi,Body.over] at hu
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hu
    exact h.weight l e T t (enumerated hi) _
  · right
    intro i hi
    have z := List.eq_nil_iff_forall_not_mem.mpr
      (show ∀ u, u ∉ D.entries i from fun u hu => s ⟨i,hi,u,hu⟩)
    simp [Roots.entriesOf,z,Roots.total]

end Alignment

end Stage

end
end JFlat.Disk.MarkedInput.CutTests
