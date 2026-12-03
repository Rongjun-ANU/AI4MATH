import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

namespace Toroidal

abbrev Cell := ℤ × ℤ

inductive Dir | flat | left | up
  deriving DecidableEq, Repr

instance : Fintype Dir :=
  ⟨{.flat, .left, .up}, fun d => by cases d <;> decide⟩

def offset : Dir → Cell
  | .flat => (0, 0)
  | .left => (-1, 0)
  | .up => (0, 1)

/-- Color to direction at each A-vertex. Bijectivity of each matching says
that each B-vertex receives exactly one edge of that color. -/
structure Coloring {X : Type*} [AddCommGroup X] (proj : Cell →+ X) where
  atA : X → Equiv.Perm Dir
  matching : ∀ d, Function.Bijective (fun x => x + proj (offset (atA x d)))

def height : Dir → Cell → ℤ
  | .flat, z => z.2 - z.1
  | .left, z => z.1
  | .up,   z => -z.2

theorem height_rises (d e : Dir) (z : Cell) (h : e ≠ d) :
    height d (z + offset e - offset d) = height d z + 1 := by
  cases d <;> cases e <;> simp_all [offset, height] <;> omega

namespace Coloring
variable {X : Type*} [AddCommGroup X] {proj : Cell →+ X} (c : Coloring proj)

def step (d : Dir) (x : X) : X := x + proj (offset (c.atA x d)) - proj (offset d)

theorem step_injective (d : Dir) : Function.Injective (c.step d) := by
  intro x y h
  exact (c.matching d).injective (sub_left_inj.mp h)

theorem still_changed (d : Dir) (x : X) (h : c.atA x d ≠ d) :
    c.atA (c.step d x) d ≠ d := by
  intro fixed
  have self : c.step d (c.step d x) = c.step d x := by
    unfold step at fixed ⊢
    rw [fixed]
    abel
  have hx : c.step d x = x := c.step_injective d self
  rw [hx] at fixed
  exact h fixed

/-- The finite set is allowed to contain additional, unchanged cells. -/
theorem frozen (c : Coloring (AddMonoidHom.id Cell)) (s : Finset Cell)
    (outside : ∀ z ∉ s, ∀ d, c.atA z d = d) : ∀ z d, c.atA z d = d := by
  classical
  intro z d
  by_contra hz
  let t := s.filter (fun x => c.atA x d ≠ d)
  have mem (x : Cell) (h : c.atA x d ≠ d) : x ∈ t :=
    Finset.mem_filter.mpr ⟨by by_contra hn; exact h (outside x hn d), h⟩
  obtain ⟨x, hx, hmax⟩ := t.exists_max_image (height d) ⟨z, mem z hz⟩
  have changed := (Finset.mem_filter.mp hx).2
  have next := c.still_changed d x changed
  have rise := height_rises d (c.atA x d) x changed
  have bound := hmax _ (mem _ next)
  change height d (x + offset (c.atA x d) - offset d) ≤ _ at bound
  omega

/-- Follow the new edge of color d, then the old edge backwards. -/
def liftOrbit (d : Dir) (z : Cell) : ℕ → Cell
  | 0 => z
  | n+1 => let w := liftOrbit d z n
           w + offset (c.atA (proj w) d) - offset d

theorem project_orbit (d : Dir) (z : Cell) (n : ℕ) :
    proj (c.liftOrbit d z n) = (c.step d)^[n] (proj z) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [liftOrbit, Function.iterate_succ_apply', step, ih]

/-- In a finite translation quotient, the first returning alternating circuit
has distinct A-cells before its return and a nonzero lifted displacement. -/
theorem winding [Finite X] (d : Dir) (z : Cell) (h : c.atA (proj z) d ≠ d) :
    ∃ n : ℕ, 0 < n ∧ proj (c.liftOrbit d z n) = proj z ∧ c.liftOrbit d z n ≠ z ∧
      (∀ i < n, c.atA (proj (c.liftOrbit d z i)) d ≠ d) ∧
      (∀ i < n, ∀ j < n, proj (c.liftOrbit d z i) = proj (c.liftOrbit d z j) → i = j) := by
  let f := c.step d
  have inj : Function.Injective f := c.step_injective d
  have per : proj z ∈ Function.periodicPts f := inj.mem_periodicPts _
  let n := Function.minimalPeriod f (proj z)
  have hn : 0 < n := Function.minimalPeriod_pos_of_mem_periodicPts per
  have ret : f^[n] (proj z) = proj z := Function.isPeriodicPt_minimalPeriod f (proj z)
  have active (i : ℕ) : c.atA (f^[i] (proj z)) d ≠ d := by
    induction i with
    | zero => exact h
    | succ i ih => rw [Function.iterate_succ_apply']; exact c.still_changed d _ ih
  have H (i : ℕ) : height d (c.liftOrbit d z i) = height d z + i := by
    induction i with
    | zero => simp [liftOrbit]
    | succ i ih =>
      have hc := active i
      rw [← c.project_orbit d z i] at hc
      rw [liftOrbit, height_rises _ _ _ hc, ih]
      omega
  refine ⟨n, hn, (c.project_orbit ..).trans ret, ?_, ?_, ?_⟩
  · intro eq
    have := H n
    rw [eq] at this
    omega
  · intro i _; rw [c.project_orbit]; exact active i
  · intro i hi j hj he
    rw [c.project_orbit, c.project_orbit] at he
    exact Function.iterate_injOn_Iio_minimalPeriod (f := f) (x := proj z) hi hj he

end Coloring
end Toroidal
