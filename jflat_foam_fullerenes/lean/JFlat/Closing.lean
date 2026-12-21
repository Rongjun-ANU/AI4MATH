/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.SumLaw

namespace JFlat.Disk.Roots
noncomputable section

variable {K : Type} [Field K] {A : Boundary} {n : ℕ} (r : Roots K)

/-- Data before evaluation, one entry per coloring over the given
boundary index. Equal Euler and dot data may occur many times. -/
structure Inventory (A : Boundary) where
  degree : A.Foam → ℤ
  colors : A.Foam → Fibers

/-- The polynomial input is on individual closed foams. Its evaluation
at one uses the original denominator formula, with no cut at the web. -/
structure ClosedInput (A : Boundary) where
  terms : A.Foam → A.Foam → List Term
  even : ∀ x y, ∀ v ∈ terms x y, v.even
  poly : A.Foam → A.Foam → ℕ →₀ F
  constant : ∀ x y, A.closed x y = poly x y 0
  evaluate : ∀ x y, ((terms x y).map r.closedTerm).sum =
    if unitValue (poly x y) = 0 then 0 else 1

structure CutData (A : Boundary) (n : ℕ) extends Inventory A where
  closed : r.ClosedInput A
  degree_add : ∀ x y, Homogeneous (closed.poly x y) (degree x + degree y)
  split : ∀ x y, (closed.terms x y).Perm (cut n (colors x) (colors y))

def PairResult (n : ℕ) (d : ℤ) (z : F) (u v : ℕ → K) : Prop :=
  ∃ q : ℕ →₀ F, Homogeneous q d ∧
    scalar n u v = (if unitValue q = 0 then 0 else 1) ∧ z = q 0

include r in
theorem bit_sum (a b : F) :
    (if a = 0 then (0:K) else 1) + (if b = 0 then 0 else 1) =
      (if a + b = 0 then 0 else 1) := by
  have t : ∀ x : F, x = 0 ∨ x = 1 := by decide
  have two : (1:F)+1 = 0 := by decide
  rcases t a with rfl|rfl <;> rcases t b with rfl|rfl <;> simp [r.two,two]

variable {r}
theorem scalar_symm (n : ℕ) (u v : ℕ → K) : scalar n u v = scalar n v u := by
  unfold scalar
  congr 1
  exact List.map_congr_left fun i _ => mul_comm _ _

theorem scalar_add (n : ℕ) (u w v : ℕ → K) :
    scalar n (u+w) v = scalar n u v + scalar n w v := by
  unfold scalar
  generalize List.range n = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [ih,Pi.add_apply,add_mul]
    ac_rfl

variable {d : ℤ} {z y : F} {u v w : ℕ → K}

theorem PairResult.swap (h : PairResult n d z u v) : PairResult n d z v u := by
  unfold PairResult at *
  rw [scalar_symm n v]
  exact h

theorem PairResult.congr (h : PairResult n d z u v) (e : ∀ i < n, u i = w i) :
    PairResult n d z w v := by
  have eq : scalar n w v = scalar n u v := by
    unfold scalar
    congr 1
    exact List.map_congr_left fun i hi => by rw [e i (List.mem_range.mp hi)]
  unfold PairResult
  rw [eq]
  exact h

theorem PairResult.plus (s : Roots K) (h : PairResult n d z u v) (g : PairResult n d y w v) :
    PairResult n d (z+y) (u+w) v := by
  obtain ⟨p,hp,ep,rfl⟩ := h
  obtain ⟨q,hq,eq,rfl⟩ := g
  refine ⟨p+q,?_,?_,by simp⟩
  · intro i hi
    by_cases a : p i = 0
    · exact hq i (by simpa [a] using hi)
    · exact hp i a
  · rw [scalar_add,ep,eq,s.bit_sum]
    have sum : unitValue (p+q) = unitValue p + unitValue q := by unfold unitValue; rw [map_add]
    rw [sum]

theorem testing_add (x y z : A.Free) :
    A.testing (y+z) (A.classOf x) = A.testing y (A.classOf x) + A.testing z (A.classOf x) := by
  simp [Boundary.testing,LinearMap.comp_apply,map_add]

/-- The relation is generated only by genuine single-foam values,
homogeneous sums and changes outside the active coordinates. -/
inductive Represents (r : Roots K) (D : Inventory A) (n : ℕ) :
    A.Free → ℤ → (ℕ → K) → Prop
  | one (x : A.Foam) : Represents r D n (A.gen x) (D.degree x) (r.entriesOf (D.colors x))
  | add {x y d u v} : Represents r D n x d u → Represents r D n y d v →
      Represents r D n (x+y) d (u+v)
  | change {x d u v} : Represents r D n x d u → (∀ i < n, u i = v i) → Represents r D n x d v

variable (D : r.CutData A n)
theorem CutData.single (x y : A.Foam) :
    PairResult n (D.degree x + D.degree y) (A.testing (A.gen y) (A.classOf (A.gen x)))
      (r.entriesOf (D.colors x)) (r.entriesOf (D.colors y)) := by
  refine ⟨D.closed.poly x y,D.degree_add x y,?_,?_⟩
  · rw [← r.cut_formula (D.split x y) (D.closed.even x y),D.closed.evaluate]
  · rw [A.testing_single,D.closed.constant]

theorem CutData.close {x y : A.Free} {e : ℤ}
    (hx : r.Represents D.toInventory n x d u) (hy : r.Represents D.toInventory n y e v) :
    PairResult n (d+e) (A.testing y (A.classOf x)) u v := by
  induction hx with
  | one a =>
    induction hy with
    | one b => exact D.single a b
    | add _ _ ih ik =>
      rw [testing_add]
      exact (PairResult.plus r ih.swap ik.swap).swap
    | change _ eq ih => exact (ih.swap.congr eq).swap
  | add _ _ ih ik =>
    rw [map_add,map_add]
    exact PairResult.plus r ih ik
  | change _ eq ih => exact ih.congr eq

def CutData.evaluation : Evaluation A n K where
  represents := r.Represents D.toInventory n
  congr := fun a h => .change a h
  closed := D.close

end
end JFlat.Disk.Roots
