/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.Coordinates

/-! The unweighted gluing sum from individual closed coloring terms.
Numbers of colorings with identical data are retained as multiplicities. -/
namespace JFlat.Disk.Roots
noncomputable section
open Interface

structure Term where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  dots : List (ℕ × ℕ)

def Term.attach (a b : Term) : Term :=
  ⟨a.c0+b.c0,a.c1+b.c1,a.c2+b.c2,a.dots ++ b.dots⟩

def Term.even (a : Term) := 2 ∣ a.c0 ∧ 2 ∣ a.c1 ∧ 2 ∣ a.c2

abbrev Fibers := ℕ → List Term

def cut (n : ℕ) (a b : Fibers) : List Term :=
  (List.range n).flatMap fun i => (a i).flatMap fun u => (b i).map u.attach

def elbow (e : Link) : Term :=
  ⟨middleEuler e.ends 0,middleEuler e.ends 1,middleEuler e.ends 2,[]⟩

def across (a : Input) (j : ℕ) (x : Fibers) : Fibers :=
  fun i => (interfaces a j).flatMap fun e =>
    if e.dst = i then (x e.src).map (elbow e).attach else []

variable {K : Type} [Field K] (r : Roots K)

/-- The closed term has the three pair sums in the denominator. -/
def closedTerm (a : Term) : K :=
  r.dotsValue a.dots / ((r.w + (r.w+1)) ^ (a.c0 / 2) *
    (1 + (r.w+1)) ^ (a.c1 / 2) * (1 + r.w) ^ (a.c2 / 2))

def contribution (a : Term) : K :=
  r.w ^ a.c1 * (r.w+1) ^ a.c2 * r.dotsValue a.dots

theorem undo {x y : K} {n : ℤ} (h : x^2*y = 1) (even : 2 ∣ n) :
    x ^ n = (y ^ (n/2))⁻¹ := by
  have hp : x^2 = y⁻¹ := eq_inv_of_mul_eq_one_left h
  have t : n = 2 * (n/2) := by omega
  conv_lhs => rw [t,zpow_mul,zpow_ofNat,hp,inv_zpow]

theorem closed_formula (a : Term) (h : a.even) : r.closedTerm a = r.contribution a := by
  have p := r.inverse_squares
  have first := undo p.1 h.1
  rw [one_zpow] at first
  unfold closedTerm contribution
  rw [div_eq_mul_inv,mul_inv,mul_inv,← first,← undo p.2.1 h.2.1,← undo p.2.2 h.2.2,
    one_mul,mul_comm]

theorem join_term (a b : Term) :
    r.contribution (a.attach b) = r.contribution a * r.contribution b := by
  have nz : r.w+1 ≠ 0 := by rw [← r.square]; exact mul_ne_zero r.nonzero r.nonzero
  simp only [contribution,Term.attach,dotsValue,List.map_append,List.prod_append,
    zpow_add₀ r.nonzero,zpow_add₀ nz]
  ac_rfl

def total (l : List Term) : K := (l.map r.contribution).sum
def entriesOf (x : Fibers) (i : ℕ) := r.total (x i)

theorem total_append (u v : List Term) : r.total (u++v) = r.total u + r.total v := by
  simp [total]

theorem attach_sum (u : Term) (l : List Term) :
    r.total (l.map u.attach) = r.contribution u * r.total l := by
  induction l with
  | nil => simp [total]
  | cons x l ih =>
    change r.contribution (u.attach x) + r.total (l.map u.attach) =
      r.contribution u * (r.contribution x + r.total l)
    rw [r.join_term,ih,mul_add]

theorem rectangle (u v : List Term) :
    r.total (u.flatMap fun x => v.map x.attach) = r.total u * r.total v := by
  induction u with
  | nil => simp [total]
  | cons x l ih =>
    rw [List.flatMap_cons,r.total_append,r.attach_sum,ih]
    change _ = (r.contribution x + r.total l) * _
    rw [add_mul]

theorem gluing (n : ℕ) (a b : Fibers) :
    r.total (cut n a b) = scalar n (r.entriesOf a) (r.entriesOf b) := by
  unfold cut scalar
  generalize List.range n = l
  induction l with
  | nil => simp [total]
  | cons i l ih =>
    rw [List.flatMap_cons,r.total_append,r.rectangle,ih,List.map_cons,List.sum_cons]
    rfl

/-- Reindex the closed coloring set by matching half-colorings. Parity is
required on the glued surfaces, never separately on the halves. -/
theorem cut_formula {n : ℕ} {a b : Fibers} {l : List Term}
    (decomp : l.Perm (cut n a b)) (even : ∀ v ∈ l, v.even) :
    (l.map r.closedTerm).sum = scalar n (r.entriesOf a) (r.entriesOf b) := by
  rw [← r.gluing]
  have h := List.map_congr_left (l:=l) (fun v hv => r.closed_formula v (even v hv))
  rw [h]
  exact (decomp.map r.contribution).sum_eq

theorem middle_formula (a : Input) (j : ℕ) (x : Fibers) (i : ℕ) :
    r.entriesOf (across a j x) i = r.action a j (r.entriesOf x) i := by
  unfold entriesOf across action
  generalize interfaces a j = l
  induction l with
  | nil => simp [total]
  | cons e l ih =>
    rw [List.flatMap_cons,r.total_append,ih,List.map_cons,List.sum_cons]
    by_cases eq : e.dst = i
    · rw [ite_eq_left eq,r.attach_sum]
      simp [summand,eq,contribution,elbow,dotsValue]
    · simp [eq,total,summand]

end
end JFlat.Disk.Roots
