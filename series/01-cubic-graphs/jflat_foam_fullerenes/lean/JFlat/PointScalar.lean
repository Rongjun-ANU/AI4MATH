/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.PointCheck

/-! Split the closed evaluation over all extensions. At the two specified
triples the three inverse square roots use the same convention as in the
disk checker. Parity is required only after gluing. -/
namespace JFlat.Disk.Points
noncomputable section
open Roots Scalar64

def Point.regular (p : Point) :=
  factor (p.b+p.c)^2 * (p.b+p.c) = 1 ∧
  factor (p.a+p.c)^2 * (p.a+p.c) = 1 ∧
  factor (p.a+p.b)^2 * (p.a+p.b) = 1

theorem parameters :
    x.symm = (word 35,word 37,word 11) ∧ y.symm = (0,0,1) ∧ x.regular ∧ y.regular := by
  unfold Point.regular
  native_decide

variable {p : Point}

def Point.closed (p : Point) (u : Term) :=
  p.marks u.dots / ((p.b+p.c)^(u.c0 / 2) * (p.a+p.c)^(u.c1 / 2) * (p.a+p.b)^(u.c2 / 2))

theorem read (hp : p.regular) (u : Term) (h : u.even) : p.closed u = p.term u := by
  rw [Point.closed,Point.term,div_eq_mul_inv,mul_inv,mul_inv,
    ← undo hp.1 h.1,← undo hp.2.1 h.2.1,← undo hp.2.2 h.2.2,mul_comm]

theorem nonzero {v : K} (h : factor v ^ 2 * v = 1) : factor v ≠ 0 := by
  intro e
  rw [e] at h
  simp at h

theorem attach (hp : p.regular) (u v : Term) :
    p.term (u.attach v) = p.term u * p.term v := by
  simp only [Point.term,Point.marks,Term.attach,List.map_append,List.prod_append,
    zpow_add₀ (nonzero hp.1),zpow_add₀ (nonzero hp.2.1),zpow_add₀ (nonzero hp.2.2)]
  ac_rfl

theorem rectangle (hp : p.regular) (l r : List Term) :
    p.total (l.flatMap fun a => r.map a.attach) = p.total l * p.total r := by
  have single (a : Term) : p.total (r.map a.attach) = p.term a * p.total r := by
    induction r with
    | nil => simp [Point.total]
    | cons b bs ih =>
      change p.term (a.attach b) + p.total (bs.map a.attach) = p.term a * (p.term b + p.total bs)
      rw [attach hp,ih,mul_add]
  induction l with
  | nil => simp [Point.total]
  | cons a l ih =>
    rw [List.flatMap_cons]
    have add (s t : List Term) : p.total (s ++ t) = p.total s + p.total t := by
      simp [Point.total]
    rw [add,single,ih,← add_mul]
    rfl

def vector (p : Point) (l : Fibers) (i : Fin 180) := p.total (l i.val)

theorem split (hp : p.regular) (a b : Fibers) {l : List Term}
    (decomp : l = Roots.cut 180 a b) (even : ∀ u ∈ l, u.even) :
    dotProduct (vector p a) (vector p b) = (l.map p.closed).sum := by
  have replace := List.map_congr_left (l:=l) fun u hu => read hp u (even u hu)
  rw [replace,decomp]
  have cut (is : List ℕ) : p.total (is.flatMap fun i => (a i).flatMap fun u =>
      (b i).map u.attach) = (is.map fun i => p.total (a i) * p.total (b i)).sum := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      have add (s t : List Term) : p.total (s ++ t) = p.total s + p.total t := by simp [Point.total]
      rw [List.flatMap_cons,add,rectangle hp,ih,List.map_cons,List.sum_cons]
  change (∑ i : Fin 180, p.total (a i.val) * p.total (b i.val)) = p.total (Roots.cut 180 a b)
  rw [Roots.cut,cut,← List.sum_toFinset _ List.nodup_range,List.toFinset_range,
    Finset.sum_range]

theorem color_y (k : ℕ) : y.color k = roots.w ^ k := by
  have e : roots.w ^ 3 = 1 := by
    rw [pow_succ,pow_two]
    exact roots.exponent (.inr (.inl rfl))
  have h : roots.w ^ k = roots.w ^ (k % 3) := by
    calc
      _ = roots.w ^ (k % 3 + 3 * (k / 3)) := congrArg _ (Nat.mod_add_div k 3).symm
      _ = _ := by rw [pow_add,pow_mul,e,one_pow,mul_one]
  rw [h,Point.color]
  have l : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases l with t|t|t
  · rw [t,pow_zero]; rfl
  · rw [t,pow_one]; rfl
  · rw [t,pow_two,roots.square]; rfl

theorem closed_y (u : Term) : y.closed u = roots.closedTerm u := by
  have h : y.marks u.dots = roots.dotsValue u.dots := by
    simp only [Point.marks,Roots.dotsValue,color_y]
  rw [Point.closed,h]
  rfl

end
end JFlat.Disk.Points
