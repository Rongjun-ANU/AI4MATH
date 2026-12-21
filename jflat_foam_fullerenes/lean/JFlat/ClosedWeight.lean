/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ClosedIdentity
import JFlat.FaceDegree

/-! Homogeneity of the closed polynomial follows by scaling every
pigment variable by the same indeterminate and taking one coefficient.
Only symmetry after clearing denominators is input. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR
noncomputable section
open MvPolynomial W4Index

def scale : R →+* Polynomial R :=
  eval₂Hom (Polynomial.C.comp MvPolynomial.C) (fun i => Polynomial.C (X i) * Polynomial.X)

def Weight (x : R) (n : ℕ) := scale x = Polynomial.C x * Polynomial.X^n

namespace Weight
variable {x y : R} {m n : ℕ}

theorem variable_one (i : ℕ) : Weight (X i) 1 := by
  rw [Weight,scale,eval₂Hom_X',pow_one]

theorem add (hx : Weight x m) (hy : Weight y m) : Weight (x+y) m := by
  rw [Weight,map_add,hx,hy,map_add,add_mul]

theorem mul (hx : Weight x m) (hy : Weight y n) : Weight (x*y) (m+n) := by
  rw [Weight,map_mul,hx,hy,map_mul,pow_add]
  ac_rfl

theorem pow (hx : Weight x m) (k : ℕ) : Weight (x^k) (m*k) := by
  rw [Weight,map_pow,hx,map_pow,pow_mul,mul_pow]

theorem coefficient (hx : Weight x m) (k : ℕ) :
    (scale x).coeff k = if k = m then x else 0 := by
  rw [hx,Polynomial.coeff_C_mul_X_pow]

theorem sum {ι : Type} [Fintype ι] (f : ι → R) (h : ∀ i, Weight (f i) m) :
    Weight (∑ i, f i) m := by
  rw [Weight,map_sum,map_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => h i

end Weight

theorem one : Weight e₁ 1 :=
  ((Weight.variable_one 0).add (Weight.variable_one 1)).add (Weight.variable_one 2)

theorem two : Weight e₂ 2 := by
  change Weight (X 0 * X 1 + X 1 * X 2 + X 2 * X 0) (1+1)
  exact (((Weight.variable_one 0).mul (Weight.variable_one 1)).add
    ((Weight.variable_one 1).mul (Weight.variable_one 2))).add
    ((Weight.variable_one 2).mul (Weight.variable_one 0))

theorem three : Weight e₃ 3 := by
  rw [e₃,show (3:ℕ) = 1+1+1 from rfl]
  exact ((Weight.variable_one 0).mul (Weight.variable_one 1)).mul (Weight.variable_one 2)

theorem denom (n : ℕ) : Weight (denominator n) (3*n) := by
  have h (i j : ℕ) := ((Weight.variable_one i).add (Weight.variable_one j)).pow n
  rw [show 3*n = 1*n + 1*n + 1*n by omega]
  exact ((h 1 2).mul (h 0 2)).mul (h 0 1)

variable (S : Sheet)

theorem pigment_weight (f : S.Color) : Weight (pigment S f) S.dots.length := by
  unfold pigment
  induction S.dots with
  | nil => simp [Weight]
  | cons x l ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons]
    rw [Nat.add_comm]
    exact (Weight.variable_one _).mul ih

def degree (f : S.Color) :=
  S.dots.length + (((power S : ℤ) - S.chi f 0 / 2).toNat +
    ((power S : ℤ) - S.chi f 1 / 2).toNat + ((power S : ℤ) - S.chi f 2 / 2).toNat)

theorem twice (ok : S.Admissible) (f : S.Color) :
    2 * (degree S f : ℤ) = S.deg f + 6 * power S := by
  have h := ok f
  have k := large S f
  unfold degree deg
  omega

def Uniform := ∀ f g : S.Color, S.deg f = S.deg g

theorem total (ok : S.Admissible) (unif : Uniform S) (f : S.Color) :
    Weight (cleared S) (degree S f) := by
  let _ := S.enumeration
  unfold cleared
  apply Weight.sum
  intro g
  have eq : degree S f = degree S g := by
    have h := twice S ok f
    rw [unif f g] at h
    have k := twice S ok g
    omega
  rw [eq]
  have h (i j n : ℕ) : Weight (((X i : R) + X j)^n) n := by
    simpa only [one_mul] using ((Weight.variable_one i).add (Weight.variable_one j)).pow n
  exact (pigment_weight S g).mul (((h 1 2 _).mul (h 0 2 _)).mul (h 0 1 _))

theorem select (ok : S.Admissible) (f : S.Color) (q : List Vertex) :
    (scale (expansion q * denominator (power S))).coeff (degree S f) =
      expansion (q.filter fun a => decide (wt a = S.deg f)) * denominator (power S) := by
  induction q with
  | nil => simp [expansion]
  | cons a q ih =>
    have h := (((one.pow a.1).mul (two.pow a.2.1)).mul
      (three.pow a.2.2)).mul (denom (power S))
    have iff : degree S f = 1 * a.1 + 2 * a.2.1 + 3 * a.2.2 + 3 * power S ↔
        wt a = S.deg f := by
      have ht := twice S ok f
      unfold wt
      omega
    have cons (t : List Vertex) : expansion (a::t) =
        e₁^a.1 * e₂^a.2.1 * e₃^a.2.2 + expansion t := rfl
    rw [cons,add_mul,map_add,Polynomial.coeff_add,h.coefficient,ih,if_congr iff rfl rfl]
    by_cases e : wt a = S.deg f <;> simp [e,cons,add_mul]

def Symmetric := ∃ q : List Vertex, cleared S = expansion q * denominator (power S)

theorem homogeneous (ok : S.Admissible) (unif : Uniform S) (sym : Symmetric S) :
    Identity S := by
  obtain ⟨q,hq⟩ := sym
  intro f
  refine ⟨q.filter fun a => decide (wt a = S.deg f),fun a m =>
    of_decide_eq_true (List.mem_filter.mp m).2,?_⟩
  rw [← select S ok f q,← hq,(total S ok unif f).coefficient,ite_eq_left rfl]

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR

namespace JFlat.Disk.Spherical.Fixed.Ordinary.Family
noncomputable section

variable {w : Web} {V : View w} (C : Family V) (a b : C.Generator)

theorem uniform_sheet : Sheet.KR.Uniform (C.sheet a b) :=
  fun f g => (C.degree a b f).trans (C.degree a b g).symm

theorem of_symmetric (h : ∀ x y : C.Generator,
    (C.sheet x y).Admissible ∧ Sheet.KR.Symmetric (C.sheet x y)) : C.ClosedInput := by
  rw [C.external_iff]
  intro x y
  obtain ⟨ok,eq⟩ := h x y
  exact ⟨ok,Sheet.KR.polynomiality _ (Sheet.KR.homogeneous _ ok (C.uniform_sheet x y) eq)⟩

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Family

namespace JFlat.Disk.Spherical.Fixed.Ordinary.Stack
noncomputable section
open Radial Roots
variable {w : Web} {V : View w}

theorem three_interfaces {c : Paint} (h : Exhaust.Tait w (hue c)) :
    webEuler w (hue c) 0 + webEuler w (hue c) 1 + webEuler w (hue c) 2 =
      3 * (w.length : ℤ) - 2 * (edges w).length := by
  have m (k : ℕ) (hk : k < 3) :
      w.countP (fun v => keep (hue c) k (labels v)) = w.length :=
    List.countP_eq_length.mpr fun _ hv => (two_legs h hv hk).1
  have n := FaceDegree.twice (edges w) (fun _ hi => FaceDegree.palette h hi)
  simp only [webEuler,m 0 (by decide),m 1 (by decide),m 2 (by decide)]
  omega

variable (D E : Body V) (a : D.Traced) (b : E.Traced)
  (ok : Exhaust.Exact w (enumerate w).toList)

/-- The degree includes the interface correction even before using
the double-incidence relation of the marked cubic graphs. -/
theorem stack_degree (d : D.Graded) (e : E.Graded) (f : Color D E) :
    (close D E a b ok).deg f = D.degree + E.degree +
      (3 * (w.length : ℤ) - 2 * (edges w).length) := by
  let p := splitPair D E a b ok f
  have counts_eq : (sites D E).length = (both D E p).mass := by
    have eq := congrArg List.length (sites_read D E a b ok f)
    simp only [List.length_map,List.length_flatMap,List.length_replicate] at eq
    exact eq
  have mem : both D E p ∈ Roots.cut (enumerate w).size D.entries E.entries := by
    rw [← records]
    exact List.mem_map.mpr ⟨p,all_pairs D E p,rfl⟩
  have h := graded D E d e mem
  have bound := three_interfaces (ok.sound _ p.1.property)
  let f₀ := hue p.1.val
  let u := both D E p
  change 2 * ((sites D E).length : ℤ) - (u.c0 - webEuler w f₀ 0 +
      (u.c1 - webEuler w f₀ 1) + (u.c2 - webEuler w f₀ 2)) = _
  rw [counts_eq,← h,← bound]
  change 2 * (u.mass : ℤ) - _ = 2 * (u.mass : ℤ) - (u.c0 + u.c1 + u.c2) +
    (webEuler w f₀ 0 + webEuler w f₀ 1 + webEuler w f₀ 2)
  ring

theorem uniform (d : D.Graded) (e : E.Graded) :
    Sheet.KR.Uniform (close D E a b ok) :=
  fun f g => (stack_degree D E a b ok d e f).trans (stack_degree D E a b ok d e g).symm

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Stack
