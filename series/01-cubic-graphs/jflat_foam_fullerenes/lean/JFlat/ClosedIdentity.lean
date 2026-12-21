/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ClosedSheet
import Mathlib.Algebra.MvPolynomial.Eval

/-! Clear the Khovanov–Robert state sum in the polynomial ring over
the binary field. The closed-foam input has no finite-field points.
The same polynomial specializes at every regular triple. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Sheet
noncomputable section
open Points W4Index MvPolynomial

namespace KR

abbrev R := MvPolynomial ℕ F

def e₁ : R := X 0 + X 1 + X 2
def e₂ : R := X 0 * X 1 + X 1 * X 2 + X 2 * X 0
def e₃ : R := X 0 * X 1 * X 2

def expansion (q : List Vertex) : R :=
  (q.map fun a => e₁^a.1 * e₂^a.2.1 * e₃^a.2.2).sum

def denominator (n : ℕ) : R :=
  (X 1 + X 2)^n * (X 0 + X 2)^n * (X 0 + X 1)^n

variable (S : Sheet)

/-- A common exponent derived from the Euler counts. Negative
half-Euler characteristics contribute numerator factors. -/
def power : ℕ :=
  let _ := S.enumeration
  ∑ f : S.Color, ((S.chi f 0 / 2).toNat + (S.chi f 1 / 2).toNat + (S.chi f 2 / 2).toNat)

theorem large (f : S.Color) : S.chi f 0 / 2 ≤ (power S : ℤ) ∧
    S.chi f 1 / 2 ≤ (power S : ℤ) ∧ S.chi f 2 / 2 ≤ (power S : ℤ) := by
  let _ := S.enumeration
  have h : (S.chi f 0 / 2).toNat + (S.chi f 1 / 2).toNat + (S.chi f 2 / 2).toNat ≤ power S :=
    Finset.single_le_sum (f:=fun g : S.Color =>
      (S.chi g 0 / 2).toNat + (S.chi g 1 / 2).toNat + (S.chi g 2 / 2).toNat)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ f)
  omega

def pigment (f : S.Color) : R :=
  (S.dots.map fun v => (X (f.val (atom v.property)) : R)).prod

def cleared : R :=
  let _ := S.enumeration
  ∑ f : S.Color, pigment S f *
    ((X 1 + X 2)^((power S : ℤ) - S.chi f 0 / 2).toNat *
     (X 0 + X 2)^((power S : ℤ) - S.chi f 1 / 2).toNat *
     (X 0 + X 1)^((power S : ℤ) - S.chi f 2 / 2).toNat)

def Identity := ∀ f : S.Color, ∃ q : List Vertex,
  (∀ u ∈ q, wt u = S.deg f) ∧ cleared S = expansion q * denominator (power S)

def specialize (p : Point) : R →+* K := eval₂Hom bits p.color

@[simp] theorem at_var (p : Point) (i : ℕ) : specialize p (X i) = p.color i := by
  exact eval₂Hom_X' bits p.color i

theorem symmetric (p : Point) (q : List Vertex) :
    specialize p (expansion q) = valueAt p.symm q := by
  simp only [expansion,map_list_sum,List.map_map,Function.comp_def,
    map_mul,map_pow,e₁,e₂,e₃,map_add,at_var]
  rfl

theorem marks (f : S.Color) (p : Point) :
    specialize p (pigment S f) =
    (S.dots.map fun v => p.color (f.val (atom v.property))).prod := by
  simp only [pigment,map_list_prod,List.map_map,Function.comp_def,at_var]

theorem cancel_power {x : K} (hx : x ≠ 0) {n : ℕ} {k : ℤ} (h : k ≤ (n : ℤ)) :
    x^((n : ℤ)-k).toNat = x^n / x^k := by
  rw [← zpow_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr h),zpow_sub₀ hx,zpow_natCast]

theorem sep {x : K} (h : factor x ^ 2 * x = 1) : x ≠ 0 := by
  intro a
  simp [a] at h

theorem delta (p : Point) (n : ℕ) : specialize p (denominator n) =
    (p.b+p.c)^n * (p.a+p.c)^n * (p.a+p.b)^n := by
  simp only [denominator,map_mul,map_pow,map_add,at_var]
  rfl

theorem nonvanishing {p : Point} (h : p.regular) (n : ℕ) :
    specialize p (denominator n) ≠ 0 := by
  rw [delta]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero n (sep h.1)) (pow_ne_zero n (sep h.2.1)))
    (pow_ne_zero n (sep h.2.2))

theorem evaluate {p : Point} (h : p.regular) :
    specialize p (cleared S) = S.sum p * specialize p (denominator (power S)) := by
  let _ := S.enumeration
  simp only [cleared,Sheet.sum,map_sum,Finset.sum_mul,delta]
  apply Finset.sum_congr rfl
  intro f _
  rw [map_mul,marks]
  simp only [map_mul,map_pow,map_add,at_var]
  have h0 : p.color 0 = p.a := rfl
  have h1 : p.color 1 = p.b := rfl
  have h2 : p.color 2 = p.c := rfl
  rw [h0,h1,h2,cancel_power (sep h.1) (large S f).1,
    cancel_power (sep h.2.1) (large S f).2.1,cancel_power (sep h.2.2) (large S f).2.2,
    div_mul_div_comm,div_mul_div_comm]
  simp only [div_eq_mul_inv]
  ac_rfl

theorem polynomiality (H : Identity S) : S.Polynomiality := by
  intro f
  obtain ⟨q,hq,eq⟩ := H f
  refine ⟨q,hq,fun p hp => ?_⟩
  apply mul_right_cancel₀ (nonvanishing hp (power S))
  rw [← evaluate S hp,eq,map_mul,symmetric]

end KR
end
end JFlat.Disk.Spherical.Fixed.Ordinary.Sheet
