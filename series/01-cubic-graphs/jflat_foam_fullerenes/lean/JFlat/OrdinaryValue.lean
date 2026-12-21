/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ClosedKR

/-! Recover the ordinary scalar by evaluating the actual quotient
polynomial at zero. The representation by elementary monomials and
the two field evaluations need not be used to define this scalar. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Sheet
noncomputable section
open Points W4Index KR

def Divides (S : Sheet) (P : KR.R) :=
  KR.cleared S = P * denominator (power S)

theorem factor_ne (a b : ℕ) (ne : a ≠ b) :
    (MvPolynomial.X a + MvPolynomial.X b : KR.R) ≠ 0 := by
  intro h
  have u := congrArg (MvPolynomial.eval (fun n : ℕ => if n = a then (1 : F) else 0)) h
  simp [ne.symm] at u

theorem denominator_ne (n : ℕ) : denominator n ≠ 0 :=
  mul_ne_zero (mul_ne_zero (pow_ne_zero n (factor_ne 1 2 (by decide)))
    (pow_ne_zero n (factor_ne 0 2 (by decide)))) (pow_ne_zero n (factor_ne 0 1 (by decide)))

theorem Divides.unique {S : Sheet} {P Q : KR.R} (a : S.Divides P) (b : S.Divides Q) :
    P = Q := mul_right_cancel₀ (denominator_ne _) (a.symm.trans b)

open scoped Classical in
def quotient (S : Sheet) : KR.R :=
  if h : ∃ P, S.Divides P then h.choose else 0

def ordinary (S : Sheet) : F :=
  MvPolynomial.eval (fun _ => (0:F)) S.quotient

theorem quotient_eq {S : Sheet} {P : KR.R} (h : S.Divides P) : S.quotient = P := by
  have e : ∃ p, S.Divides p := ⟨P,h⟩
  rw [quotient,dite_eq_left e]
  exact Divides.unique e.choose_spec h

theorem origin (q : List Vertex) :
    bits (MvPolynomial.eval (fun _ => (0:F)) (expansion q)) = valueAt (0,0,0) q := by
  induction q with
  | nil => simp [expansion,valueAt]
  | cons a q ih =>
    unfold expansion valueAt at *
    simp only [List.map_cons,List.sum_cons,map_add,ih]
    simp [e₁,e₂,e₃]

theorem project_at_zero {q : List Vertex} {d : ℤ} (h : ∀ a ∈ q, wt a = d)
    (p : Point) :
    valueAt (0,0,0) q = if d = 0 then valueAt p.symm q else 0 := by
  split
  · exact W4Index.invariant h (by omega) _ _
  · rename_i ne
    rw [← at_origin,← map_zero bits]
    apply congrArg bits
    by_contra hk
    have w := Points.graded h 0 hk
    simp at w
    omega

variable (S : Sheet) {d : ℤ}

theorem formula (ok : S.Admissible) (sym : Symmetric S) (deg : ∀ f, S.deg f = d)
    {p : Point} (reg : p.regular) :
    bits S.ordinary = if d = 0 then S.sum p else 0 := by
  by_cases h : Nonempty S.Color
  · have same : Uniform S := fun f g => (deg f).trans (deg g).symm
    obtain ⟨q,w,u⟩ := KR.homogeneous S ok same sym h.some
    have ev : S.sum p = valueAt p.symm q := by
      apply mul_right_cancel₀ (nonvanishing reg (power S))
      rw [← KR.evaluate S reg,u,map_mul,symmetric]
    rw [ordinary,quotient_eq (show S.Divides (expansion q) from u),origin,ev]
    exact project_at_zero (fun a m => (w a m).trans (deg _)) p
  · let _ := S.enumeration
    have z : S.Divides 0 := by
      rw [Divides,zero_mul,cleared]
      exact Fintype.sum_eq_zero _ fun f => False.elim (h ⟨f⟩)
    have e : S.sum p = 0 := Fintype.sum_eq_zero _ fun f => False.elim (h ⟨f⟩)
    simp [ordinary,quotient_eq z,e]

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Sheet

namespace JFlat.Disk.Spherical.Fixed.Ordinary.Family
noncomputable section
open Points W4Index
variable {w : Web} {V : View w} {C : Family V}

theorem direct (L : Points.Expansion C) (a b : C.Generator)
    (ok : (C.sheet a b).Admissible) (sym : Sheet.KR.Symmetric (C.sheet a b)) :
    L.law.boundary.closed a b = (C.sheet a b).ordinary := by
  apply bits.injective
  change bits (project (L.monomials a b) 0) = _
  rw [at_origin,Sheet.project_at_zero (L.weight a b) y,
      Sheet.formula _ ok sym (C.degree a b) parameters.2.2.2,← L.value a b y (.inr rfl),
      ← C.read_sum]
  rfl

theorem two_points (L : Points.Expansion C) (a b : C.Generator)
    (dim : (enumerate w).size = 180) (deg : a.val.degree + b.val.degree = 0)
    (ok : (C.sheet a b).Admissible) (sym : Sheet.KR.Symmetric (C.sheet a b)) :
    ∀ p, p = x ∨ p = y →
      dotProduct (Expansion.observe C p a) (Expansion.observe C p b) =
        bits (C.sheet a b).ordinary := by
  intro p hp
  rw [L.observed dim a b p hp,← direct L a b ok sym]
  change _ = bits (project (L.monomials a b) 0)
  rw [at_origin]
  exact W4Index.invariant (L.weight a b) deg.le _ _

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Family
