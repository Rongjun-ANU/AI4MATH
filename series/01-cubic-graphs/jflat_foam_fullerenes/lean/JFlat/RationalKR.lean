/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.SymmetricRing

/-! Start from the closed state sum in the field of rational functions.
Only X₀, X₁ and X₂ occur in legal colorings. Negative Euler exponents are
integer powers. No degree information is part of the external result. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR
noncomputable section
open MvPolynomial

abbrev Frac := FractionRing R
def emb : R →+* Frac := algebraMap R Frac
def var (i : ℕ) : Frac := emb (X i)

theorem emb_inj : Function.Injective emb := IsFractionRing.injective R Frac

theorem poles : var 1 + var 2 ≠ 0 ∧ var 0 + var 2 ≠ 0 ∧ var 0 + var 1 ≠ 0 := by
  have h := (map_ne_zero_iff emb emb_inj).mpr (denominator_ne 1)
  simp only [denominator,map_mul,map_add,pow_one,mul_ne_zero_iff] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

theorem cancel {x : Frac} (hx : x ≠ 0) {n : ℕ} {k : ℤ} (h : k ≤ (n : ℤ)) :
    x^((n : ℤ)-k).toNat = x^n / x^k := by
  rw [← zpow_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr h),zpow_sub₀ hx,zpow_natCast]

variable (S : Sheet)
def rational : Frac :=
  let _ := S.enumeration
  ∑ f : S.Color, (S.dots.map fun v => var (f.val (atom v.property))).prod /
    ((var 1 + var 2)^(S.chi f 0 / 2) * (var 0 + var 2)^(S.chi f 1 / 2) *
      (var 0 + var 1)^(S.chi f 2 / 2))

theorem clear : emb (cleared S) = rational S * emb (denominator (power S)) := by
  let _ := S.enumeration
  simp only [cleared,rational,map_sum,Finset.sum_mul,denominator]
  apply Finset.sum_congr rfl
  intro f _
  simp only [pigment,map_list_prod,List.map_map,Function.comp_def,map_mul,map_add,map_pow,var]
  obtain ⟨a,b,c⟩ := poles
  unfold var at a b c
  rw [cancel a (large S f).1,cancel b (large S f).2.1,cancel c (large S f).2.2,
    div_mul_div_comm,div_mul_div_comm]
  simp only [div_eq_mul_inv]
  ac_rfl

theorem polynomial_iff (P : R) : rational S = emb P ↔ S.Divides P := by
  rw [← mul_left_inj' ((map_ne_zero_iff emb emb_inj).mpr (denominator_ne (power S))),
    ← clear,← map_mul]
  exact emb_inj.eq_iff

/-- The external statements KR 2.20 and 2.21, in the convention with
the pigments indexed from zero. -/
def ClosedFormula : Prop := S.Admissible ∧ ∃ P : Elementary, rational S = emb (insertElems P)

theorem standard (h : ClosedFormula S) : S.Admissible ∧ Symmetric S := by
  obtain ⟨e,P,hp⟩ := h
  obtain ⟨q,eq⟩ := express P
  rw [eq] at hp
  exact ⟨e,q,(polynomial_iff S _).mp hp⟩

theorem at_zero {P : Elementary} (h : rational S = emb (insertElems P)) :
    S.ordinary = eval (fun _ => (0 : F)) P := by
  rw [ordinary,quotient_eq ((polynomial_iff S _).mp h)]
  clear h
  induction P using MvPolynomial.induction_on with
  | C a => simp [insertElems]
  | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]
  | mul_X a i _ =>
    simp only [map_mul,eval_X,mul_zero]
    fin_cases i <;> simp [insertElems,elem,e₁,e₂,e₃]

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR
