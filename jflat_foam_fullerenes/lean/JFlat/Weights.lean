/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.FieldLaw
import JFlat.Cells

namespace JFlat.Disk.Roots
noncomputable section

variable {K : Type} [Field K] (r : Roots K)

theorem nonzero : r.w ≠ 0 := by
  intro h
  have e := r.square
  simp [h] at e

theorem third : r.w ^ (3 : ℤ) = 1 := by
  rw [zpow_ofNat,pow_succ,pow_two]
  exact r.exponent (Or.inr (Or.inl rfl))

theorem power (n : ℤ) : r.val (root n) = r.w ^ n := by
  have divide : r.w ^ n = r.w ^ (n % 3) := by
    conv_lhs => rw [← Int.emod_add_mul_ediv n 3,zpow_add₀ r.nonzero,zpow_mul,r.third,
      one_zpow,mul_one]
  rw [divide]
  unfold root
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h with h|h|h <;> rw [h]
  · exact (zpow_zero _).symm
  · exact (zpow_one _).symm
  · rw [zpow_ofNat,pow_two,r.square]
    rfl

/-- Missing-root order 0,1,2. Each entry is an inverse square root
of the sum of the other two roots. -/
theorem inverse_squares :
    (1 : K)^2 * (r.w + (r.w+1)) = 1 ∧
    r.w^2 * (1 + (r.w+1)) = 1 ∧ (r.w+1)^2 * (1 + r.w) = 1 := by
  refine ⟨?_,?_,?_⟩
  · rw [one_pow,one_mul,← add_assoc,r.twice,zero_add]
  · rw [add_comm r.w,← add_assoc,r.two,zero_add,pow_two]
    exact r.exponent (Or.inr (Or.inl rfl))
  · rw [add_comm (1 : K),pow_two]
    exact r.exponent (Or.inr (Or.inr rfl))

def dotsValue (l : List (ℕ × ℕ)) := (l.map fun p => (r.w ^ p.1) ^ p.2).prod

theorem dots_formula (l : List (ℕ × ℕ)) :
    r.w ^ (((l.map fun p => p.1*p.2).sum : ℕ) : ℤ) = r.dotsValue l := by
  rw [zpow_natCast]
  unfold dotsValue
  induction l with
  | nil => simp
  | cons x l ih => rw [List.map_cons,List.sum_cons,pow_add,pow_mul,ih,List.map_cons,List.prod_cons]

theorem dots_int (l : List (ℕ × ℕ)) :
    r.w ^ (l.map fun p => (p.1 : ℤ)*(p.2 : ℤ)).sum = r.dotsValue l := by
  unfold dotsValue
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons,List.sum_cons,zpow_add₀ r.nonzero,zpow_mul,zpow_natCast,zpow_natCast,
      ih,List.map_cons,List.prod_cons]

/-- Direct field product for one admissible coloring. Zero records
the absence of an extension. No machine encoding in this definition. -/
def fieldValue (d : List ℕ) : Option (Array ℤ × Array ℕ) → K
  | none => 0
  | some (chi,colors) => (1 : K) ^ chi[0]! * r.w ^ chi[1]! *
      (r.w+1) ^ chi[2]! * r.dotsValue (colors.toList.zip d)

theorem weight (u : Word) (c : Paint) :
    r.val (u.value c) = r.fieldValue u.dots (sewn u.path c) := by
  by_cases ok : accepts u.path c = true
  · simp only [Word.value,sewn,ok,Bool.not_true,Bool.false_eq_true,ite_false,
      ite_true,fieldValue]
    rw [r.power,zpow_add₀ r.nonzero,zpow_add₀ r.nonzero,zpow_mul]
    rw [r.dots_int]
    have two : r.w ^ (2 : ℤ) = r.w + 1 := by
      rw [zpow_ofNat,pow_two,r.square]
    rw [two,one_zpow,one_mul]
    simp
  · have no := Bool.eq_false_iff.mpr ok
    simp [Word.value,sewn,no,fieldValue,val]

/-- For every Tait coloring of each marked boundary there is a listed
representative giving the field formula for every generated disk path
and every choice of dots. -/
theorem all_weights {w : Web} {b : Bool} (hw : (w,b) ∈ marked)
    {f : ℕ → ℕ} (hf : Exhaust.Tait w f) :
    ∃ c ∈ (enumerate w).toList, (∀ e ∈ edges w, hue c e = f e) ∧
      ∀ p ∈ paths w b, ∀ ds, r.val ((Word.mk p ds).value c) =
        r.fieldValue ds (Cells.readCells p c) := by
  obtain ⟨c,hc,he⟩ := (Exhaust.all_eight hw).complete _ hf
  refine ⟨c,hc,he,?_⟩
  intro p hp ds
  rw [r.weight,(Cells.cell_formula hw hp hc).2,← ((all_supports hw hp).2.2 c hc).1]

end
end JFlat.Disk.Roots
