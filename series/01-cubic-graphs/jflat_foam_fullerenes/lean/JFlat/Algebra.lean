/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Linear
import JFlat.Evaluation

namespace JFlat
open Module Submodule

/-- The coefficient vector is determined by its 90 evaluation bits.
The argument is uniform in the 22 allowed half-weights. -/
theorem evaluation_injective (k : ℕ) (hk : k ≤ 21) :
    Function.Injective (decode 90 (monomials k).length (evalColumns k)).mulVecLin := by
  have ha := (Bool.and_eq_true_iff.mp eval_replay).2
  have h := (List.all_eq_true.mp ha) k (List.mem_range.mpr (by omega))
  have r := rank_sound (Bool.and_eq_true_iff.mp h).2
  let f := (decode 90 (monomials k).length (evalColumns k)).mulVecLin
  have s := f.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Fintype.card_fin] at s
  change finrank F (LinearMap.range f) = _ at r
  apply LinearMap.ker_eq_bot.mp
  symm
  apply Submodule.eq_of_le_of_finrank_eq bot_le
  rw [finrank_bot]
  change 0 = finrank F (LinearMap.ker f)
  omega

/-- Lemma 2.1. Only the order inclusions and the scalar action are needed. -/
theorem lattice_monotonicity {R V : Type} [Ring R] [AddCommGroup V] [Module R V]
    (M N Nd Md : Submodule R V) (E : R)
    (mn : M ≤ N) (dual : Nd ≤ Md) (ann : ∀ x ∈ Md, E • x ∈ M) :
    ∀ x ∈ Nd, E • x ∈ N := fun x hx => mn (ann x (dual hx))

/-- A positive Smith exponent list of minimal possible total length is pure. -/
theorem pure_exponents (l : List ℕ) (pos : ∀ e ∈ l, 1 ≤ e) (eqn : l.sum = l.length) :
    ∀ e ∈ l, e = 1 := by
  have lower : ∀ t : List ℕ, (∀ e ∈ t, 1 ≤ e) → t.length ≤ t.sum := by
    intro t
    induction t with
    | nil => simp
    | cons a t ih =>
      simp only [List.forall_mem_cons, List.length_cons, List.sum_cons]
      rintro ⟨ha,ht⟩
      have := ih ht
      omega
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.forall_mem_cons, List.sum_cons, List.length_cons] at *
    have := lower t pos.2
    have ha := pos.1
    exact ⟨by omega, ih pos.2 (by omega)⟩

/-- The order of the determinant is twice the index valuation plus the
order of the enlarged form. A proper extension has length one. -/
theorem index_one (index det : ℕ) (proper : index > 0) (disc : 2 = 2*index + det) :
    index = 1 ∧ det = 0 := by omega

section
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

/-- The multiplication map on quotient classes is injective. The ambient
space may be the rational vector space underlying a one-variable lattice. -/
theorem lift_injective (E : V →ₗ[K] V) (inj : Function.Injective E)
    (M : Submodule K V) (x y : V) :
    E x - E y ∈ M.map E ↔ x - y ∈ M := by
  rw [← map_sub]
  constructor
  · rintro ⟨m,hm,e⟩
    rwa [← inj e]
  · exact fun h => ⟨_,h,rfl⟩

/-- After choosing the image line of the multiplication map, the extension
is unique. This works over the coefficient field, with A/M a line. -/
theorem unique_extension (E : V →ₗ[K] V) (inj : Function.Injective E)
    (M A : Submodule K V) (le : M ≤ A) (r : V)
    (line : ∀ x, x ∈ A ↔ ∃ t : K, E x - t • E r ∈ M.map E) :
    A = M ⊔ K ∙ r := by
  ext x
  constructor
  · intro hx
    obtain ⟨t,ht⟩ := (line x).mp hx
    rw [← map_smul, lift_injective E inj] at ht
    exact Submodule.mem_sup.mpr ⟨x - t • r,ht,t • r,
      Submodule.mem_span_singleton.mpr ⟨t,rfl⟩,sub_add_cancel _ _⟩
  · have hr : r ∈ A := (line r).mpr ⟨1,by simp⟩
    intro hx
    exact sup_le le ((Submodule.span_singleton_le_iff_mem r A).mpr hr) hx
end

/-- A finite counterexample to each universal extrapolation in Remark 2.2. -/
theorem iteration_obstruction :
    2 * (11^15 - 10^15 : ℕ) > 6 * 10^15 ∧ (31 : ℕ) > 30 := by decide

end JFlat
