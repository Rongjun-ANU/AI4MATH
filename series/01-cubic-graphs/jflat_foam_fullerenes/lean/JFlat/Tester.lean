/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Linear

namespace JFlat
open Module Submodule

section
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [AddCommGroup W] [Module K W]

/-- An isotropic subspace orthogonal to a nondegenerate even space of
dimension 120 has dimension at most 30 in a 180-space. -/
theorem negative_bound (dual : V ≃ₗ[K] Module.Dual K V)
    (E A : Submodule K V) (ambient : finrank K V = 180)
    (even : finrank K E = 120) (sep : Disjoint E A)
    (orth : A.map dual.toLinearMap ≤ (E ⊔ A).dualAnnihilator) :
    finrank K A ≤ 30 := by
  have m := finrank_mono orth
  rw [LinearEquiv.finrank_map_eq] at m
  have e := finrank_sup_add_finrank_inf_eq E A
  rw [sep.eq_bot, finrank_bot] at e
  have f := Subspace.finrank_add_finrank_dualAnnihilator_eq (E ⊔ A)
  omega

theorem image_bound (N U : Submodule K V) (f : V →ₗ[K] W)
    (sub : U ≤ N) (vanish : U ≤ LinearMap.ker f) :
    finrank K (N.map f) + finrank K U ≤ finrank K N := by
  have sub' : U.comap N.subtype ≤ LinearMap.ker (f.domRestrict N) := by
    intro x hx
    exact vanish hx
  have m := finrank_mono sub'
  rw [(comapSubtypeEquivOfLe sub).finrank_eq] at m
  have h := (f.domRestrict N).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict] at h
  omega

/-- Theorem 1.4(3). The target W may encode any finite family of testers.
Only the original negative words need agree on these tests at both points.
A is the entire span of negative odd evaluations at the first point. -/
theorem arbitrary_testers {ι : Type} (dual : V ≃ₗ[K] Module.Dual K V)
    (E A U : Submodule K V) (p q : ι → V) (t u : V →ₗ[K] W)
    (ambient : finrank K V = 180) (even : finrank K E = 120) (sep : Disjoint E A)
    (orth : A.map dual.toLinearMap ≤ (E ⊔ A).dualAnnihilator)
    (inc : span K (Set.range p) ≤ A)
    (x : finrank K (span K (Set.range p)) = 30)
    (y : finrank K (span K (Set.range q)) = 29)
    (low : finrank K U = 10) (sub : U ≤ span K (Set.range q))
    (vanish : U ≤ LinearMap.ker u)
    (constant : ∀ i, t (p i) = u (q i)) : finrank K (A.map t) ≤ 19 := by
  have top := negative_bound dual E A ambient even sep orth
  have lo := finrank_mono inc
  have ha : span K (Set.range p) = A := eq_of_le_of_finrank_eq inc (by omega)
  have hp : t '' Set.range p = u '' Set.range q := by
    rw [← Set.range_comp, ← Set.range_comp]
    exact congrArg Set.range (show t ∘ p = u ∘ q from funext constant)
  have hb := image_bound _ _ u sub vanish
  rw [← ha, Submodule.map_span, hp, ← Submodule.map_span]
  omega
end

/-- Rank of a reduced bilinear form gives the dimension after its pairing radical
is removed. This statement deliberately does not assume the form is perfect. -/
theorem ordinary_quotient {n : ℕ} (G : Mat n n) :
    finrank F ((Fin n → F) ⧸ LinearMap.ker G.mulVecLin) = G.rank :=
  G.mulVecLin.quotKerEquivRange.finrank_eq

end JFlat
