/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Results
import JFlat.Tester
import JFlat.Algebra
import JFlat.Modules

namespace JFlat
open Module Submodule

section
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The geometric input to the two-point argument. The last field asks for
dual ordinary tests on a basis of the d-dimensional degree -1 quotient.
Their d columns are the identity, hence remain independent in K. -/
structure TestData (K V ι : Type) [Field K] [AddCommGroup V] [Module K V]
    (d : ℕ) where
  dual : V ≃ₗ[K] Module.Dual K V
  E : Submodule K V
  A : Submodule K V
  U : Submodule K V
  p : ι → V
  q : ι → V
  t : V →ₗ[K] (Fin d → K)
  u : V →ₗ[K] (Fin d → K)
  ambient : finrank K V = 180
  even : finrank K E = 120
  sep : Disjoint E A
  orth : A.map dual.toLinearMap ≤ (E ⊔ A).dualAnnihilator
  inc : span K (Set.range p) ≤ A
  x : finrank K (span K (Set.range p)) = 30
  y : finrank K (span K (Set.range q)) = 29
  low : finrank K U = 10
  sub : U ≤ span K (Set.range q)
  vanish : U ≤ LinearMap.ker u
  constant : ∀ i, t (p i) = u (q i)
  tests : ∀ j, (1 : Matrix (Fin d) (Fin d) K).col j ∈ A.map t

/-- A binary factorization through the ordinary basis proves the lower
bound. Dual testers over the evaluation field prove the upper bound. -/
theorem w4_degree {ι : Type} {d : ℕ} (T : TestData K V ι d)
    (z : WResult) (hz : w4FromRotation = some z)
    (P : Mat 432 d) (Q : Mat d 324) (pair : decode 432 324 z.block = P * Q) :
    d = 19 := by
  have h := arbitrary_testers T.dual T.E T.A T.U T.p T.q T.t T.u T.ambient
    T.even T.sep T.orth T.inc T.x T.y T.low T.sub T.vanish T.constant
  have le : span K (Set.range (1 : Matrix (Fin d) (Fin d) K).col) ≤ T.A.map T.t := by
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact T.tests j
  have bound := finrank_mono le
  rw [← Matrix.rank_eq_finrank_span_cols, Matrix.rank_one, Fintype.card_fin] at bound
  obtain ⟨v,eq,hv⟩ := w4_certificate
  have eqv : v = z := Option.some.inj (eq.symm.trans hz)
  subst v
  have low := hv.fullBlock
  rw [pair] at low
  have r := Matrix.rank_mul_le_left P Q
  have s := Matrix.rank_le_width P
  omega
end

section
variable {K L R : Type} [Field K] [AddCommGroup L] [Module K L]
    [AddCommGroup R] [Module K R]

/-- The preimage of a line under the map on lifts. -/
theorem extension_line (M A : Submodule K L) (π : L →ₗ[K] R)
    (ker : LinearMap.ker π = M) (sub : M ≤ A) (r : L)
    (line : A.map π = K ∙ π r) : A = M ⊔ K ∙ r := by
  have pull : ∀ x, π x ∈ A.map π → x ∈ A := by
    rintro x ⟨y,hy,e⟩
    have k : x - y ∈ M := by rw [← ker, LinearMap.mem_ker, map_sub, e, sub_self]
    simpa using A.add_mem (sub k) hy
  apply le_antisymm
  · intro x hx
    have e : π x ∈ K ∙ π r := line ▸ (show π x ∈ A.map π from ⟨x,hx,rfl⟩)
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp e
    have h : x - c • r ∈ M := by
      rw [← ker,LinearMap.mem_ker,map_sub,map_smul,hc,sub_self]
    exact Submodule.mem_sup.mpr ⟨_,h,_,Submodule.mem_span_singleton.mpr ⟨c,rfl⟩,
      sub_add_cancel _ _⟩
  · apply sup_le sub
    apply (span_singleton_le_iff_mem r A).mpr
    apply pull
    rw [line]
    exact Submodule.mem_span_singleton_self _

/-- Proposition 5.4 after the determinant and graded image steps.
The lifts r and s are r₁/E and r₅/E. The last premise identifies the
specialization of the second enlargement with the degree count in the paper. -/
theorem ordinary_alternatives (M A : Submodule K L) (π : L →ₗ[K] R)
    (ker : LinearMap.ker π = M) (sub : M ≤ A) (r s : L)
    [FiniteDimensional K (A.map π)]
    (proper : A ≠ M → finrank K (A.map π) = 1)
    (graded : ∀ w ∈ A.map π, ∃ a b : K, w = a • π r + b • π s ∧
      a • π r ∈ A.map π ∧ b • π s ∈ A.map π)
    {d : ℕ} (count : d = 19) (five : A = M ⊔ K ∙ s → d = 20) :
    A = M ∨ A = M ⊔ K ∙ r := by
  by_cases e : A = M
  · exact Or.inl e
  rcases radical_alternatives (A.map π) (π r) (π s) (proper e) graded with h | h
  · exact Or.inr (extension_line M A π ker sub r h)
  · have := five (extension_line M A π ker sub s h)
    omega
end
end JFlat
