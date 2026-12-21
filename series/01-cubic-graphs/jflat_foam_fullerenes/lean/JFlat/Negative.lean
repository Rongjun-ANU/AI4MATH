/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Boundary

/-! A negative half of an odd graded pairing controls the whole
radical quotient. No finite generation of the incoming foams is used. -/
namespace JFlat.Negative
noncomputable section
open Module Submodule
variable {A : Boundary} {n m : ℕ}

/-- The negative span can be bounded before taking its image under
the map that closes against every homogeneous tester. -/
theorem image (Y : Mat m n) (L : Vec m →ₗ[F] (A.Foam → F))
    (words : Fin n → A.Foam) (reads : ∀ i, L (Y.col i) = A.closed (words i)) :
    let U := span F (Set.range (A.closed ∘ words))
    FiniteDimensional F U ∧ finrank F U ≤ Y.rank := by
  let W := span F (Set.range Y.col)
  let h : span F (Set.range (A.closed ∘ words)) ≤ LinearMap.range (L.domRestrict W) := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨⟨Y.col i,subset_span ⟨i,rfl⟩⟩,reads i⟩
  let : FiniteDimensional F W := by infer_instance
  refine ⟨finiteDimensional_of_le h,?_⟩
  rw [Matrix.rank_eq_finrank_span_cols]
  exact (finrank_mono h).trans (LinearMap.finrank_range_le (L.domRestrict W))

/-- The full closing map factors through U and its dual. A generator
in degree zero is allowed provided it pairs to zero. -/
theorem bound (degree : A.Foam → ℤ) (U : Submodule F (A.Foam → F))
    [FiniteDimensional F U] (small : finrank F U ≤ n)
    (sym : ∀ x y, A.closed x y = A.closed y x)
    (opposite : ∀ x y, A.closed x y ≠ 0 → degree x + degree y = 0)
    (zero : ∀ x, degree x = 0 → A.closed x = 0)
    (neg : ∀ x, degree x < 0 → A.closed x ∈ U) : A.Bound (n+n) := by
  let a : A.Foam → U := fun x => if h : degree x < 0 then ⟨_,neg x h⟩ else 0
  let post : (U × Module.Dual F U) →ₗ[F] (A.Foam → F) :=
    { toFun := fun z y => z.1.val y + z.2 (a y)
      map_add' := by intro x y; funext t; simp; abel
      map_smul' := by intro c x; funext t; simp [mul_add] }
  have off (x y : A.Foam) (h : degree x + degree y ≠ 0) : A.closed x y = 0 :=
    by_contra fun ne => h (opposite x y ne)
  have row (x : A.Foam) : A.closed x ∈ LinearMap.range post := by
    refine ⟨(a x,(LinearMap.proj x).comp U.subtype),?_⟩
    funext y
    change (a x).val y + (a y).val x = A.closed x y
    by_cases p : degree x < 0
    · by_cases q : degree y < 0
      · simp [a,p,q,off y x (by omega)]
      · simp [a,p,q]
    · by_cases q : degree y < 0
      · simp [a,p,q,sym y x]
      · by_cases t : degree x = 0
        · simp [a,p,q,zero x t]
        · simp [a,p,q,off x y (by omega)]
  have sub : LinearMap.range A.close ≤ LinearMap.range post := by
    rintro _ ⟨v,rfl⟩
    induction v using Finsupp.induction_linear with
    | zero => rw [map_zero]; exact zero_mem _
    | add x y h k => rw [map_add]; exact add_mem h k
    | single x c =>
      rw [Boundary.close,Finsupp.linearCombination_single]
      exact Submodule.smul_mem _ _ (row x)
  let : FiniteDimensional F (LinearMap.range A.close) := finiteDimensional_of_le sub
  refine ⟨Module.Finite.equiv A.close.quotKerEquivRange.symm,?_⟩
  rw [A.close.quotKerEquivRange.finrank_eq]
  refine (finrank_mono sub).trans ((LinearMap.finrank_range_le post).trans ?_)
  rw [Module.finrank_prod,Subspace.dual_finrank_eq]
  omega

end
end JFlat.Negative
