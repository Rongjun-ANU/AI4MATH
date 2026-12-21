/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ClosedKR

/-! Ranks of arbitrary rectangular tester matrices survive field
extension. A minor of the original matrix attains the full rank. -/
namespace JFlat.Disk.Samples
noncomputable section
open Matrix Module Submodule

variable {I J : Type} [Fintype I] [Fintype J] {K L : Type} [Field K] [Field L]

theorem columns (M : Matrix I J K) (n : ℕ) (h : M.rank = n) :
    ∃ s : Fin n → J, (M.submatrix id s).rank = n ∧
      ∃ B : Matrix (Fin n) J K, M = M.submatrix id s * B := by
  classical
  obtain ⟨T,t,_,e,l⟩ := exists_linearIndependent' K M.col
  let _ : Finite T := l.finite
  let _ := Fintype.ofFinite T
  have card : Fintype.card T = n := by
    rw [← finrank_span_eq_card l,e,← M.rank_eq_finrank_span_cols,h]
  let u := (Fintype.equivFinOfCardEq card).symm
  let s := t ∘ u
  let A := M.submatrix id s
  have col : Set.range A.col = Set.range (M.col ∘ t) := by
    exact u.surjective.range_comp (M.col ∘ t)
  have span : span K (Set.range A.col) = span K (Set.range M.col) := col ▸ e
  have onto (j : J) : ∃ y, A.mulVecLin y = M.col j := by
    change M.col j ∈ LinearMap.range A.mulVecLin
    rw [range_mulVecLin,span]
    exact subset_span (Set.mem_range_self _)
  choose b hb using onto
  refine ⟨s,?_,Matrix.of fun i j => b j i,?_⟩
  · change A.rank = n
    rwa [rank_eq_finrank_span_cols,span,← M.rank_eq_finrank_span_cols]
  · ext i j : 1
    exact (congrFun (hb j) i).symm

theorem minor (M : Matrix I J K) (n : ℕ) (h : M.rank = n) :
    ∃ (r : Fin n → I) (s : Fin n → J), (M.submatrix r s).rank = n := by
  obtain ⟨s,t,_⟩ := columns M n h
  obtain ⟨r,u,_⟩ := columns (M.submatrix id s)ᵀ n (by rw [rank_transpose,t])
  exact ⟨r,s,by rw [← rank_transpose]; exact u⟩

theorem extend (f : K →+* L) (M : Matrix I J K) :
    (M.map f).rank = M.rank := by
  classical
  let n := M.rank
  obtain ⟨s,h,B,b⟩ := columns M n rfl
  let A := M.submatrix id s
  have sur : Function.Surjective (fun x => x ᵥ* A) :=
    vecMul_surjective_iff_rank_eq_card.mpr (h.trans (Fintype.card_fin _).symm)
  choose a ha using fun i : Fin n => sur ((1 : Matrix (Fin n) (Fin n) K).row i)
  let R : Matrix (Fin n) I K := Matrix.of a
  have inv : R * A = 1 := by ext i j : 1; exact congrFun (ha i) j
  have low := rank_mul_le_right (R.map f) (A.map f)
  rw [← Matrix.map_mul,inv,Matrix.map_one _ (map_zero f) (map_one f),rank_one,
      Fintype.card_fin] at low
  apply le_antisymm
  · have e : M.map f = A.map f * B.map f := by
      rw [← Matrix.map_mul]
      exact congrArg (fun Q => Matrix.map Q f) b
    rw [e]
    exact (rank_mul_le_left _ _).trans
      ((rank_le_card_width _).trans (Fintype.card_fin _).le)
  · exact low.trans ((M.map f).rank_submatrix_le id s)

end
end JFlat.Disk.Samples
