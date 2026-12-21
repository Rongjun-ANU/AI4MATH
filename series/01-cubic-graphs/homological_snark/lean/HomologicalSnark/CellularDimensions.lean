import HomologicalSnark.CellularBetti

/-! The three mod-two cellular Betti numbers of connected signed face walks.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.CellularBetti.Walks
open Module Matrix
open scoped Matrix

variable [Fintype V] [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq F]
variable (W : Walks V E F)

abbrev H₀ := (V → K) ⧸ LinearMap.range W.d₁
noncomputable abbrev H₂ := LinearMap.ker W.d₂

/-- The degree-zero quotient records one connected component. The unique
nonzero two-cycle over the binary field uses every face. The middle
dimension is determined by the three cell counts. -/
theorem betti_numbers [Nonempty V] [Nonempty F]
    (primal : ConnectedEnds (fun e => W.ends e 0) (fun e => W.ends e 1))
    (dual : ConnectedEnds (fun e => W.face (e,0)) (fun e => W.face (e,1))) :
    finrank K W.H₀ = 1 ∧
      finrank K W.H₁ + Fintype.card V + Fintype.card F = Fintype.card E + 2 ∧
      finrank K W.H₂ = 1 := by
  classical
  have p : finrank K (LinearMap.range W.d₁) + 1 = Fintype.card V := by
    change (incidence _ _)ᵀ.rank + 1 = _
    rw [Matrix.rank_transpose]
    exact incidence_rank _ _ primal
  have d : finrank K (LinearMap.range W.d₂) + 1 = Fintype.card F :=
    incidence_rank _ _ dual
  have degreeZero := (LinearMap.range W.d₁).finrank_quotient_add_finrank
  have degreeTwo := LinearMap.finrank_range_add_finrank_ker W.d₂
  rw [finrank_pi] at degreeZero degreeTwo
  change finrank K W.H₀ + finrank K (LinearMap.range W.d₁) = _ at degreeZero
  change finrank K (LinearMap.range W.d₂) + finrank K W.H₂ = _ at degreeTwo
  exact ⟨by omega, W.betti_count primal dual, by omega⟩

end HomologicalSnark.CellularBetti.Walks
