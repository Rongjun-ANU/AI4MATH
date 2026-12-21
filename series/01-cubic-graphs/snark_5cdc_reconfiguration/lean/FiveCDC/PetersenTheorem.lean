-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.Group
import FiveCDC.RawCount
namespace FiveCDC.P
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

theorem simple_edges : ((List.finRange 25).map (fun u =>
    ((List.finRange 25).filter (fun v => decide (u < v) && incidenceB u v)).length)).sum = 30 ∧
    2 * (30 : ℕ) = 60 := by decide +kernel

theorem exchange : ∀ t b i, ∃ j, ∀ e,
    bits (pent (!b) j) e = bits (pent b i) (te t e) := by decide +kernel

-- A second proof of the invariant used in the text. A proper switch
-- cannot take both pentagons when these are the only two.
theorem eight_cycle : ∀ b, ∀ i j : Fin 6, i ≠ j →
    span (pent b i ^^^ pent b j) = 8 ∧ Atom (pent b i ^^^ pent b j) := by decide +kernel

theorem ordered : ∃ e : Fin 6000 ≃ Cover petersen, Function.Bijective e := by
  let f : Index × Equiv.Perm Col → Cover petersen := fun z =>
    ⟨rep z.1 ∘ z.2,Same.valid ⟨z.2,fun _ => rfl⟩ (good z.1)⟩
  have b : Function.Bijective f := by
    constructor
    · rintro ⟨x,σ⟩ ⟨y,τ⟩ e
      have h : rep x ∘ σ = rep y ∘ τ := congrArg Subtype.val e
      have q : Same (rep x) (rep y) := by
        refine ⟨τ.symm.trans σ,fun i => ?_⟩
        simpa using (congrFun h (τ.symm i)).symm
      have k := sep q
      subst y
      have r : σ = τ := Equiv.ext fun i => free covered noFour (good x) (congrFun h i)
      rw [r]
    · intro a
      obtain ⟨x,σ,h⟩ := exhaustive _ a.property
      exact ⟨(x,σ),Subtype.ext (funext h).symm⟩
  have he : Fintype.card (Index × Equiv.Perm Col) = 6000 := by
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,
      Fintype.card_perm,Fintype.card_fin]; rfl
  let e := (Fintype.equivFinOfCardEq he).symm.trans (Equiv.ofBijective f b)
  exact ⟨e,e.bijective⟩

theorem star_labels (v : V) (a b : Port) : a ≠ b → star v a ≠ star v b :=
  (show ∀ u i j, i ≠ j → star u i ≠ star u j by decide +kernel) v a b

theorem face_counts : ∀ b : Bool, ∀ u : Fin 25,
    ((faceList (b,u)).filter (fun m => decide (pentagon b m))).length =
      (if u.val < 10 then 3 else 2) ∧
    ((faceList (b,u)).filter (fun m => decide (pentagon (!b) m))).length = 0 := by decide +kernel

theorem euler : (10 : ℤ) - 15 + 6 = 1 ∧ (10 : ℤ) - 15 + 5 = 0 := by decide

theorem theorem31 :
    Function.Bijective point ∧
    (∀ x y, Adj (point x) (point y) ↔ AdjP x y) ∧
    (∀ x y, Path petersen (rep x) (rep y) ↔ x.1 = y.1) ∧
    total petersen = 50 ∧ kappa petersen = 2 ∧
    (∀ b, size (basin b) = 25) ∧
    (∀ x i, Circuit petersen (rep x i)) ∧
    (∀ x y, Adj (point x) (point y) → (Orientable x ↔ ¬Orientable y)) :=
  ⟨point_bijective,subdivision,two_components,initial.states,initial.components,basin_size,
    cycles,fun _ _ h => reverses h⟩
end FiveCDC.P
