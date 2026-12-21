/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.TwoPointMatrices

/-! The two-point bound on one web in isolation. This argument uses
neither the other three corners nor a free lattice or its determinant.
The target can index any family of individual positive-degree tests. -/
namespace JFlat.Disk.Points.Source
noncomputable section
open Spherical.Fixed Spherical.Fixed.Ordinary Submodule Module W4Index

variable {a : Input} {D : View a.web[0]!} {C : Ordinary.Family D} {s : Sample}

def negative (C : Ordinary.Family D) : Set C.Generator :=
  {u | u.val.degree < 0 ∧ u.val.degree % 2 = 1}

abbrev column (C : Ordinary.Family D) (z : Point) := Expansion.observe C z
abbrev rays (C : Ordinary.Family D) (z : Point) (E : Set C.Generator) :=
  words (K:=K) (column C z) E

def read {I : Type} (C : Ordinary.Family D) (z : Point) (tests : I → C.Generator) :
    V →ₗ[K] (I → K) where
  toFun v i := dotProduct v (column C z (tests i))
  map_add' := by intro v w; funext i; exact add_dotProduct _ _ _
  map_smul' := by intro c v; funext i; exact smul_dotProduct _ _ _

variable (P : Expansion C) (H : Data a s) (inc : Includes C true)

theorem negative_degree (i : Fin 30) : H.negatives inc i ∈ negative C := by
  change ((realize inc (H.neg i)).val.degree < 0 ∧ (realize inc (H.neg i)).val.degree % 2 = 1)
  rw [realize_degree]
  exact H.negative i

include P in
theorem orthogonal :
    (rays C x (negative C)).map (dotProductEquiv K (Fin 180)).toLinearMap ≤
      (rays C x (Set.range (H.evens inc)) ⊔ rays C x (negative C)).dualAnnihilator := by
  rw [rays,words,map_span,← Set.range_comp]
  apply span_le.mpr
  rintro _ ⟨u,rfl⟩
  have hu : u.val.val.degree < 0 ∧ u.val.val.degree % 2 = 1 := u.property
  apply (mem_dualAnnihilator _).mpr
  have k : rays C x (Set.range (H.evens inc)) ⊔ rays C x (negative C) ≤
      LinearMap.ker (dotProductEquiv K (Fin 180) (column C x u.val)) := by
    apply sup_le
    · apply span_le.mpr
      rintro _ ⟨⟨_,i,rfl⟩,rfl⟩
      have he : (H.evens inc i).val.degree % 2 = 0 := by
        change (realize inc (H.even i)).val.degree % 2 = 0
        rw [realize_degree,H.parity]
      exact LinearMap.mem_ker.mpr ((P.observed H.dim u.val (H.evens inc i) x (.inl rfl)).trans
        (vanish (P.weight _ _) (.inr (by omega)) _))
    · apply span_le.mpr
      rintro _ ⟨v,rfl⟩
      have hv : v.val.val.degree < 0 := v.property.1
      exact LinearMap.mem_ker.mpr ((P.observed H.dim u.val v.val x (.inl rfl)).trans
        (vanish (P.weight _ _) (.inl (by omega)) _))
  exact fun _ h => LinearMap.mem_ker.mp (k h)

include P in
theorem separate : Disjoint (rays C x (Set.range (H.evens inc))) (rays C x (negative C)) := by
  apply Submodule.disjoint_def.mpr
  intro v he hn
  have k := orthogonal P H inc (show dotProductEquiv K (Fin 180) v ∈
    (rays C x (negative C)).map (dotProductEquiv K (Fin 180)).toLinearMap from ⟨v,hn,rfl⟩)
  exact H.regular inc v he fun w hw => (mem_dualAnnihilator _).mp k w (mem_sup_left hw)

variable {I : Type} (T : I → C.Generator) (ht : ∀ i, (T i).val.degree = 1)

include P ht in
theorem vanishes :
    rays C y (Set.range (H.negatives inc ∘ firstTen)) ≤ LinearMap.ker (read C y T) := by
  apply span_le.mpr
  rintro _ ⟨⟨_,i,rfl⟩,rfl⟩
  apply LinearMap.mem_ker.mpr
  funext j
  have e : (H.negatives inc (firstTen i)).val.degree = -3 := by
    change (realize inc (H.neg _)).val.degree = -3
    rw [realize_degree,H.low]
  exact (P.observed H.dim (H.negatives inc (firstTen i)) (T j) y (.inr rfl)).trans
    (vanish (P.weight _ _) (.inl (by rw [e,ht]; decide)) _)

include P H inc ht in
theorem limit : finrank K ((rays C x (negative C)).map (read C x T)) ≤ 19 := by
  let N := H.negatives inc
  apply arbitrary_testers (dotProductEquiv K (Fin 180)) (rays C x (Set.range (H.evens inc)))
    (rays C x (negative C)) (rays C y (Set.range (N ∘ firstTen)))
    (column C x ∘ N) (column C y ∘ N) (read C x T) (read C y T)
    (by rw [finrank_pi,Fintype.card_fin])
    (Data.move_dim (H.span_eq inc H.even x) H.ranks.even) (separate P H inc) (orthogonal P H inc)
  · apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact subset_span ⟨⟨N i,negative_degree H inc i⟩,rfl⟩
  · rw [← words_range]
    exact Data.move_dim (H.span_eq inc H.neg x) H.ranks.nx
  · rw [← words_range]
    exact Data.move_dim (H.span_eq inc H.neg y) H.ranks.ny
  · exact Data.move_dim (H.low_eq inc) H.ranks.low
  · rw [← words_range]
    exact Evaluations.mono _ (Set.range_comp_subset_range _ _)
  · exact vanishes P H inc T ht
  · intro i
    funext j
    have b : (N i).val.degree < 0 := (negative_degree H inc i).1
    exact (P.observed H.dim (N i) (T j) x (.inl rfl)).trans
      ((invariant (P.weight _ _) (by rw [ht]; omega) _ _).trans
        (P.observed H.dim (N i) (T j) y (.inr rfl)).symm)

end
end JFlat.Disk.Points.Source
