import HomologicalSnark.EmbeddingBetti
import HomologicalSnark.SevenRegions

/-! The singular obstruction on both Blanusa graphs under the original
cellular-embedding hypothesis, without any prescribed face walks.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open CategoryTheory Set
open scoped Classical
noncomputable section
namespace HomologicalSnark.Singular
open Presentation
open EmbeddingFaces (Face region Plane)

variable {X : TopCat.{0}} [T2Space X] [ChartedSpace Plane X] [ConnectedSpace X] [CompactSpace X]

/-- All ambient classes on the target of either embedding are graph classes. -/
theorem blanusa_generates {G : Presentation 27} (_which : G = blanusaOne ∨ G = blanusaTwo)
    (J : Incidence G) (g : realization J ⟶ X) (inj : Function.Injective g)
    (disk : ∀ t : Face (range g), region (range g) t ≃ₜ Plane) :
    Function.Surjective (factorClass ((graphDrawing J).map g)) := by
  exact cellular_generates J g inj disk

private def delta (i j : Fin 7) : F₂ := if i = j then 1 else 0

private def unitCoord (i : Fin 7) (j : Fin 6) : F₂ := delta i j.succ - delta i 0

private theorem unit_apply (i j : Fin 7) :
    Fin.cases (motive := fun _ : Fin 7 => F₂) (0:F₂) (unitCoord i) j = delta i j - delta i 0 := by
  cases j using Fin.cases <;> simp [unitCoord]

private theorem unit_ne (i : Fin 7) : unitCoord i ≠ 0 := by
  have : ∀ i : Fin 7, ∃ j : Fin 6, unitCoord i j ≠ 0 := by decide
  obtain ⟨j,h⟩ := this i
  exact fun eq => h (congrFun eq j)

private theorem unit_inj : Function.Injective unitCoord := by
  have : ∀ i j : Fin 7, i ≠ j → ∃ t : Fin 6, unitCoord i t ≠ unitCoord j t := by decide
  intro i j eq
  by_contra ne
  obtain ⟨t,h⟩ := this i j ne
  exact h (congrFun eq t)

/-- The seven choices of a distinguished face, modulo the
one constant relation, produce seven distinct nonzero graph cycles.
Each bounds in the ambient surface and uses only edges incident with
that face. This suffices for the checked packing obstruction. -/
theorem blanusaOne_cellular_embedding (J : Incidence blanusaOne)
    (g : realization J ⟶ X) (inj : Function.Injective g)
    (disk : ∀ t : Face (range g), region (range g) t ≃ₜ Plane)
    (four : Module.finrank F₂ (H₁ X) = 4) :
    ∃ a b c : blanusaOne.Cycle, blanusaOne.Factor a.val ∧ blanusaOne.Factor b.val ∧
      blanusaOne.Factor c.val ∧ factorClass ((graphDrawing J).map g) a +
      factorClass ((graphDrawing J).map g) b = factorClass ((graphDrawing J).map g) c := by
  obtain ⟨fin,small,eq⟩ := blanusa_embedding_betti (.inl rfl) J g inj disk
  have card : Nat.card (Face (range g)) = 7 := by omega
  let f : Fin (6+1) ≃ Face (range g) := (Finite.equivFinOfCardEq card).symm
  have count : Nat.card blanusaOne.Cycle = 2^(Module.finrank F₂ (H₁ X)+6) := by
    rw [four]; exact blanusaOne_cycle_card
  obtain ⟨p,hp,locality⟩ := cycle_bijection J g inj f disk count
  let a (b : Fin 6 → F₂) := p.symm (0,b)
  have pa (b) : p (a b) = (0,b) := p.apply_symm_apply _
  let z (i : Fin 7) := cycleSum (a (unitCoord i)) (a 0)
  have nz (i : Fin 7) : (z i).val ≠ 0 := by
    intro h
    have h' : a (unitCoord i) = a 0 := Subtype.ext ((BitVec.xor_eq_zero_iff.mp h))
    have q := congrArg p h'
    rw [pa,pa] at q
    exact unit_ne i (congrArg Prod.snd q)
  have injective : Function.Injective z := by
    intro i j eq
    have bits := congrArg Subtype.val eq
    have h : a (unitCoord i) = a (unitCoord j) :=
      Subtype.ext ((BitVec.xor_left_inj (a 0).val).mp bits)
    have q := congrArg p h
    rw [pa,pa] at q
    exact unit_inj (congrArg Prod.snd q)
  have null (i : Fin 7) : factorClass ((graphDrawing J).map g) (z i) = 0 := by
    unfold z
    rw [factorClass_add,← hp,← hp,pa,pa]
    exact zero_add _
  have hit (e : Fin 27) (i : Fin 7) (bit : (z i).val.getLsbD e.val = true) :
      touchesEdge J g inj e (f i) := by
    by_contra no
    have same := locality (a (unitCoord i)) (a 0) (by rw [pa,pa]) e (-delta i 0) (by
      intro j hj
      have ne : i ≠ j := fun eq => no (eq.symm ▸ hj)
      rw [pa,pa]
      change Fin.cases (motive := fun _ : Fin 7 => F₂) (0:F₂) (unitCoord i) j - Fin.cases (motive := fun _ : Fin 7 => F₂) (0:F₂) (0 : Fin 6 → F₂) j = _
      have zero : Fin.cases (motive := fun _ : Fin 7 => F₂) (0:F₂) (0 : Fin 6 → F₂) j = 0 := by
        cases j using Fin.cases <;> simp
      rw [unit_apply,zero,sub_zero,show delta i j = 0 by simp [delta,ne],zero_sub])
    change ((a (unitCoord i)).val ^^^ (a 0).val).getLsbD e.val = true at bit
    rw [BitVec.getLsbD_xor,same] at bit
    simp at bit
  apply seven_null_cycles _ z injective nz null
  intro e
  let s := Finset.univ.filter fun i => (z i).val.getLsbD e.val = true
  let toFace (i : s) : {t // touchesEdge J g inj e t} :=
    ⟨f i.val,hit _ _ (Finset.mem_filter.mp i.property).2⟩
  have h := Nat.card_le_card_of_injective toFace (fun _ _ eq =>
    Subtype.ext (f.injective (congrArg Subtype.val eq)))
  rw [Nat.card_eq_fintype_card (α := ↥s),Fintype.card_coe] at h
  exact h.trans (touches_bound J g inj disk e)

theorem blanusa_cellular_embedding {G : Presentation 27} (which : G = blanusaOne ∨ G = blanusaTwo)
    (J : Incidence G) (g : realization J ⟶ X) (inj : Function.Injective g)
    (disk : ∀ t : Face (range g), region (range g) t ≃ₜ Plane)
    (four : Module.finrank F₂ (H₁ X) = 4) :
    ∃ a b c : G.Cycle, G.Factor a.val ∧ G.Factor b.val ∧ G.Factor c.val ∧
      factorClass ((graphDrawing J).map g) a + factorClass ((graphDrawing J).map g) b =
        factorClass ((graphDrawing J).map g) c := by
  obtain ⟨_,small,_⟩ := blanusa_embedding_betti which J g inj disk
  rcases which with rfl|rfl
  · exact blanusaOne_cellular_embedding J g inj disk four
  · apply singular_relation_of_rank
    rw [four]
    exact blanusaTwo_no_rank_four_map

end HomologicalSnark.Singular
end
