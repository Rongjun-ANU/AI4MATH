import HomologicalSnark.SingularCycles
import Mathlib.Topology.Category.TopCat.Limits.Basic

/-! The geometric graph obtained by attaching both ends of each interval.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open CategoryTheory CategoryTheory.Limits
open scoped Simplicial

namespace HomologicalSnark.Singular
open Presentation

private noncomputable abbrev simplex (n : Nat) : TopCat.{0} := SimplexCategory.toTop.obj ⦋n⦌
private noncomputable abbrev cell (V E : Type) : V ⊕ E → TopCat.{0} :=
  Sum.elim (fun _ => simplex 0) (fun _ => simplex 1)

private noncomputable def toVertex {V E : Type} (ends : E → Fin 2 → V) :
    (∐ fun _ : E × Fin 2 => simplex 0) ⟶ (∐ (cell V E)) :=
  Sigma.desc (f := fun _ : E × Fin 2 => simplex 0) fun ei => Sigma.ι (cell V E) (.inl (ends ei.1 ei.2))

private noncomputable def toEdge (V E : Type) :
    (∐ fun _ : E × Fin 2 => simplex 0) ⟶ (∐ (cell V E)) :=
  Sigma.desc (f := fun _ : E × Fin 2 => simplex 0) fun ei =>
    SimplexCategory.toTop.map (SimplexCategory.δ ei.2) ≫ Sigma.ι (cell V E) (.inr ei.1)

theorem cell_identification {J : Type} (D : J → TopCat.{0}) {A : TopCat.{0}}
    (l r : ∀ j, D j ⟶ A) (j : J) :
    l j ≫ coequalizer.π (Sigma.desc l) (Sigma.desc r) = r j ≫ coequalizer.π (Sigma.desc l) (Sigma.desc r) := by
  let π := coequalizer.π (Sigma.desc l) (Sigma.desc r)
  calc l j ≫ π = (Sigma.ι D j ≫ Sigma.desc l) ≫ π := by rw [Sigma.ι_comp_desc]
       _ = Sigma.ι D j ≫ (Sigma.desc r ≫ π) := (Category.assoc ..).trans
         (congrArg (fun k => Sigma.ι D j ≫ k) (coequalizer.condition (Sigma.desc l) (Sigma.desc r)))
       _ = r j ≫ π := by rw [← Category.assoc,Sigma.ι_comp_desc]

theorem cell_condition {J : Type} {D : J → TopCat.{0}} {A Y : TopCat.{0}}
    (l r : ∀ j, D j ⟶ A) (f : A ⟶ Y) (h : ∀ j, l j ≫ f = r j ≫ f) :
    Sigma.desc l ≫ f = Sigma.desc r ≫ f := by
  apply Sigma.hom_ext
  intro j
  exact (Category.assoc ..).symm.trans <| (congrArg (· ≫ f) (Sigma.ι_comp_desc l j)).trans <|
    (h j).trans <| (congrArg (· ≫ f) (Sigma.ι_comp_desc r j).symm).trans (Category.assoc ..)

/-- A disjoint union of points and closed geometric 1-simplices, with the
two endpoints of each simplex identified with their incident vertices. -/
noncomputable def graphSpace {V E : Type} (ends : E → Fin 2 → V) : TopCat.{0} :=
  coequalizer (toEdge V E) (toVertex ends)

private noncomputable def includeCell {V E : Type} (ends : E → Fin 2 → V) (i : V ⊕ E) :
    cell V E i ⟶ graphSpace ends := Sigma.ι (cell V E) i ≫ coequalizer.π _ _

noncomputable def point {V E : Type} (ends : E → Fin 2 → V) (v : V) : (Sing (graphSpace ends)) _⦋0⦌ :=
  ⟨includeCell ends (.inl v)⟩

noncomputable def interval {V E : Type} (ends : E → Fin 2 → V) (e : E) : (Sing (graphSpace ends)) _⦋1⦌ :=
  ⟨includeCell ends (.inr e)⟩

/-- Continuous maps out of the realized graph, specified on its vertices and intervals. -/
noncomputable def graphDesc {V E : Type} (ends : E → Fin 2 → V) {Y : TopCat.{0}}
    (v : V → (simplex 0 ⟶ Y)) (p : E → (simplex 1 ⟶ Y))
    (h : ∀ e i, SimplexCategory.toTop.map (SimplexCategory.δ i) ≫ p e = v (ends e i)) :
    graphSpace ends ⟶ Y := by
  let piece : ∀ j : V ⊕ E, cell V E j ⟶ Y := fun j => Sum.rec v p j
  refine coequalizer.desc (Sigma.desc piece) ?_
  apply cell_condition
  rintro ⟨e,i⟩
  exact (Category.assoc ..).trans <|
    (congrArg (SimplexCategory.toTop.map (SimplexCategory.δ i) ≫ ·) (Sigma.ι_comp_desc piece (.inr e))).trans <|
    (h e i).trans (Sigma.ι_comp_desc piece (.inl (ends e i))).symm

theorem interval_graphDesc {V E : Type} (ends : E → Fin 2 → V) {Y : TopCat.{0}}
    (v : V → (simplex 0 ⟶ Y)) (p : E → (simplex 1 ⟶ Y)) (h) (e : E) :
    (interval ends e).down ≫ graphDesc ends v p h = p e := by
  let pieces : ∀ j : V ⊕ E, cell V E j ⟶ Y := fun j => Sum.rec v p j
  have fac : coequalizer.π (toEdge V E) (toVertex ends) ≫ graphDesc ends v p h = Sigma.desc pieces :=
    coequalizer.π_desc ..
  exact (Category.assoc ..).trans <|
    (congrArg (Sigma.ι (cell V E) (.inr e) ≫ ·) fac).trans (Sigma.ι_comp_desc pieces (.inr e))

theorem interval_face {V E : Type} (ends : E → Fin 2 → V) (e : E) (i : Fin 2) :
    (Sing (graphSpace ends)).δ i (interval ends e) = point ends (ends e i) := by
  apply congrArg ULift.up
  change SimplexCategory.toTop.map (SimplexCategory.δ i) ≫ includeCell ends (.inr e) =
    includeCell ends (.inl (ends e i))
  exact (Category.assoc (SimplexCategory.toTop.map (SimplexCategory.δ i))
    (Sigma.ι (cell V E) (.inr e)) (coequalizer.π (toEdge V E) (toVertex ends))).symm.trans
    (cell_identification (fun _ : E × Fin 2 => simplex 0)
      (fun ei => SimplexCategory.toTop.map (SimplexCategory.δ ei.2) ≫ Sigma.ι (cell V E) (.inr ei.1))
      (fun ei => Sigma.ι (cell V E) (.inl (ends ei.1 ei.2))) (e,i))

noncomputable abbrev realization {G : Presentation m} (I : Incidence G) := graphSpace I.ends

noncomputable def graphDrawing {G : Presentation m} (I : Incidence G) : Drawing I (realization I) where
  vertex := point I.ends
  edge := interval I.ends
  endpoint := interval_face I.ends

/-- A continuous map on a graph with an odd cover forces a relation on the
actual singular classes whenever the target has first Betti number at most 3. -/
theorem graph_map_low_betti {G : Presentation m} (I : Incidence G) (cover : OddMatchingCover G)
    {Y : TopCat.{0}} (f : realization I ⟶ Y) [Module.Finite F₂ (H₁ Y)]
    (small : Module.finrank F₂ (H₁ Y) ≤ 3) :
    ∃ a b c : G.Cycle, G.Factor a.val ∧ G.Factor b.val ∧ G.Factor c.val ∧
      factorClass ((graphDrawing I).map f) a + factorClass ((graphDrawing I).map f) b =
        factorClass ((graphDrawing I).map f) c := odd_cover_singular_relation cover (graphDrawing I) f small

/-- The second-graph conclusion of Theorem 5.1(b) for every continuous map
into any target of first mod-two Betti number four. -/
theorem blanusaTwo_graph_map {Y : TopCat.{0}} (f : realization secondIncidence ⟶ Y)
    [Module.Finite F₂ (H₁ Y)] (betti : Module.finrank F₂ (H₁ Y) = 4) :
    ∃ a b c : blanusaTwo.Cycle, blanusaTwo.Factor a.val ∧ blanusaTwo.Factor b.val ∧
      blanusaTwo.Factor c.val ∧
      factorClass ((graphDrawing secondIncidence).map f) a +
        factorClass ((graphDrawing secondIncidence).map f) b = factorClass ((graphDrawing secondIncidence).map f) c := by
  apply singular_relation_of_rank
  rw [betti]
  exact blanusaTwo_no_rank_four_map

end HomologicalSnark.Singular
