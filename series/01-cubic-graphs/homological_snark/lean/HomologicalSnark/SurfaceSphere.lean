import HomologicalSnark.EmbeddingFaces
import HomologicalSnark.BridgelessMatching
import TauCeti.AlgebraicTopology.Singular.Sphere
import TauCeti.AlgebraicTopology.Singular.Torus.Basic
import TauCeti.AlgebraicTopology.Cellular.RealProjective.Homology

/-! Singular Betti numbers for the sphere and the quotient associated to
each disk face. The calculations use the TauCeti sphere, torus and projective space results.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
namespace HomologicalSnark.Singular

noncomputable abbrev H₂ (X : TopCat.{0}) :=
  ((singularHomologyFunctor (ModuleCat.{0} F₂) 2).obj coeff).obj X

theorem sphere_H₁_zero (n : Nat) : IsZero (H₁ (TopCat.sphere.{0} (n+2))) := by
  exact TauCeti.isZero_singularHomologyFunctor_topCatSphere_of_ne coeff (q := 0) (n := n+2) (by omega)

noncomputable def sphere₂_H₂_iso : H₂ (TopCat.sphere.{0} 2) ≅ coeff :=
  ((TauCeti.reducedSingularHomologySuccIso coeff 1).app (TopCat.sphere.{0} 2)).symm ≪≫
    TauCeti.reducedSingularHomologyTopCatSphereIso coeff 2

noncomputable abbrev twoTorus := TopCat.of (Fin 2 → TopCat.sphere.{0} 1)
abbrev realProjectivePlane := TopCat.of (TauCeti.RealProjectiveSpace 2)

theorem torus_modTwo (i : ℕ) :
    Module.finrank F₂ (((singularHomologyFunctor (ModuleCat.{0} F₂) i).obj coeff).obj twoTorus) =
      Nat.choose 2 i := by
  have h := ModuleCat.finrank_singularHomology_torus coeff (Fin 2) i
  rw [Nat.card_fin,show Module.finrank F₂ coeff = 1 from Module.finrank_self F₂,mul_one] at h
  exact h

theorem projectivePlane_modTwo (i : ℕ) :
    Module.finrank F₂ (((singularHomologyFunctor (ModuleCat.{0} F₂) i).obj coeff).obj realProjectivePlane) =
      if i ≤ 2 then 1 else 0 :=
  TauCeti.RealProjectiveSpace.finrank_singularHomology_of_two_eq_zero (N := 2) (R := F₂) (by decide) i

theorem torus_graph_relation {G : Presentation m} (I : Incidence G) (cover : OddMatchingCover G)
    (f : realization I ⟶ twoTorus) :
    ∃ a b c : G.Cycle, G.Factor a.val ∧ G.Factor b.val ∧ G.Factor c.val ∧
      factorClass ((graphDrawing I).map f) a + factorClass ((graphDrawing I).map f) b =
        factorClass ((graphDrawing I).map f) c := by
  have h : Module.finrank F₂ (H₁ twoTorus) = 2 := torus_modTwo 1
  letI := Module.finite_of_finrank_eq_succ h
  exact graph_map_low_betti I cover f (by omega)

theorem projectivePlane_graph_relation {G : Presentation m} (I : Incidence G) (cover : OddMatchingCover G)
    (f : realization I ⟶ realProjectivePlane) :
    ∃ a b c : G.Cycle, G.Factor a.val ∧ G.Factor b.val ∧ G.Factor c.val ∧
      factorClass ((graphDrawing I).map f) a + factorClass ((graphDrawing I).map f) b =
        factorClass ((graphDrawing I).map f) c := by
  have h : Module.finrank F₂ (H₁ realProjectivePlane) = 1 := projectivePlane_modTwo 1
  letI := Module.finite_of_finrank_eq_succ h
  exact graph_map_low_betti I cover f (by omega)

theorem sphere₂_betti : Module.finrank F₂ (H₁ (TopCat.sphere.{0} 2)) = 0 ∧
    Module.finrank F₂ (H₂ (TopCat.sphere.{0} 2)) = 1 := by
  let _ := ModuleCat.isZero_iff_subsingleton.mp (sphere_H₁_zero 0)
  exact ⟨Module.finrank_zero_of_subsingleton (R := F₂) (M := _),
    sphere₂_H₂_iso.toLinearEquiv.finrank_eq.trans (Module.finrank_self F₂)⟩

/-- The assertion about arbitrary continuous maps to the sphere in
Theorem 3.1(b) holds for every bridgeless cubic graph. -/
theorem sphere_graph_relation {G : Presentation m} (I : Incidence G)
    (hb : CubicCuts.Bridgeless (BridgelessMatching.edgeList I))
    (f : realization I ⟶ TopCat.sphere.{0} 2) :
    ∃ a b c : G.Cycle, G.Factor a.val ∧ G.Factor b.val ∧ G.Factor c.val ∧
      factorClass ((graphDrawing I).map f) a + factorClass ((graphDrawing I).map f) b =
        factorClass ((graphDrawing I).map f) c := by
  obtain ⟨x,hx⟩ := BridgelessMatching.exists_factor I hb
  let a : G.Cycle := ⟨x,hx.isCycle⟩
  let _ := ModuleCat.isZero_iff_subsingleton.mp (sphere_H₁_zero 0)
  exact ⟨a,a,a,hx,hx,hx,Subsingleton.elim ..⟩

namespace EmbeddingFaces

/-- The singular Betti numbers of the compactified disk face of the
actual embedded graph, in degrees one and two. -/
theorem face_quotient_betti {X : Type} [TopologicalSpace X] {A : Set X} (t : Face A)
    (chart : region A t ≃ₜ Plane) :
    Module.finrank F₂ (H₁ (TopCat.of (OnePoint (region A t)))) = 0 ∧
    Module.finrank F₂ (H₂ (TopCat.of (OnePoint (region A t)))) = 1 := by
  let s : OnePoint (region A t) ≃ₜ TopCat.sphere.{0} 2 :=
    (faceSphere chart).trans Homeomorph.ulift.symm
  let e := TopCat.isoOfHomeo (X := TopCat.of (OnePoint (region A t))) (Y := TopCat.sphere.{0} 2) s
  let h (i : Nat) := ((singularHomologyFunctor (ModuleCat.{0} F₂) i).obj coeff).mapIso e
  exact ⟨(h 1).toLinearEquiv.finrank_eq.trans sphere₂_betti.1,
    (h 2).toLinearEquiv.finrank_eq.trans sphere₂_betti.2⟩

end EmbeddingFaces
end HomologicalSnark.Singular
