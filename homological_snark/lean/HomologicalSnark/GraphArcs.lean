import HomologicalSnark.GraphSupport
import HomologicalSnark.EmbeddingFaces
import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex

/-! Intrinsic cells of the geometric realization of a loopless graph.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open CategoryTheory CategoryTheory.Limits Set Convexity
open scoped unitInterval Simplicial
noncomputable section
namespace HomologicalSnark.Singular
open SurfaceTopology

variable {V E : Type} (ends : E → Fin 2 → V)

abbrev vmap (v : V) : SimplexCategory.toTop.obj ⦋0⦌ ⟶ graphSpace ends := (point ends v).down
abbrev emap (e : E) : SimplexCategory.toTop.obj ⦋1⦌ ⟶ graphSpace ends := (interval ends e).down

def vtx (v : V) : graphSpace ends := vmap ends v (ULift.up (StdSimplex.single 0))

def seg (e : E) : C(I,graphSpace ends) where
  toFun t := emap ends e (ULift.up (StdSimplex.homeomorphI.symm t))
  continuous_toFun := (emap ends e).hom.continuous.comp
    (continuous_uliftUp.comp StdSimplex.homeomorphI.symm.continuous)

theorem seg_ends (e : E) : seg ends e 0 = vtx ends (ends e 1) ∧
    seg ends e 1 = vtx ends (ends e 0) := by
  have h (i : Fin 2) := congrArg (fun s : (Sing (graphSpace ends)) _⦋0⦌ =>
    (show SimplexCategory.toTop.obj ⦋0⦌ ⟶ graphSpace ends from s.down) (ULift.up (StdSimplex.single 0))) (interval_face ends e i)
  change ∀ i, emap ends e
    (ULift.up (StdSimplex.map i.succAbove (StdSimplex.single (0 : Fin 1)))) = vtx ends (ends e i) at h
  simp only [StdSimplex.map_single] at h
  constructor
  · change emap ends e (ULift.up (StdSimplex.homeomorphI.symm 0)) = _
    rw [StdSimplex.homeomorphI_symm_zero]; exact h 1
  · change emap ends e (ULift.up (StdSimplex.homeomorphI.symm 1)) = _
    rw [StdSimplex.homeomorphI_symm_one]; exact h 0

private theorem covered {J : Type} (D : J → TopCat.{0}) {A : TopCat.{0}}
    {l r : A ⟶ ∐ D} (x : (coequalizer l r : TopCat)) :
    ∃ j, ∃ y : D j, (Sigma.ι D j ≫ coequalizer.π l r) y = x := by
  obtain ⟨z,rfl⟩ := (TopCat.epi_iff_surjective (coequalizer.π l r)).mp inferInstance x
  obtain ⟨⟨i,y⟩,rfl⟩ := (TopCat.homeoOfIso (TopCat.sigmaIsoSigma D)).symm.surjective z
  exact ⟨i,y,congrArg (coequalizer.π l r) (TopCat.sigmaIsoSigma_inv_apply D i y).symm⟩

theorem graph_cases (x : graphSpace ends) :
    (∃ v, vtx ends v = x) ∨ ∃ e t, seg ends e t = x := by
  let D : V ⊕ E → TopCat := Sum.elim (fun _ => SimplexCategory.toTop.obj ⦋0⦌)
    (fun _ => SimplexCategory.toTop.obj ⦋1⦌)
  obtain ⟨v|e,y,rfl⟩ := covered D x
  · change ULift (StdSimplex ℝ (Fin 1)) at y
    have h : y = ULift.up (StdSimplex.single 0) := Subsingleton.elim _ _
    subst y
    exact .inl ⟨v,rfl⟩
  · change ULift (StdSimplex ℝ (Fin 2)) at y
    obtain ⟨z⟩ := y
    right
    refine ⟨e,StdSimplex.homeomorphI z,?_⟩
    change emap ends e (ULift.up (StdSimplex.homeomorphI.symm (StdSimplex.homeomorphI z))) = _
    rw [Homeomorph.symm_apply_apply]; rfl

open scoped Classical in
def code (e : E) (t : I) : V ⊕ E × I :=
  if t = 0 then .inl (ends e 1) else if t = 1 then .inl (ends e 0) else .inr (e,t)

theorem distinguish : ∃ f : graphSpace ends → V ⊕ E × I,
    (∀ v, f (vtx ends v) = .inl v) ∧ ∀ e t, f (seg ends e t) = code ends e t := by
  letI : TopologicalSpace (V ⊕ E × I) := ⊤
  let Y := TopCat.of (V ⊕ E × I)
  let v (a : V) : SimplexCategory.toTop.obj ⦋0⦌ ⟶ Y :=
    TopCat.ofHom (ContinuousMap.const _ (Sum.inl a))
  let p (e : E) : SimplexCategory.toTop.obj ⦋1⦌ ⟶ Y := TopCat.ofHom
    (⟨fun z : ULift (StdSimplex ℝ (Fin 2)) => code ends e (StdSimplex.homeomorphI z.down),
      continuous_top⟩ : C(_,V ⊕ E × I))
  have h (e : E) (i : Fin 2) :
      SimplexCategory.toTop.map (SimplexCategory.δ i) ≫ p e = v (ends e i) := by
    apply TopCat.ext
    intro z
    change ULift (StdSimplex ℝ (Fin 1)) at z
    have eq : z = ULift.up (StdSimplex.single 0) := Subsingleton.elim _ _
    subst z
    change code ends e (StdSimplex.homeomorphI (StdSimplex.map i.succAbove
      (StdSimplex.single (0 : Fin 1)))) = .inl (ends e i)
    rw [StdSimplex.map_single]
    fin_cases i <;> simp [code,Fin.succAbove]
  let f := graphDesc ends v p h
  refine ⟨f,fun a => ?_,fun e t => ?_⟩
  · have eq : (point ends a).down ≫ f = v a := by
      unfold f graphDesc point
      dsimp
      erw [Category.assoc,coequalizer.π_desc,Sigma.ι_comp_desc]
    exact ConcreteCategory.congr_hom eq (ULift.up (StdSimplex.single 0))
  · have eq := ConcreteCategory.congr_hom (interval_graphDesc ends v p h e)
      (ULift.up (StdSimplex.homeomorphI.symm t))
    change f (seg ends e t) = code ends e (StdSimplex.homeomorphI (StdSimplex.homeomorphI.symm t)) at eq
    rw [Homeomorph.apply_symm_apply] at eq
    exact eq

variable {X : TopCat.{0}}

/-- No regularity of a drawing or a surface chart is needed to extract
the arcs. The two endpoint indices are reversed by the simplicial faces. -/
def embeddedCells (g : graphSpace ends ⟶ X) (inj : Function.Injective g)
    (loopless : ∀ e, ends e 0 ≠ ends e 1) : EmbeddedArcs X V E where
  vertex v := g (vtx ends v)
  vertex_inj := by
    obtain ⟨f,v,_⟩ := distinguish ends
    intro a b eq
    have h := congrArg f (inj eq)
    rw [v,v] at h
    exact Sum.inl.inj h
  edge e := g.hom.comp (seg ends e)
  edge_inj := by
    obtain ⟨f,_,p⟩ := distinguish ends
    intro e s t eq
    have h := congrArg f (inj eq)
    change f (seg ends e s) = f (seg ends e t) at h
    rw [p,p] at h
    unfold code at h
    split_ifs at h <;> simp_all only [Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq,
      true_and,loopless,Ne.symm (loopless e)]
  endpoints := by
    obtain ⟨f,v,p⟩ := distinguish ends
    intro e
    ext x
    constructor
    · rintro ⟨⟨a,ha⟩,⟨t,rfl⟩⟩
      have h : f (vtx ends a) = f (seg ends e t) := congrArg f (inj ha)
      rw [v,p] at h
      by_cases h0 : t = 0
      · subst t; exact .inl rfl
      by_cases h1 : t = 1
      · subst t; exact .inr rfl
      simp [code,h0,h1] at h
    · rintro (rfl|h)
      · exact ⟨⟨ends e 1,congrArg g (seg_ends ends e).1.symm⟩,⟨0,rfl⟩⟩
      rw [mem_singleton_iff] at h
      subst x
      exact ⟨⟨ends e 0,congrArg g (seg_ends ends e).2.symm⟩,⟨1,rfl⟩⟩
  meet := by
    obtain ⟨f,_,p⟩ := distinguish ends
    rintro e b ne x ⟨⟨s,rfl⟩,⟨t,eq⟩⟩
    by_cases h0 : s = 0
    · subst s; exact ⟨ends e 1,congrArg g (seg_ends ends e).1.symm⟩
    by_cases h1 : s = 1
    · subst s; exact ⟨ends e 0,congrArg g (seg_ends ends e).2.symm⟩
    have h : f (seg ends b t) = f (seg ends e s) := congrArg f (inj eq)
    rw [p,p] at h
    simp only [code,ite_eq_right h0,ite_eq_right h1] at h
    split_ifs at h; simp [ne.symm] at h

theorem embeddedCells_range [Fintype E] (g : graphSpace ends ⟶ X)
    (inj : Function.Injective g) (loopless : ∀ e, ends e 0 ≠ ends e 1) :
    (embeddedCells ends g inj loopless).drawing Finset.univ = range g := by
  ext x
  constructor
  · rintro (⟨v,rfl⟩|h)
    · exact ⟨vtx ends v,rfl⟩
    obtain ⟨e,h⟩ := mem_iUnion.mp h
    obtain ⟨_,t,rfl⟩ := mem_iUnion.mp h
    exact ⟨seg ends e t,rfl⟩
  · rintro ⟨y,rfl⟩
    rcases graph_cases ends y with ⟨v,rfl⟩|⟨e,t,rfl⟩
    · exact .inl ⟨v,rfl⟩
    exact .inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨Finset.mem_univ _,t,rfl⟩⟩)

end HomologicalSnark.Singular
end
