import HomologicalSnark.PairingObstruction
import HomologicalSnark.FacialOrbits
import HomologicalSnark.ManuscriptMaps

/-! The obstruction for the second Blanusa graph in terms of an ambient
intersection form. The property of the surface is independent of any graph
or embedding. Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open CategoryTheory Set Convexity
open scoped Classical unitInterval Simplicial
noncomputable section
namespace HomologicalSnark.Singular
open Presentation AlternatingPairs
open EmbeddingFaces (Face region Plane)

variable {X : TopCat.{0}} {G : Presentation m}

abbrev inclusion (A : Set X) : TopCat.of A ⟶ X :=
  TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩

/-- Alternating, nonsingular mod-two intersection form, zero on the
images of disjoint subspaces. Both arguments are actual singular classes. -/
structure SurfaceForm (X : TopCat.{0}) extends Intersection (H₁ X) where
  separated : ∀ A B : Set X, Disjoint A B →
    ∀ x : H₁ (TopCat.of A), ∀ y : H₁ (TopCat.of B),
      eval (Hmap (inclusion A) x) (Hmap (inclusion B) y) = false

variable (J : Incidence G) (g : realization J ⟶ X)

/-- The union of the closed arcs selected by a graph cycle. -/
def cycleSupport (x : G.Cycle) : Set X :=
  {p | ∃ e : Fin m, x.val.getLsbD e.val = true ∧ ∃ t : I, g (seg J.ends e t) = p}

theorem cycle_support_class (x : G.Cycle) :
    ∃ u : H₁ (TopCat.of (cycleSupport J g x)), Hmap (inclusion (cycleSupport J g x)) u =
      factorClass ((graphDrawing J).map g) x := by
  apply cycle_through_subset _ _ (fun _ _ h => Subtype.ext h) x
  intro b bit
  have mem (s : SimplexCategory.toTop.obj ⦋1⦌) : g (emap J.ends b s) ∈ cycleSupport J g x := by
    change ULift (StdSimplex ℝ (Fin 2)) at s
    refine ⟨b,bit,StdSimplex.homeomorphI s.down,?_⟩
    change g (emap J.ends b (ULift.up (StdSimplex.homeomorphI.symm
      (StdSimplex.homeomorphI s.down)))) = _
    rw [Homeomorph.symm_apply_apply]
    rfl
  let p : SimplexCategory.toTop.obj ⦋1⦌ ⟶ TopCat.of (cycleSupport J g x) :=
    TopCat.ofHom ⟨fun s => ⟨_,mem s⟩,(g.hom.continuous.comp (emap J.ends b).hom.continuous).subtype_mk _⟩
  exact ⟨⟨p⟩,rfl⟩

private theorem boolean_rows : ∀ a b c d e f : Bool,
    (a ^^ b ^^ c) = false → (d ^^ e ^^ f) = false →
    (a && d) = false → (b && e) = false → (c && f) = false →
    (a = true ∨ b = true ∨ c = true) → (d = true ∨ e = true ∨ f = true) → False := by decide

theorem independent_ends (x y : G.Cycle) (off : x.val &&& y.val = 0)
    {a b : Fin m} (ha : x.val.getLsbD a.val = true) (hb : y.val.getLsbD b.val = true)
    (i j : Fin 2) : J.ends a i ≠ J.ends b j := by
  intro eq
  let v := J.ends a i
  let s := G.stars[v.val]
  have mem : s ∈ G.stars := List.getElem_mem ..
  have mx : a ∈ starList s := (BridgelessMatching.incident_ends J v a).mpr (by
    unfold v
    fin_cases i <;> simp)
  have my : b ∈ starList s := (BridgelessMatching.incident_ends J v b).mpr (by
    unfold v
    rw [eq]
    fin_cases j <;> simp)
  have hit (z : G.Cycle) (u : Fin m) (m : u ∈ starList s) (h : z.val.getLsbD u.val = true) :
      z.val.getLsbD s.1.val = true ∨ z.val.getLsbD s.2.1.val = true ∨
        z.val.getLsbD s.2.2.val = true := by
    simp only [starList,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl | rfl <;> simp [h]
  have split_bits (u : Fin m) : (x.val.getLsbD u.val && y.val.getLsbD u.val) = false := by
    rw [← BitVec.getLsbD_and,off]
    simp
  exact boolean_rows _ _ _ _ _ _
    (cycle_at_vertex x.val (J.distinct s mem) (x.property s mem))
    (cycle_at_vertex y.val (J.distinct s mem) (y.property s mem))
    (split_bits _) (split_bits _) (split_bits _) (hit x a mx ha) (hit y b my hb)

theorem disjoint_cycles (inj : Function.Injective g) (x y : G.Cycle)
    (off : x.val &&& y.val = 0) : Disjoint (cycleSupport J g x) (cycleSupport J g y) := by
  apply Set.disjoint_left.mpr
  rintro p ⟨a,ha,t,rfl⟩ ⟨b,hb,u,h⟩
  have ends := independent_ends J x y off ha hb
  have diff : b ≠ a := by intro e; subst b; exact ends 0 0 rfl
  obtain ⟨f,_,hf⟩ := distinguish J.ends
  have q := congrArg f (inj h)
  rw [hf,hf] at q
  unfold code at q
  split_ifs at q <;> simp only [Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq,
    reduceCtorEq,diff,false_and] at q
  all_goals first | contradiction | exact (ends _ _) q.symm

theorem SurfaceForm.graph (B : SurfaceForm X) (inj : Function.Injective g) (x y : G.Cycle)
    (off : x.val &&& y.val = 0) :
    B.eval (factorClass ((graphDrawing J).map g) x) (factorClass ((graphDrawing J).map g) y) =
      false := by
  obtain ⟨u,hu⟩ := cycle_support_class J g x
  obtain ⟨v,hv⟩ := cycle_support_class J g y
  rw [← hu,← hv]
  exact B.separated _ _ (disjoint_cycles J g inj x y off) u v

section Closed
variable [T2Space X] [CompactSpace X] [ConnectedSpace X] [ChartedSpace Plane X]

theorem second_paired_embedding (B : SurfaceForm X) (J : Incidence blanusaTwo)
    (g : realization J ⟶ X) (inj : Function.Injective g)
    (disk : ∀ t : Face (range g), region (range g) t ≃ₜ Plane)
    (small : Module.finrank F₂ (H₁ X) ≤ 6) :
    ∃ a b c : blanusaTwo.Cycle, blanusaTwo.Factor a.val ∧ blanusaTwo.Factor b.val ∧
      blanusaTwo.Factor c.val ∧
      factorClass ((graphDrawing J).map g) a + factorClass ((graphDrawing J).map g) b =
        factorClass ((graphDrawing J).map g) c := by
  obtain ⟨_,fin,_⟩ := blanusa_embedding_betti (.inr rfl) J g inj disk
  let e := (Module.finBasis F₂ (H₁ X)).equivFun.toEquiv
  have card := Nat.card_congr e
  haveI : Finite (H₁ X) := Finite.of_injective _ e.injective
  rw [Nat.card_fun,Nat.card_fin,Nat.card_zmod] at card
  have le : Nat.card (H₁ X) ≤ 64 := by
    rw [card]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) small
  let P := (graphDrawing J).map g
  obtain ⟨z,⟨a,b,c,ha,hb,hc,eq⟩,zero⟩ := paired_obstruction le add_self_mod_two B.toIntersection
    (factorClass P) (factorClass_add P) (blanusa_generates (.inr rfl) J g inj disk) (B.graph J g inj)
  let u : blanusaTwo.Cycle := ⟨a,ha.isCycle⟩
  let v : blanusaTwo.Cycle := ⟨b,hb.isCycle⟩
  let w : blanusaTwo.Cycle := ⟨c,hc.isCycle⟩
  have same : cycleSum (cycleSum u v) w = z := Subtype.ext eq
  rw [← same,factorClass_add,factorClass_add] at zero
  exact ⟨u,v,w,ha,hb,hc,add_right_cancel (zero.trans (add_self_mod_two _).symm)⟩

end Closed
end HomologicalSnark.Singular
end
