import HomologicalSnark.GraphCrossing

/-! Topological orientability in the two-sided-curve formulation. The
parameter of the band is real. No polygonal presentation of the surface,
orientation of a face walk, or pairing on homology is input.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open CategoryTheory CategoryTheory.Limits TauCeti Set Topology
open scoped Classical unitInterval
noncomputable section
namespace HomologicalSnark.SurfaceTopology.Crossing
open Singular (H₁ Hmap inclusion)
open Singular.EmbeddingFaces (Face region)
variable {X : TopCat.{0}} {U V U' V' : Set X}

open Singular (factorClass realization graphDrawing cycleSupport Incidence)
open Presentation

/-- A finite disjoint union of simple closed curves, subdivided into
embedded arcs. The endpoints have degree two. Interior points belong to
a unique arc. The arcs need not be smooth or piecewise linear. -/
def Multicurve (A : Set X) : Prop :=
  ∃ (E : Type) (_ : Finite E) (p : E → C(I,X)),
    A = ⋃ e, range (p e) ∧
    (∀ e, Function.Injective (p e)) ∧
    (∀ e f, e ≠ f → range (p e) ∩ range (p f) ⊆ {p e 0,p e 1}) ∧
    ∀ e, ∀ z ∈ ({p e 0,p e 1} : Set X), ∃ a b : E, a ≠ b ∧
      ∀ i, z ∈ range (p i) ↔ i = a ∨ i = b

/-- Every embedded multicurve is two-sided, with a product band centred
on the curve. This definition concerns the surface alone. -/
def TwoSided (X : TopCat.{0}) : Prop :=
  ∀ A : Set X, Multicurve A →
    ∃ b : C(ℝ × ↥A,X), Function.Injective b ∧ ∀ a, b (0,a) = a.val

theorem displace (ori : TwoSided X) {A : Set X} (curve : Multicurve A)
    (x : H₁ (TopCat.of A)) :
    ∃ y : H₁ (TopCat.of (Aᶜ : Set X)), Hmap (inclusion Aᶜ) y = Hmap (inclusion A) x := by
  obtain ⟨b,inj,zero⟩ := ori A curve
  have away (p : A) : b (1,p) ∈ Aᶜ := by
    intro h
    have eq := inj (zero ⟨_,h⟩)
    exact zero_ne_one (congrArg Prod.fst eq)
  let f : TopCat.of A ⟶ TopCat.of (Aᶜ : Set X) :=
    TopCat.ofHom ⟨fun a => ⟨_,away a⟩,
      (b.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk away⟩
  let H : TopCat.Homotopy (inclusion A) (f ≫ inclusion Aᶜ) :=
    ⟨⟨fun p => b (p.1.val,p.2),by fun_prop⟩,zero,fun _ => rfl⟩
  have e : Hmap (inclusion A) = Hmap (f ≫ inclusion Aᶜ) :=
    H.congr_homologyMap_singularChainComplexFunctor coeff 1
  refine ⟨Hmap f x,?_⟩
  rw [e]
  unfold Hmap
  rw [CategoryTheory.Functor.map_comp]
  rfl

variable {G : Presentation m} (J : Incidence G) (g : realization J ⟶ X)

include J in
private theorem degree_two (x : G.Cycle) (v : Vertices G)
    (hit : ∃ i ∈ starList G.stars[v.val], x.val.getLsbD i.val = true) :
    ∃ a b : Fin m, a ≠ b ∧ ∀ e, (e ∈ starList G.stars[v.val] ∧ x.val.getLsbD e.val = true) ↔
      e = a ∨ e = b := by
  have step : ∀ s ∈ G.stars, (∃ i ∈ starList s, x.val.getLsbD i.val = true) →
      ∃ a b : Fin m, a ≠ b ∧ ∀ e, (e ∈ starList s ∧ x.val.getLsbD e.val = true) ↔
        e = a ∨ e = b := by
    rintro ⟨i,j,k⟩ mem hm
    have nd := J.distinct _ mem
    have ev := Singular.cycle_at_vertex x.val nd (x.property _ mem)
    simp only [starList,List.mem_cons,List.not_mem_nil,or_false] at hm ⊢
    simp only at nd ev
    obtain ⟨ij,ik,jk⟩ := nd
    cases p : x.val.getLsbD i.val <;> cases q : x.val.getLsbD j.val <;>
      cases r : x.val.getLsbD k.val <;> simp only [p,q,r] at ev <;> try contradiction
    · grind
    · exact ⟨j,k,jk,fun e => by grind⟩
    · exact ⟨i,k,ik,fun e => by grind⟩
    · exact ⟨i,j,ij,fun e => by grind⟩
  exact step _ (List.getElem_mem ..) hit

variable [T2Space X] [CompactSpace X] [ConnectedSpace X] [ChartedSpace Plane X]

theorem multicurve_cycle (inj : Function.Injective g) (x : G.Cycle) :
    Multicurve (cycleSupport J g x) := by
  let D := Singular.embeddedCells J.ends g inj (Edmonds.loopless J)
  let E := {e : Fin m // x.val.getLsbD e.val = true}
  refine ⟨E,inferInstance,fun e => D.edge e.val,?_,fun e => D.edge_inj _,?_,?_⟩
  · ext z
    constructor
    · rintro ⟨e,h,t,rfl⟩
      exact mem_iUnion.mpr ⟨⟨e,h⟩,t,rfl⟩
    · intro h
      obtain ⟨e,t,ht⟩ := mem_iUnion.mp h
      exact ⟨e.val,e.property,t,ht⟩
  · intro e f h
    rw [← D.endpoints]
    exact fun _ m => ⟨D.meet _ _ (fun eq => h (Subtype.ext eq)) m,m.1⟩
  intro e z hz
  rw [← D.endpoints] at hz
  obtain ⟨⟨v,rfl⟩,inE⟩ := hz
  have through (i : Fin m) : D.vertex v ∈ range (D.edge i) ↔ i ∈ starList G.stars[v.val] := by
    have eq : D.vertex v ∈ range D.vertex := mem_range_self _
    refine (show D.vertex v ∈ range (D.edge i) ↔ D.vertex v ∈ range D.vertex ∩ range (D.edge i)
      from ⟨fun m => ⟨eq,m⟩,fun m => m.2⟩).trans ?_
    rw [D.endpoints,BridgelessMatching.incident_ends,mem_insert_iff,mem_singleton_iff]
    change node J g v = path J g i 0 ∨ node J g v = path J g i 1 ↔ _
    rw [path_left,path_right]
    have f : Function.Injective (node J g) := D.vertex_inj
    rw [f.eq_iff,f.eq_iff,or_comm]
  obtain ⟨a,b,ne,pair⟩ := degree_two (J := J) x v
    ⟨e.val,(through _).mp inE,e.property⟩
  refine ⟨⟨a,((pair a).mpr (.inl rfl)).2⟩,⟨b,((pair b).mpr (.inr rfl)).2⟩,
    fun eq => ne (congrArg Subtype.val eq),?_⟩
  intro i
  rw [through]
  have eq := pair i.val
  simp only [i.property,and_true] at eq
  rw [eq]
  apply or_congr <;> exact ⟨fun h => Subtype.ext h, fun h => congrArg (fun y : E => y.val) h⟩

theorem self_off (ori : TwoSided X) (inj : Function.Injective g) (x : G.Cycle) :
    ∃ w : H₁ (TopCat.of ((cycleSupport J g x)ᶜ : Set X)),
      Hmap (inclusion (cycleSupport J g x)ᶜ) w = factorClass ((graphDrawing J).map g) x := by
  obtain ⟨u,hu⟩ := Singular.cycle_support_class J g x
  rw [← hu]
  exact displace ori (multicurve_cycle J g inj x) u

end HomologicalSnark.SurfaceTopology.Crossing
end
