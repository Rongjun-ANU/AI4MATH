import HomologicalSnark.EmbeddingBetti
import HomologicalSnark.CellularBetti
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.GroupTheory.Perm.Cycle.Basic
import HomologicalSnark.FaceFrontiers
import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-! The singular kernel and cyclic walks on the complementary disk faces.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

section RestrictCycle

/-! A graph cycle missing an edge comes from the complement of that
open edge. -/

open CategoryTheory CategoryTheory.Limits Set AlgebraicTopology
open scoped Simplicial Classical
noncomputable section
namespace HomologicalSnark.Singular
open Presentation

abbrev Hmap {X Y : TopCat.{0}} (f : X ⟶ Y) :=
  ((singularHomologyFunctor (ModuleCat.{0} F₂) 1).obj coeff).map f

theorem cycle_through_subset {G : Presentation m} {J : Incidence G} {X Y : TopCat.{0}}
    (P : Drawing J X) (j : Y ⟶ X) (mono : Function.Injective j)
    (x : G.Cycle)
    (through : ∀ b : Fin m, x.val.getLsbD b.val = true →
      ∃ s : (Sing Y) _⦋1⦌, (TopCat.toSSet.map j).app _ s = P.edge b) :
    ∃ y : H₁ Y, Hmap j y = factorClass P x := by
  let f := SSet.chainComplexMap (TopCat.toSSet.map j) coeff
  haveI : Mono j := (TopCat.mono_iff_injective _).mpr mono
  haveI : Mono (f.f 0) := by unfold f; infer_instance
  have step (b : Fin m) : ∃ c : coeff ⟶ (chains Y).X 1, c ≫ f.f 1 =
      if x.val.getLsbD b.val then (Sing X).ιChainComplex (P.edge b) else 0 := by
    split
    · next h =>
        obtain ⟨s,hs⟩ := through b h
        exact ⟨(Sing Y).ιChainComplex s,by rw [← hs]; exact SSet.ι_chainComplexMap_f ..⟩
    · exact ⟨0,zero_comp⟩
  choose c hc using step
  let z := ∑ b, c b
  have eq : z ≫ f.f 1 = edgeChain P x.val := by
    rw [edgeChain_eq_sum,show z = _ from rfl,Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun b _ => hc b
  have closed : z ≫ (chains Y).d 1 0 = 0 := by
    apply (cancel_mono (f.f 0)).mp
    rw [Category.assoc,← f.comm,← Category.assoc,eq,edgeChain_cycle,zero_comp]
  exact ⟨singularClass Y z closed,singularClass_natural j closed (edgeChain_cycle P x) eq⟩

variable {X : TopCat.{0}} {G : Presentation m} (J : Incidence G)
    (g : realization J ⟶ X)

abbrev along {A B : Set X} (sub : B ⊆ A) :
    TopPair.ofSubset (Bᶜᶜ : Set X) ⟶ TopPair.ofSubset (Aᶜᶜ : Set X) :=
  TopPair.ofSubsetMap (𝟙 X) (compl_subset_compl.mpr (compl_subset_compl.mpr sub))

theorem avoiding_cycle (inj : Function.Injective g) (e : Fin m) (x : G.Cycle)
    (off : x.val.getLsbD e.val = false)
    (sub : (embeddedCells J.ends g inj (Edmonds.loopless J)).without e ⊆ range g) :
    ∃ y, Hmap (TopPair.Hom.snd (along (X := X) sub)) y =
      factorClass ((graphDrawing J).map (placed J g (Subset.refl _))) x := by
  let D := embeddedCells J.ends g inj (Edmonds.loopless J)
  apply cycle_through_subset _ _ (by
    intro a b h
    apply Subtype.ext
    exact congrArg (fun u : ((range g)ᶜᶜ : Set X) => u.val) h) x
  intro b bit
  have ne : b ≠ e := fun eq => by subst b; rw [off] at bit; contradiction
  have mem (s : SimplexCategory.toTop.obj ⦋1⦌) : g (emap J.ends b s) ∈ (D.without e)ᶜᶜ := by
    change ULift (Convexity.StdSimplex ℝ (Fin 2)) at s
    letI : DecidableEq (Fin m) := fun _ _ => Classical.propDecidable _
    refine fun h => h (.inr (mem_iUnion.mpr ⟨b,mem_iUnion.mpr ⟨Finset.mem_erase.mpr
      ⟨ne,Finset.mem_univ _⟩,Convexity.StdSimplex.homeomorphI s.down,?_⟩⟩))
    change g (emap J.ends b (ULift.up (Convexity.StdSimplex.homeomorphI.symm
      (Convexity.StdSimplex.homeomorphI s.down)))) = _
    rw [Homeomorph.symm_apply_apply]
    rfl
  let p : SimplexCategory.toTop.obj ⦋1⦌ ⟶ TopCat.of ((D.without e)ᶜᶜ : Set X) :=
    TopCat.ofHom ⟨fun s => ⟨_,mem s⟩,(g.hom.continuous.comp (emap J.ends b).hom.continuous).subtype_mk _⟩
  exact ⟨⟨p⟩,rfl⟩

open SurfaceTopology (res supportH)

/-- A relative class whose boundary comes from the smaller subspace
extends over its larger complement. The difference between two lifts
with the same boundary comes from absolute second homology. -/
theorem extend_filling {A B : Set X} (sub : B ⊆ A) (z : supportH Aᶜ 2)
    (y : H₁ (TopCat.of (Bᶜᶜ : Set X)))
    (eq : Hmap (TopPair.Hom.snd (along (X := X) sub)) y = boundaryAt (Y := X) Aᶜ z) :
    ∃ w : supportH Bᶜ 2, res (compl_subset_compl.mpr sub) 2 w = z := by
  let P := TopPair.ofSubset (Bᶜᶜ : Set X)
  let Q := TopPair.ofSubset (Aᶜᶜ : Set X)
  let i : P ⟶ Q := along (X := X) sub
  have h : Hmap P.map y = 0 := by
    have h' := ConcreteCategory.congr_hom (Q.singularHomologyδ_comp coeff 2 1) z
    have k : Hmap Q.map (Hmap (TopPair.Hom.snd i) y) = 0 := by
      change Hmap Q.map (Hmap (TopPair.Hom.snd (along (X := X) sub)) y) = _
      rw [eq]
      exact h'
    let F := (singularHomologyFunctor (ModuleCat.{0} F₂) 1).obj coeff
    have comp := ConcreteCategory.congr_hom (F.map_comp (TopPair.Hom.snd i) Q.map) y
    exact comp.trans k
  have mem : y ∈ LinearMap.range (P.singularHomologyδ coeff 2 1).hom := by
    have ker := (P.singularHomology_exact_subspace coeff 2 1).moduleCat_range_eq_ker
    exact (congrArg (fun q => y ∈ q) ker).mpr h
  obtain ⟨v,hv⟩ := mem
  have same : boundaryAt (Y := X) Aᶜ (res (compl_subset_compl.mpr sub) 2 v) =
      boundaryAt (Y := X) Aᶜ z := by
    have nat := ConcreteCategory.congr_hom (TopPair.singularHomologyδ_naturality coeff i 2 1) v
    exact nat.symm.trans ((congrArg (Hmap (TopPair.Hom.snd i)) hv).trans eq)
  have diff : z - res (compl_subset_compl.mpr sub) 2 v ∈ LinearMap.range
      (Q.singularHomologyπ coeff 2).hom := by
    have ker := (Q.singularHomology_exact_relative coeff 2 1).moduleCat_range_eq_ker
    apply (congrArg (fun q => z - res (compl_subset_compl.mpr sub) 2 v ∈ q) ker).mpr
    change boundaryAt (Y := X) Aᶜ (z - res (compl_subset_compl.mpr sub) 2 v) = 0
    rw [map_sub,same,sub_self]
  obtain ⟨a,ha⟩ := diff
  have nat := ConcreteCategory.congr_hom (TopPair.singularHomologyπ_naturality i coeff 2) a
  have id : SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.fst i)) coeff 2 =
      𝟙 ((TopCat.toSSet.obj X).homology coeff 2) := by
    change ((singularHomologyFunctor (ModuleCat.{0} F₂) 2).obj coeff).map (𝟙 X) = _
    exact CategoryTheory.Functor.map_id _ _
  rw [id] at nat
  erw [Category.id_comp] at nat
  refine ⟨P.singularHomologyπ coeff 2 a + v,?_⟩
  rw [map_add]
  exact (congrArg (· + res (compl_subset_compl.mpr sub) 2 v) (nat.symm.trans ha)).trans
    (sub_add_cancel _ _)

end HomologicalSnark.Singular
end

end RestrictCycle

section DualBoundary

/-! The precise coefficient of a bounding graph cycle at every edge. -/

open CategoryTheory Set Topology
open scoped Classical unitInterval
noncomputable section
namespace HomologicalSnark.SurfaceTopology
open HomologicalSnark.Singular.EmbeddingFaces

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace Plane M]

theorem tag_restrict {A B : Set M} (sub : B ⊆ A) (w : supportH Bᶜ 2)
    (x : (Aᶜ : Set M)) :
    tag x (res (compl_subset_compl.mpr sub) 2 w) =
      tag (A := B) ⟨x.val,compl_subset_compl.mpr sub x.property⟩ w := by
  let y : (Bᶜ : Set M) := ⟨x.val,compl_subset_compl.mpr sub x.property⟩
  obtain ⟨a,ha⟩ := (ConcreteCategory.bijective_of_isIso (topLine M).hom).2 (tag y w)
  exact ((tag_eq x _ a).mpr ((res_trans _ _ _ _).trans ((tag_eq y w a).mp ha.symm))).trans ha

theorem merged_degree {A B : Set M} (closed : IsClosed B) (sub : B ⊆ A)
    (conn : IsConnected (A \ B)) (w : supportH Bᶜ 2) :
    ∃ c : F₂, ∀ t, Touches A B t → faceDegree t (res (compl_subset_compl.mpr sub) 2 w) = c := by
  let _ := ChartedSpace.locallyPathConnectedSpace Plane M
  obtain ⟨x,hx⟩ := conn.nonempty
  let p : Face B := (⟨x,hx.2⟩ : (Bᶜ : Set M))
  have merged : A \ B ⊆ region B p :=
    region_join conn.isPreconnected x hx (fun _ h => h.2)
  refine ⟨faceDegree p w,?_⟩
  rintro t ⟨y,h,hy⟩
  obtain ⟨z,hz,hz'⟩ := mem_closure_iff.mp hy (region B p) (region_open closed p) (merged h)
  exact (degree_at t _ ⟨z,region_subset t hz'⟩ hz').trans
    ((tag_restrict sub w _).trans (degree_at p w _ hz).symm)

end HomologicalSnark.SurfaceTopology

namespace HomologicalSnark.Singular
open Presentation
open EmbeddingFaces (Face region Plane)
open SurfaceTopology (supportH faceDegree)

variable {X : TopCat.{0}} [T2Space X] [ChartedSpace Plane X] [CompactSpace X] [ConnectedSpace X]
  {G : Presentation m} (J : Incidence G) (g : realization J ⟶ X) (inj : Function.Injective g)

/-- A cycle that bounds in the surface uses an edge exactly when the
two incident faces have different local degrees in its relative filling. -/
theorem boundary_bit_iff {x : G.Cycle} {z : supportH (range g)ᶜ 2}
    (lift : Lifts J g x z) (e : Fin m) (disk : ∀ t : Face (range g), region (range g) t ≃ₜ Plane) :
    x.val.getLsbD e.val = false ↔
      ∃ c : F₂, ∀ t, touchesEdge J g inj e t → faceDegree t z = c := by
  refine ⟨fun off => ?_,fun ⟨c,h⟩ => boundary_support J g inj disk lift e c h⟩
  let D := embeddedCells J.ends g inj (Edmonds.loopless J)
  have eq : D.allEdges = range g := embeddedCells_range ..
  have sub : D.without e ⊆ range g := (D.without_sub e).trans eq.subset
  obtain ⟨y,hy⟩ := avoiding_cycle J g inj e x off sub
  obtain ⟨w,hw⟩ := extend_filling (X := X) sub z y (hy.trans (Eq.symm lift))
  have conn : IsConnected (range g \ D.without e) := by
    rw [← eq,D.deleted]
    exact (isConnected_Ioo (show (0 : I) < 1 by exact zero_lt_one)).image _
      (D.edge e).continuous.continuousOn
  rw [← hw]
  exact SurfaceTopology.merged_degree (D.closed_drawing _) sub conn w

theorem dual_of_embedding (disk : ∀ t : Face (range g), region (range g) t ≃ₜ Plane) :
    ∃ side : Fin m → Face (range g) × Face (range g),
      (∀ e t, touchesEdge J g inj e t ↔ t = (side e).1 ∨ t = (side e).2) ∧
      ∀ a b, BlanusaFaces.DualPath side a b := by
  have h := (embeddedCells J.ends g inj (Edmonds.loopless J)).dual_sides
  unfold SurfaceTopology.EmbeddedArcs.IncidentFace SurfaceTopology.EmbeddedArcs.allEdges at h
  rw [embeddedCells_range] at h
  exact h disk

end HomologicalSnark.Singular
end

end DualBoundary

section EmbeddingKernel

/-! The exact kernel of the continuous map to ambient singular homology,
using the two labels on each embedded edge. -/

open CategoryTheory Set
open scoped Classical
noncomputable section
namespace HomologicalSnark.Singular
open Presentation
open EmbeddingFaces (Face region Plane)
open SurfaceTopology (faceDegree)

variable {X : TopCat.{0}} [T2Space X] [ChartedSpace Plane X] [CompactSpace X] [ConnectedSpace X]
  {G : Presentation m} (J : Incidence G) (g : realization J ⟶ X) (inj : Function.Injective g)
  (disk : ∀ t : Face (range g), region (range g) t ≃ₜ Plane)

def Represents {F : Type} (side : Fin m → F × F) (u : F → F₂) (x : G.Cycle) : Prop :=
  ∀ e : Fin m, x.val.getLsbD e.val = false ↔ u (side e).1 = u (side e).2

private theorem repr_unique {F : Type} {side : Fin m → F × F} {u : F → F₂} {x y : G.Cycle}
    (hx : Represents side u x) (hy : Represents side u y) : x = y := by
  apply Subtype.ext
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact (show ∀ a b : Bool, (a = false ↔ b = false) → a = b by decide) _ _
    ((hx ⟨j,hj⟩).trans (hy ⟨j,hj⟩).symm)

private def relativeCoord {F : Type} {n : ℕ} (f : Fin (n+1) ≃ F) (u : F → F₂) (i : Fin n) :=
  u (f i.succ) - u (f 0)

private theorem transfer_coord {F : Type} {n : ℕ} {f : Fin (n+1) ≃ F} {side : Fin m → F × F}
    {x : G.Cycle} {u v : F → F₂} (eq : relativeCoord f u = relativeCoord f v)
    (h : Represents side u x) : Represents side v x := by
  have same (t : F) : u t = v t + (u (f 0) - v (f 0)) := by
    obtain ⟨i,rfl⟩ := f.surjective t
    cases i using Fin.cases with
    | zero => abel
    | succ j =>
      have hj : u (f j.succ) - u (f 0) = v (f j.succ) - v (f 0) := congrFun eq j
      calc
        _ = u (f j.succ) - u (f 0) + u (f 0) := (sub_add_cancel ..).symm
        _ = _ := by rw [hj]; abel
  intro e
  exact (h e).trans (by rw [same (side e).1,same (side e).2,add_left_inj])

include disk in
/-- The possible mod-two walks, considered as edge vectors, are forced
by the complement. Every dual cut is a graph cycle and bounds. Conversely
every graph cycle bounding in the surface is one of those cuts. -/
theorem embedding_kernel [Nonempty (Fin m)]
    (side : Fin m → Face (range g) × Face (range g))
    (hit : ∀ e t, touchesEdge J g inj e t ↔ t = (side e).1 ∨ t = (side e).2) :
    (∀ x : G.Cycle, factorClass ((graphDrawing J).map g) x = 0 →
      ∃ u, Represents side u x) ∧
    ∀ u, ∃ x : G.Cycle, factorClass ((graphDrawing J).map g) x = 0 ∧ Represents side u x := by
  let P := (graphDrawing J).map g
  have forward (x : G.Cycle) (h : factorClass P x = 0) : ∃ u, Represents side u x := by
    obtain ⟨z,hz⟩ := (lifts_iff J g x).mpr h
    refine ⟨fun t => faceDegree t z,fun e => (boundary_bit_iff J g inj hz e disk).trans ?_⟩
    constructor
    · rintro ⟨c,hc⟩
      exact (hc _ ((hit e _).mpr (.inl rfl))).trans (hc _ ((hit e _).mpr (.inr rfl))).symm
    · intro he
      refine ⟨faceDegree (side e).2 z,fun t ht => ?_⟩
      rcases (hit e t).mp ht with rfl|rfl
      · exact he
      · rfl
  refine ⟨forward,?_⟩
  obtain ⟨fin,small,_⟩ := cellular_embedding (Edmonds.loopless J) g inj disk
  have pos := cellular_faces_pos (Edmonds.loopless J) g inj disk
  let n := Nat.card (Face (range g)) - 1
  have card : Nat.card (Face (range g)) = n+1 := by unfold n; omega
  let f := (Finite.equivFinOfCardEq card).symm
  obtain ⟨p,hp,_⟩ := cycle_bijection J g inj f disk (embedded_cycle_count J g inj disk f)
  let x (b : Fin n → F₂) := p.symm (0,b)
  have hx (b) : factorClass P (x b) = 0 := (hp _).symm.trans
    (congrArg Prod.fst (p.apply_symm_apply (0,b)))
  choose color repr using fun b => forward (x b) (hx b)
  let encode (b : Fin n → F₂) := relativeCoord f (color b)
  have injective : Function.Injective encode := by
    intro b c eq
    have h := repr_unique (transfer_coord (f := f) (u := color b) (v := color c) eq (repr b)) (repr c)
    exact congrArg Prod.snd (p.symm.injective h)
  intro u
  obtain ⟨b,hb⟩ := (Finite.surjective_of_injective injective) (relativeCoord f u)
  exact ⟨x b,hx b,transfer_coord (f := f) (u := color b) hb (repr b)⟩

end HomologicalSnark.Singular
end

end EmbeddingKernel

section EvenWalks

/-! Orienting finite sets of edges with even incidence and reading off
closed walks. -/

noncomputable section
namespace HomologicalSnark.CellularBetti
open scoped Classical

private theorem orient_pairs {S T : Type} [Fintype S] [Fintype T]
    (d : S × Fin 2 ≃ T × Fin 2) :
    ∃ (start : S → Fin 2) (next : Equiv.Perm S), ∀ s,
      (d (next s,start (next s))).1 = (d (s,1-start s)).1 := by
  let N (s : S) := Finset.univ.image fun i => (d (s,i)).1
  have card : Fintype.card S = Fintype.card T := by
    have h := Fintype.card_congr d
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin] at h
    omega
  have hall (u : Finset S) : u.card ≤ (u.biUnion N).card := by
    have h : (u ×ˢ (Finset.univ : Finset (Fin 2))).card ≤
        (u.biUnion N ×ˢ (Finset.univ : Finset (Fin 2))).card := by
      apply Finset.card_le_card_of_injOn d _ d.injective.injOn
      rintro ⟨s,i⟩ hi
      exact Finset.mem_product.mpr ⟨Finset.mem_biUnion.mpr
        ⟨s,(Finset.mem_product.mp hi).1,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩,Finset.mem_univ _⟩
    rw [Finset.card_product,Finset.card_product,Finset.card_univ,Fintype.card_fin] at h
    omega
  obtain ⟨a,inj,mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  let A := Equiv.ofBijective a ((Fintype.bijective_iff_injective_and_card a).mpr ⟨inj,card⟩)
  have pick (s) : ∃ i, (d (s,i)).1 = A s := by
    obtain ⟨i,_,eq⟩ := Finset.mem_image.mp (mem s)
    exact ⟨i,eq⟩
  choose start ha using pick
  let b (s : S) := (d (s,1-start s)).1
  have neq (s t : S) : d (s,1-start s) ≠ d (t,start t) := by
    intro h
    obtain ⟨rfl,eq⟩ := Prod.mk.inj (d.injective h)
    exact (show ∀ i : Fin 2, 1-i ≠ i by decide) _ eq
  have injB : Function.Injective b := by
    intro s r h
    obtain ⟨t,ht⟩ := A.surjective (b s)
    have hs : (d (s,1-start s)).1 = (d (t,start t)).1 := (ha t |>.trans ht).symm
    have hr : (d (r,1-start r)).1 = (d (t,start t)).1 := h.symm.trans hs
    have ne₁ : (d (s,1-start s)).2 ≠ (d (t,start t)).2 := fun e => neq s t (Prod.ext hs e)
    have ne₂ : (d (r,1-start r)).2 ≠ (d (t,start t)).2 := fun e => neq r t (Prod.ext hr e)
    have eq := (show ∀ a b c : Fin 2, a ≠ c → b ≠ c → a = b by decide) _ _ _ ne₁ ne₂
    exact congrArg Prod.fst (d.injective (Prod.ext h eq))
  let B := Equiv.ofBijective b ((Fintype.bijective_iff_injective_and_card b).mpr ⟨injB,card⟩)
  exact ⟨start,B.trans A.symm,fun s => (ha _).trans (A.apply_symm_apply (B s))⟩

/-- Split each even fiber into pairs. Hall's theorem orients one end
of each edge to start at each pair, leaving exactly one end to enter it.
The resulting successor permutation uses each edge exactly once. -/
theorem orient_even {S Q : Type} [Fintype S] [Fintype Q] [DecidableEq Q] (q : S × Fin 2 → Q)
    (even : ∀ a, Even (Fintype.card {x // q x = a})) :
    ∃ (start : S → Fin 2) (next : Equiv.Perm S), ∀ s,
      q (next s,start (next s)) = q (s,1-start s) := by
  choose n hn using even
  let p (a : Q) : {x // q x = a} ≃ Fin (n a) × Fin 2 := Fintype.equivOfCardEq (by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,hn a]; omega)
  let d := ((Equiv.sigmaFiberEquiv q).symm.trans (Equiv.sigmaCongrRight p)).trans
    (Equiv.sigmaProdDistrib (fun a => Fin (n a)) (Fin 2)).symm
  obtain ⟨start,next,h⟩ := orient_pairs d
  exact ⟨start,next,fun s => congrArg Sigma.fst (h s)⟩

end HomologicalSnark.CellularBetti
end

end EvenWalks

section FaceWalks

/-! Closed facial walks from an arbitrary topological embedding.
The traversal can be chosen independently in each even incidence system. -/

open CategoryTheory Set
open scoped Classical
noncomputable section
namespace HomologicalSnark.Singular
open Presentation
open EmbeddingFaces (Face region Plane)

theorem cycle_at_vertex {s : Star m} (x : BitVec m)
    (hd : s.1 ≠ s.2.1 ∧ s.1 ≠ s.2.2 ∧ s.2.1 ≠ s.2.2)
    (h : x &&& s.mask ∈ 0 :: s.pairs) :
    (x.getLsbD s.1.val ^^ x.getLsbD s.2.1.val ^^ x.getLsbD s.2.2.val) = false := by
  rcases List.mem_cons.mp h with h | h
  · obtain ⟨a,b,c⟩ := s
    have bit (i : Fin m) := congrArg (fun z : BitVec m => z.getLsbD i.val) h
    have A := bit a
    have B := bit b
    have C := bit c
    simp only [Star.mask,BitVec.getLsbD_and,BitVec.getLsbD_or,bitAt,
      decide_true,Bool.true_or,Bool.or_true,Bool.and_true] at A B C
    rw [show (0 : BitVec m) = 0#m from rfl,BitVec.getLsbD_zero] at A B C
    exact (show (x.getLsbD a.val ^^ x.getLsbD b.val ^^ x.getLsbD c.val) = false by rw [A,B,C]; rfl)
  · have hc : (~~~(~~~x)) &&& s.mask ∈ s.pairs := by simpa using h
    have deg := (matching_at_star_iff hd).mp hc
    simp only [degreeAt,BitVec.getLsbD_not,Fin.isLt,decide_true,Bool.true_and] at deg
    cases ha : x.getLsbD s.1.val <;> cases hb : x.getLsbD s.2.1.val <;>
      cases hc : x.getLsbD s.2.2.val <;> simp_all

private theorem flatten_flags (xs : List α) (p : α → List β) (f : β → F₂) :
    ((xs.flatMap p).map f).sum = (xs.map fun i => ((p i).map f).sum).sum := by
  induction xs <;> simp_all

variable {G : Presentation m} (J : Incidence G)

private theorem cycle_incidence (x : G.Cycle) (v : Fin G.stars.length) :
    (∑ e : Fin m, ∑ k : Fin 2, if J.ends e k = v then
      (if x.val.getLsbD e.val then (1:F₂) else 0) else 0) = 0 := by
  let w (a : Fin m × Fin G.stars.length) : F₂ :=
    if a.2 = v then (if x.val.getLsbD a.1.val then 1 else 0) else 0
  have row (u : Fin G.stars.length) :
      (((starList G.stars[u.val]).map fun e => (e,u)).map w).sum = 0 := by
    by_cases h : u = v
    · let s := G.stars[u.val]
      have ev := cycle_at_vertex x.val (J.distinct s (List.getElem_mem ..))
        (x.property s (List.getElem_mem ..))
      have rule : ∀ i j k : Bool, (i ^^ j ^^ k) = false →
          (if i then (1:F₂) else 0) + ((if j then 1 else 0) + ((if k then 1 else 0) + 0)) = 0 := by decide
      simp only [starList,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,w,h,ite_true]
      subst v
      exact rule _ _ _ ev
    · simp [starList,w,h]
  have h := (J.flags.map w).sum_eq
  simp only [flatten_flags,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,row] at h
  rw [Fin.sum_univ_def]
  simp only [Fin.sum_univ_two]
  exact h.trans (by simp)

def labelAt {F : Type} (side : Fin m → F × F) (s : Fin m × Fin 2) :=
  if s.2 = 0 then (side s.1).1 else (side s.1).2

def cornerAt {F : Type} (side : Fin m → F × F) (p : (Fin m × Fin 2) × Fin 2) :=
  (J.ends p.1.1 p.2,labelAt side p.1)

private theorem even_corners {F : Type} (side : Fin m → F × F) (t : F)
    (v : Fin G.stars.length) {x : G.Cycle}
    (repr : Represents side (fun a => if a = t then 1 else 0) x) :
    Even (Fintype.card {p // cornerAt J side p = (v,t)}) := by
  have bit (e : Fin m) : (∑ i : Fin 2, if labelAt side (e,i) = t then (1:F₂) else 0) =
      if x.val.getLsbD e.val then 1 else 0 := by
    have h := repr e
    rw [Fin.sum_univ_two]
    simp only [labelAt,one_ne_zero,ite_true,ite_false]
    by_cases a : (side e).1 = t <;> by_cases b : (side e).2 = t <;>
      cases c : x.val.getLsbD e.val <;> simp only [a,b,c,ite_true,ite_false] at h ⊢ <;>
      revert h <;> decide
  rw [even_iff_two_dvd,← ZMod.natCast_eq_zero_iff,Fintype.card_subtype,← Finset.sum_boole]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine Eq.trans ?_ (cycle_incidence J x v)
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : J.ends e k = v
  · simpa only [cornerAt,Prod.mk.injEq,h,true_and,ite_true] using bit e
  · simp only [cornerAt,Prod.mk.injEq,h,false_and,ite_false,Finset.sum_const_zero]

variable {X : TopCat.{0}} [T2Space X] [ChartedSpace Plane X] [CompactSpace X] [ConnectedSpace X]
  (g : realization J ⟶ X) (inj : Function.Injective g)

/-- Assign both occurrences of every edge to the faces computed from
the actual complement, choose a direction on each occurrence and give
a successor permutation with matching endpoints and face labels.
No assumption on orientation or simplicity of the facial boundaries. -/
theorem embedding_walks [Nonempty (Fin m)]
    (disk : ∀ t : Face (range g), region (range g) t ≃ₜ Plane) :
    ∃ W : CellularBetti.Walks (Fin G.stars.length) (Fin m) (Face (range g)),
      W.ends = J.ends ∧
      (∀ e t, touchesEdge J g inj e t ↔ t = W.face (e,0) ∨ t = W.face (e,1)) ∧
      (∀ a b, BlanusaFaces.DualPath (fun e => (W.face (e,0),W.face (e,1))) a b) ∧
      (∀ x : G.Cycle, factorClass ((graphDrawing J).map g) x = 0 ↔
        ∃ u, Represents (fun e => (W.face (e,0),W.face (e,1))) u x) := by
  obtain ⟨fin,_,_⟩ := cellular_embedding (Edmonds.loopless J) g inj disk
  let _ := Fintype.ofFinite (Face (range g))
  obtain ⟨side,hit,path⟩ := dual_of_embedding J g inj disk
  obtain ⟨forward,back⟩ := embedding_kernel J g inj disk side hit
  have ev (q) : Even (Fintype.card {p // cornerAt J side p = q}) := by
    obtain ⟨v,t⟩ := q
    obtain ⟨_,_,hr⟩ := back (fun a => if a = t then 1 else 0)
    exact even_corners J side t v hr
  obtain ⟨start,next,h⟩ := CellularBetti.orient_even (cornerAt J side) ev
  let W : CellularBetti.Walks (Fin G.stars.length) (Fin m) (Face (range g)) :=
    ⟨J.ends,labelAt side,start,next,fun s => congrArg Prod.snd (h s),fun s => congrArg Prod.fst (h s)⟩
  have sides : (fun e => (W.face (e,0),W.face (e,1))) = side := by
    funext e
    simp [W,labelAt]
  refine ⟨W,rfl,?_,?_,?_⟩
  · intro e t
    simpa [W,labelAt] using hit e t
  · rw [sides]; exact path
  · rw [sides]
    intro x
    refine ⟨forward x,?_⟩
    rintro ⟨u,hx⟩
    obtain ⟨y,hy,hry⟩ := back u
    have eq : x = y := by
      apply Subtype.ext
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      exact (show ∀ a b : Bool, (a = false ↔ b = false) → a = b by decide) _ _
        ((hx ⟨i,hi⟩).trans (hry ⟨i,hi⟩).symm)
    exact eq.symm ▸ hy

end HomologicalSnark.Singular
end

end FaceWalks

section JoinWalks

/-! Joining closed walks at common vertices while preserving all sides. -/

open Equiv
open scoped Classical
noncomputable section
namespace HomologicalSnark.CellularBetti

variable {S Q : Type} [Fintype S]

private def colors (p : Perm S) : Finset (S → Bool) :=
  Finset.univ.filter fun k => ∀ s, k (p s) = k s

/-- A swap at two differently colored points merges two orbits. We
measure the number of orbits through the set of invariant colorings. -/
private theorem join_decreases (p : Perm S) (a b : S) (h : S → Bool)
    (stable : ∀ s, h (p s) = h s) (diff : h a ≠ h b) :
    colors (p.trans (swap a b)) ⊂ colors p := by
  let r := p.trans (swap a b)
  have merged (k : S → Bool) (hk : ∀ s, k (r s) = k s) : k a = k b := by
    let score (k : S → Bool) (s : S) := if h s = h a then (k s).toNat else 0
    let l (s) := k (swap a b s)
    have eq : ∑ s, score l s = ∑ s, score k s := by
      rw [← Equiv.sum_comp p (score l)]
      apply Finset.sum_congr rfl
      intro s _
      have v : l (p s) = k s := hk s
      simp only [score,v,stable]
    have rest : ∑ s ∈ Finset.univ.erase a, score l s =
        ∑ s ∈ Finset.univ.erase a, score k s := by
      apply Finset.sum_congr rfl
      intro s hs
      obtain ⟨sa,_⟩ := Finset.mem_erase.mp hs
      by_cases sb : s = b
      · simp [score,sb,diff.symm]
      · simp [score,l,swap_apply_of_ne_of_ne sa sb]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
      ← Finset.add_sum_erase _ (score k) (Finset.mem_univ a),rest] at eq
    have ea : (k b).toNat = (k a).toNat := by simpa [score,l] using eq
    cases ha : k a <;> cases hb : k b <;> simp_all only [Bool.toNat_true,Bool.toNat_false,
      zero_ne_one,one_ne_zero]
  constructor
  · intro k mem
    have hk : ∀ s, k (r s) = k s := (Finset.mem_filter.mp mem).2
    have same := merged k hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun s => ?_⟩
    have e := hk s
    change k (swap a b (p s)) = k s at e
    by_cases ha : p s = a
    · simpa only [ha,swap_apply_left,← same] using e
    by_cases hb : p s = b
    · simpa only [hb,swap_apply_right,same] using e
    exact (congrArg k (swap_apply_of_ne_of_ne ha hb)).symm.trans e
  · intro sub
    have mem : h ∈ colors p := Finset.mem_filter.mpr ⟨Finset.mem_univ _,stable⟩
    exact diff (merged h (Finset.mem_filter.mp (sub mem)).2)

/-- Choose a compatible successor with no two distinct orbits sharing
an initial vertex and face. -/
theorem join_at_vertices (a b : S → Q) (p : Perm S) (compatible : ∀ s, a (p s) = b s) :
    ∃ r : Perm S, (∀ s, a (r s) = b s) ∧
    ∀ h : S → Bool, (∀ s, h (r s) = h s) → ∀ x y, a x = a y → h x = h y := by
  let pool := Finset.univ.filter fun r : Perm S => ∀ s, a (r s) = b s
  have mem : p ∈ pool := Finset.mem_filter.mpr ⟨Finset.mem_univ _,compatible⟩
  obtain ⟨r,hr,minimal⟩ := Finset.exists_min_image pool (fun r => (colors r).card) ⟨p,mem⟩
  have h := (Finset.mem_filter.mp hr).2
  refine ⟨r,h,?_⟩
  intro k stable x y same
  by_contra ne
  apply (Finset.card_lt_card (join_decreases r x y k stable ne)).not_ge
  apply minimal
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun s => ?_⟩
  change a (swap x y (r s)) = b s
  rw [← h s]
  by_cases hx : r s = x
  · rw [hx,swap_apply_left,same]
  by_cases hy : r s = y
  · rw [hy,swap_apply_right,same]
  rw [swap_apply_of_ne_of_ne hx hy]

end HomologicalSnark.CellularBetti
end

end JoinWalks

section FacialOrbits

/-! A single closed walk per complementary disk. The construction joins
circuits at common vertices without changing the incident face of a side. -/

open CategoryTheory Set Topology Equiv Equiv.Perm
open scoped Classical
noncomputable section
namespace HomologicalSnark.SurfaceTopology.EmbeddedArcs
open HomologicalSnark.Singular.EmbeddingFaces

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
  [CompactSpace M] [ConnectedSpace M] {V E F : Type} [Fintype V] [Fintype E]
  (D : EmbeddedArcs M V E)

/-- The support of each face is connected through the endpoints of its
incident edges. A vertex that is in neither family can be assigned to
either closed set because the vertices form a finite set. -/
theorem support_connected (label : E × Fin 2 → F) (t : F) (U : Set M)
    (connected : _root_.IsPreconnected U) (sub : U ⊆ D.allEdges)
    (hit : ∀ e, (∃ x ∈ D.allEdges \ D.without e, x ∈ U) ↔ ∃ i, label (e,i) = t)
    (k : E × Fin 2 → Bool) (common : ∀ s r, label s = label r →
      ∀ v, D.vertex v ∈ range (D.edge s.1) → D.vertex v ∈ range (D.edge r.1) → k s = k r)
    (s r : E × Fin 2) (hs : label s = t) (hr : label r = t) : k s = k r := by
  let C (b : Bool) := ⋃ i : {i // label i = t ∧ k i = b}, range (D.edge i.val.1)
  have closed (b) : IsClosed (C b) := isClosed_iUnion_of_finite fun i =>
    (isCompact_range (D.edge i.val.1).continuous).isClosed
  have on (a : E × Fin 2) (ha : label a = t) : (U ∩ C (k a)).Nonempty := by
    obtain ⟨x,h,hx⟩ := (hit a.1).mpr ⟨a.2,ha⟩
    rw [D.deleted] at h
    exact ⟨x,hx,mem_iUnion.mpr ⟨⟨a,ha,rfl⟩,image_subset_range _ _ h⟩⟩
  have separate (x) (h : x ∈ C (k s)) (h' : x ∈ C (k r)) : k s = k r := by
    obtain ⟨⟨a,ha,ka⟩,xa⟩ := mem_iUnion.mp h
    obtain ⟨⟨b,hb,kb⟩,xb⟩ := mem_iUnion.mp h'
    have shared : ∃ v, D.vertex v ∈ range (D.edge a.1) ∧ D.vertex v ∈ range (D.edge b.1) := by
      by_cases eq : a.1 = b.1
      · have z : D.edge a.1 0 ∈ range D.vertex ∩ range (D.edge a.1) := by rw [D.endpoints]; simp
        obtain ⟨v,hv⟩ := z.1
        exact ⟨v,by rw [hv]; exact z.2,by rw [← eq,hv]; exact z.2⟩
      obtain ⟨v,hv⟩ := D.meet _ _ eq ⟨xa,xb⟩
      exact ⟨v,hv.symm ▸ xa,hv.symm ▸ xb⟩
    obtain ⟨v,va,vb⟩ := shared
    exact ka.symm.trans ((common a b (ha.trans hb.symm) v va vb).trans kb)
  by_contra ne
  let extra := range D.vertex \ C (k r)
  have c : IsClosed extra := ((finite_range D.vertex).subset sdiff_subset).isClosed
  have cover : U ⊆ (C (k s) ∪ extra) ∪ C (k r) := by
    intro x hx
    by_cases h : x ∈ C (k r)
    · exact .inr h
    by_cases hv : x ∈ range D.vertex
    · exact .inl (.inr ⟨hv,h⟩)
    obtain ⟨e,he⟩ := D.on_deleted (sub hx) hv
    obtain ⟨i,hi⟩ := (hit e).mp ⟨x,he,hx⟩
    rw [D.deleted] at he
    have hm : x ∈ C (k (e,i)) := mem_iUnion.mpr ⟨⟨(e,i),hi,rfl⟩,image_subset_range _ _ he⟩
    have ks := (show ∀ a b c : Bool, a ≠ b → c ≠ b → c = a by decide)
      (k s) (k r) (k (e,i)) ne (fun eq => h (eq ▸ hm))
    exact .inl (.inl (ks ▸ hm))
  obtain ⟨x,hx,hc⟩ := on s hs
  obtain ⟨y,_,hy,hy'⟩ := isPreconnected_closed_iff.mp connected _ _
    ((closed _).union c) (closed _) cover ⟨x,hx,.inl hc⟩ (on r hr)
  exact ne (separate y (hy.resolve_right fun h => h.2 hy') hy')

end HomologicalSnark.SurfaceTopology.EmbeddedArcs

namespace HomologicalSnark.Singular
open EmbeddingFaces (Face region Plane)
open CellularBetti (Walks)

variable {X : TopCat.{0}} [T2Space X] [ChartedSpace Plane X] [CompactSpace X] [ConnectedSpace X]
  {G : Presentation m} (J : Incidence G) (g : realization J ⟶ X) (inj : Function.Injective g)

private theorem dual_onto {F : Type} [Nonempty (Fin m)] (side : Fin m × Fin 2 → F)
    (conn : ∀ a b, BlanusaFaces.DualPath (fun e => (side (e,0),side (e,1))) a b) :
    Function.Surjective side := by
  intro t
  obtain ⟨e⟩ := ‹Nonempty (Fin m)›
  have go {a b} (p : BlanusaFaces.DualPath (fun e => (side (e,0),side (e,1))) a b) :
      (∃ s, side s = a) ↔ ∃ s, side s = b := by
    induction p with
    | refl => rfl
    | step d => exact ⟨fun _ => ⟨(d,1),rfl⟩,fun _ => ⟨(d,0),rfl⟩⟩
    | symm _ ih => exact ih.symm
    | trans _ _ ih jh => exact ih.trans jh
  exact (go (conn (side (e,0)) t)).mp ⟨_,rfl⟩

/-- An embedding supplies two sides of each edge, one cyclic walk per
actual disk and the exact kernel on graph cycles. No rotation, cyclic
ordering, regular neighbourhood, or homology rank is supplied. -/
theorem facial_orbits [Nonempty (Fin m)]
    (disk : ∀ t : Face (range g), region (range g) t ≃ₜ Plane) :
    ∃ W : Walks (Fin G.stars.length) (Fin m) (Face (range g)),
      W.ends = J.ends ∧ Function.Surjective W.face ∧
      (∀ s r, W.next.SameCycle s r ↔ W.face s = W.face r) ∧
      (∀ e t, touchesEdge J g inj e t ↔ t = W.face (e,0) ∨ t = W.face (e,1)) ∧
      (∀ a b, BlanusaFaces.DualPath (fun e => (W.face (e,0),W.face (e,1))) a b) ∧
      (∀ x : G.Cycle, factorClass ((graphDrawing J).map g) x = 0 ↔
        ∃ u, Represents (fun e => (W.face (e,0),W.face (e,1))) u x) := by
  obtain ⟨W,ends,hit,path,ker⟩ := embedding_walks J g inj disk
  let a (s : Fin m × Fin 2) := (W.ends s.1 (W.start s),W.face s)
  let b (s : Fin m × Fin 2) := (W.ends s.1 (1-W.start s),W.face s)
  obtain ⟨r,hr,join⟩ := CellularBetti.join_at_vertices a b W.next
    (fun s => Prod.ext (W.follows s) (W.same s))
  let W' : Walks (Fin G.stars.length) (Fin m) (Face (range g)) :=
    ⟨W.ends,W.face,W.start,r,fun i => congrArg Prod.snd (hr i),fun i => congrArg Prod.fst (hr i)⟩
  refine ⟨W',ends,dual_onto W.face path,?_,hit,path,ker⟩
  let D := embeddedCells J.ends g inj (Edmonds.loopless J)
  have image : D.allEdges = range g := embeddedCells_range ..
  intro s u
  constructor
  · intro cycle
    obtain ⟨i,hi⟩ := cycle.exists_nat_pow_eq
    rw [← hi]
    clear hi
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ',Perm.mul_apply,W'.same]; exact ih
  · intro eq
    let t := W.face s
    let k (i) := decide (r.SameCycle s i)
    have stable (i) : k (r i) = k i := by simp [k,sameCycle_apply_right]
    have contact (i : Fin m × Fin 2) (v) (hv : D.vertex v ∈ range (D.edge i.1)) :
        ∃ j, a j = (v,W.face i) ∧ k j = k i := by
      have h : D.vertex v ∈ range D.vertex ∩ range (D.edge i.1) := ⟨mem_range_self _,hv⟩
      rw [D.endpoints] at h
      have endpt : v = W.ends i.1 0 ∨ v = W.ends i.1 1 := by
        rw [ends]
        rcases h with h | h
        · exact .inr (D.vertex_inj (h.trans (congrArg g (seg_ends J.ends i.1).1)))
        · exact .inl (D.vertex_inj ((mem_singleton_iff.mp h).trans (congrArg g (seg_ends J.ends i.1).2)))
      have cut : v = W.ends i.1 (W.start i) ∨ v = W.ends i.1 (1-W.start i) := by
        generalize W.start i = j
        fin_cases j
        · exact endpt
        · exact endpt.symm
      rcases cut with h|h
      · exact ⟨i,Prod.ext h.symm rfl,rfl⟩
      · exact ⟨r i,(hr i).trans (Prod.ext h.symm rfl),stable i⟩
    have common (i j) (he : W.face i = W.face j) (v) (hi : D.vertex v ∈ range (D.edge i.1))
        (hj : D.vertex v ∈ range (D.edge j.1)) : k i = k j := by
      obtain ⟨l,la,lk⟩ := contact i v hi
      obtain ⟨n,na,nk⟩ := contact j v hj
      exact lk.symm.trans ((join k stable l n (by rw [la,na,he])).trans nk)
    obtain ⟨closed,_,sub⟩ := EmbeddingFaces.disk_face_frontier J.ends g t (disk t)
    have touch (e) : (∃ y ∈ D.allEdges \ D.without e, y ∈ frontier (region (range g) t)) ↔
        ∃ i, W.face (e,i) = t := by
      rw [image]
      constructor
      · rintro ⟨y,hy,front⟩
        rcases (hit e t).mp ⟨y,hy,front.1⟩ with h|h
        · exact ⟨0,h.symm⟩
        · exact ⟨1,h.symm⟩
      · rintro ⟨i,hi⟩
        have p : touchesEdge J g inj e t := (hit e t).mpr (by
          fin_cases i
          · exact .inl hi.symm
          · exact .inr hi.symm)
        obtain ⟨y,hy,h⟩ := p
        exact ⟨y,hy,h,fun mem => EmbeddingFaces.region_subset t (interior_subset mem) hy.1⟩
    have h := D.support_connected W.face t _ closed.isPreconnected (sub.trans image.symm.subset)
      touch k common s u rfl eq.symm
    exact of_decide_eq_true (h.symm.trans (decide_eq_true (SameCycle.rfl : r.SameCycle s s)))

end HomologicalSnark.Singular
end

end FacialOrbits
