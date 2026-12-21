import HomologicalSnark.BlanusaEmbedding
import HomologicalSnark.SurfaceWords
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-! Singular homology of closed surfaces given by standard polygon schemas.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open scoped unitInterval Classical
open CategoryTheory Set Topology
noncomputable section
namespace HomologicalSnark.SurfaceTopology
open HomologicalSnark.Singular.EmbeddingFaces

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] [ChartedSpace Plane M]

private def firstHalf : C(I,I) where
  toFun t := ⟨(t:ℝ)/2,by constructor <;> linarith [t.property.1,t.property.2]⟩
  continuous_toFun := by fun_prop

private def secondHalf : C(I,I) where
  toFun t := ⟨(1+(t:ℝ))/2,by constructor <;> linarith [t.property.1,t.property.2]⟩
  continuous_toFun := by fun_prop

def tip (t : I) := t = 0 ∨ t = 1

/-- A single edge of the polygon after the vertices have been identified. -/
theorem support_loop (f : C(I,M)) (same : f 0 = f 1)
    (simple : ∀ t u, f t = f u → t = u ∨ tip t ∧ tip u) :
    SupportCount (range f) 0 := by
  let l := f.comp firstHalf
  let r := f.comp secondHalf
  have fst0 : firstHalf 0 = 0 := by ext; simp [firstHalf]
  have snd1 : secondHalf 1 = 1 := by ext; norm_num [secondHalf]
  have mid : firstHalf 1 = secondHalf 0 := by ext; simp [firstHalf,secondHalf]
  have small (x) : firstHalf x ≠ 1 := by
    intro h
    have e : (x:ℝ)/2 = 1 := congrArg Subtype.val h
    linarith [x.property.2]
  have large (x) : secondHalf x ≠ 0 := by
    intro h
    have e : (1+(x:ℝ))/2 = 0 := congrArg Subtype.val h
    linarith [x.property.1]
  have li : Function.Injective l := by
    intro x y h
    have e := (simple _ _ (show f (firstHalf x) = f (firstHalf y) from h)).elim id
      (fun ⟨a,b⟩ => (a.resolve_right (small _)).trans (b.resolve_right (small _)).symm)
    have q : (x:ℝ)/2 = (y:ℝ)/2 := congrArg Subtype.val e
    exact Subtype.ext (by linarith)
  have ri : Function.Injective r := by
    intro x y h
    have e := (simple _ _ (show f (secondHalf x) = f (secondHalf y) from h)).elim id
      (fun ⟨a,b⟩ => (a.resolve_left (large _)).trans (b.resolve_left (large _)).symm)
    have q : (1+(x:ℝ))/2 = (1+(y:ℝ))/2 := congrArg Subtype.val e
    exact Subtype.ext (by linarith)
  have union : range f = range l ∪ range r := by
    refine Subset.antisymm ?_ (union_subset (range_comp_subset_range firstHalf f) (range_comp_subset_range secondHalf f))
    rintro _ ⟨x,rfl⟩
    rcases le_total (2*(x:ℝ)) 1 with le|le
    · let y : I := ⟨2*x,by constructor <;> linarith [x.property.1]⟩
      exact .inl ⟨y,congrArg f (show firstHalf y = x from Subtype.ext (by
        change 2*(x:ℝ)/2 = (x:ℝ); ring))⟩
    · let y : I := ⟨2*x-1,by constructor <;> linarith [x.property.2]⟩
      exact .inr ⟨y,congrArg f (show secondHalf y = x from Subtype.ext (by
        change (1+(2*(x:ℝ)-1))/2 = (x:ℝ); ring))⟩
  let ends : Finset M := {l 0,l 1}
  have size : ends.card = 2 := Finset.card_pair (li.ne zero_ne_one)
  have inter : range l ∩ range r = (ends : Set M) := by
    rw [show (ends : Set M) = {l 0,l 1} by simp [ends]]
    ext z
    constructor
    · rintro ⟨⟨x,rfl⟩,⟨y,eq⟩⟩
      rcases simple (secondHalf y) (firstHalf x) eq with h|⟨_,h⟩
      · have e : (1+(y:ℝ))/2 = (x:ℝ)/2 := congrArg Subtype.val h
        have one : x = 1 := Subtype.ext (by change (x:ℝ) = 1; linarith [x.property.2,y.property.1])
        exact .inr (congrArg l one)
      · exact .inl (congrArg f ((h.resolve_right (small _)).trans fst0.symm))
    · rintro (rfl|h)
      · exact ⟨mem_range_self _,1,congrArg f snd1 |>.trans (same.symm.trans (congrArg f fst0.symm))⟩
      · rw [mem_singleton_iff] at h
        subst z
        exact ⟨mem_range_self _,0,congrArg f mid.symm⟩
  obtain ⟨count,off⟩ := support_vertices ends
  rw [← inter,size] at count
  rw [← inter] at off
  rw [union]
  convert support_union (isCompact_range l.continuous).isClosed
    (isCompact_range r.continuous).isClosed (support_arc l li) (support_arc r ri) count off using 1
  norm_num

abbrev Disk := ↥(Metric.closedBall (0 : Plane) 1)
def rim : Set Disk := {x | dist x.val 0 = 1}

private def diskInterior : ↥(rimᶜ : Set Disk) ≃ₜ Plane := by
  let u : ↥(rimᶜ : Set Disk) ≃ₜ ↥(Metric.ball (0 : Plane) 1) :=
    { toFun := fun x => ⟨x.val.val,Metric.mem_ball.mpr
        (lt_of_le_of_ne (Metric.mem_closedBall.mp x.val.property) x.property)⟩
      invFun := fun x => ⟨⟨x.val,Metric.mem_closedBall.mpr (Metric.mem_ball.mp x.property).le⟩,
        (Metric.mem_ball.mp x.property).ne⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact u.trans Homeomorph.unitBall.symm

open HomologicalSnark.CellularBetti (Walks handleWord crosscapWord)
variable {E : Type} {W : Walks Unit E Unit}

def endTime (i : Fin 2) : I := if i = 0 then 0 else 1

/-- A closed unit disk with paired sides, whose quotient map has target M.
Each side is parametrized in its letter's direction. The walk specifies
the order around the boundary and the direction of each occurrence.
For the empty word the whole rim collapses to the marked vertex. -/
structure PolygonSchema (M : Type) [TopologicalSpace M] {E : Type}
    (W : Walks Unit E Unit) where
  q : C(Disk,M)
  onto : Function.Surjective q
  interior : ∀ x ∉ rim, ∀ y, q x = q y → x = y
  mark : Disk
  side : E × Fin 2 → C(I,Disk)
  boundary : Nonempty E → rim = {mark} ∪ ⋃ i, range (side i)
  emptyWord : IsEmpty E → q '' rim = {q mark}
  injective : ∀ i, Function.Injective (side i)
  corners : ∀ i, side i (endTime (1 - W.start i)) =
    side (W.next i) (endTime (W.start (W.next i)))
  apart : ∀ i j, i ≠ j → ∀ t u, side i t = side j u → tip t ∧ tip u
  vertex : ∀ i t, q (side i t) = q mark ↔ tip t
  gluing : ∀ i j t u, q (side i t) = q (side j u) ↔
    (i.1 = j.1 ∧ t = u) ∨ (tip t ∧ tip u)

namespace PolygonSchema
variable (P : PolygonSchema M W)

private def letter (e : E) := P.q.comp (P.side (e,0))

private def skeleton (s : Finset E) := {P.q P.mark} ∪ ⋃ e ∈ s, range (P.letter e)

private theorem closed (s) : IsClosed (P.skeleton s) :=
  isClosed_singleton.union (s.finite_toSet.isClosed_biUnion
    fun e _ => (isCompact_range (P.letter e).continuous).isClosed)

private theorem skeleton_count (s) : SupportCount (P.skeleton s) (1 - (s.card : ℤ)) := by
  induction s using Finset.induction_on with
  | empty => simpa [skeleton] using support_singleton (P.q P.mark)
  | @insert e s he ih =>
    have zero : P.letter e 0 = P.q P.mark := (P.vertex _ _).mpr (.inl rfl)
    have one : P.letter e 1 = P.q P.mark := (P.vertex _ _).mpr (.inr rfl)
    have loop := support_loop (P.letter e) (zero.trans one.symm)
      (fun t u h => ((P.gluing (e,0) (e,0) t u).mp h).imp And.right id)
    have eq : P.skeleton s ∩ range (P.letter e) = {P.q P.mark} := by
      ext x
      constructor
      · rintro ⟨h,⟨t,rfl⟩⟩
        rcases h with h|h
        · exact h
        obtain ⟨a,ha⟩ := mem_iUnion.mp h
        obtain ⟨mem,u,hu⟩ := mem_iUnion.mp ha
        have tips := ((P.gluing (a,0) (e,0) u t).mp hu).resolve_left
          (fun h => he ((show a = e from h.1) ▸ mem))
        exact (P.vertex (e,0) t).mpr tips.2
      · rintro (rfl : x = P.q P.mark)
        exact ⟨.inl rfl,0,zero⟩
    have whole : P.skeleton (insert e s) = P.skeleton s ∪ range (P.letter e) := by
      simp [skeleton,union_comm]
    rw [whole,Finset.card_insert_of_notMem he]
    convert support_union (P.closed s) (isCompact_range (P.letter e).continuous).isClosed ih loop
      (show SupportCount _ 1 by rw [eq]; exact support_singleton _)
      (by rw [eq]; exact point_off _ 1 (by decide)) using 1
    push_cast; ring

variable [Fintype E]

private theorem image : P.q '' rim = P.skeleton Finset.univ := by
  rcases isEmpty_or_nonempty E with empty | nonempty
  · rw [P.emptyWord empty]
    change {P.q P.mark} = {P.q P.mark} ∪ ⋃ e ∈ (Finset.univ : Finset E), range (P.letter e)
    refine Set.Subset.antisymm Set.subset_union_left (Set.union_subset (Set.Subset.refl _) ?_)
    intro x hx
    obtain ⟨e,_⟩ := mem_iUnion.mp hx
    exact (empty.false e).elim
  rw [P.boundary nonempty,image_union,image_singleton]
  apply congrArg (fun A : Set M => {P.q P.mark} ∪ A)
  ext x
  constructor
  · rintro ⟨_,h,rfl⟩
    obtain ⟨i,t,rfl⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨i.1,mem_iUnion.mpr ⟨Finset.mem_univ _,t,
      (P.gluing (i.1,0) i t t).mpr (.inl ⟨rfl,rfl⟩)⟩⟩
  · intro h
    obtain ⟨e,h⟩ := mem_iUnion.mp h
    obtain ⟨_,t,rfl⟩ := mem_iUnion.mp h
    exact ⟨P.side (e,0) t,mem_iUnion.mpr ⟨(e,0),t,rfl⟩,rfl⟩

/-- The interior of the standard polygon maps homeomorphically onto
the complement. This uses compactness of the entire disk. -/
private def openFace : ↥((P.skeleton Finset.univ)ᶜ : Set M) ≃ₜ Plane := by
  let U := (P.skeleton Finset.univ)ᶜ
  have pre : P.q ⁻¹' U = rimᶜ := by
    ext x
    change P.q x ∉ P.skeleton Finset.univ ↔ x ∉ rim
    rw [← P.image]
    exact ⟨fun h hx => h ⟨x,hx,rfl⟩,fun hx ⟨y,hy,e⟩ =>
      hx ((P.interior x hx y e.symm).symm ▸ hy)⟩
  have bij : Function.Bijective (U.restrictPreimage P.q) := by
    constructor
    · intro x y h
      have hx : x.val ∉ rim := (show x.val ∈ rimᶜ by rw [← pre]; exact x.property)
      exact Subtype.ext (P.interior _ hx _ (congrArg Subtype.val h))
    · rintro ⟨y,hy⟩
      obtain ⟨x,rfl⟩ := P.onto y
      exact ⟨⟨x,hy⟩,rfl⟩
  haveI : CompactSpace Disk := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have closedQ := P.q.continuous.isClosedMap
  have closedU : IsClosedMap (U.restrictPreimage P.q) := by
    intro t ht
    obtain ⟨B,hB,rfl⟩ := isClosed_induced_iff.mp ht
    exact isClosed_induced_iff.mpr ⟨P.q '' B,closedQ _ hB,(image_restrictPreimage B U P.q).symm⟩
  let e := (Equiv.ofBijective _ bij).toHomeomorphOfContinuousClosed
    P.q.continuous.restrictPreimage closedU
  exact e.symm.trans ((Homeomorph.setCongr pre).trans diskInterior)

theorem singular_betti (D : PolygonSchema M W) :
    Module.Finite F₂ (ambient M 1) ∧ dim (ambient M 1) = Fintype.card E := by
  let A := D.skeleton Finset.univ
  let home : ↥(Aᶜ : Set M) ≃ₜ Plane := D.openFace
  haveI : ConnectedSpace ↥(Aᶜ : Set M) := home.symm.surjective.connectedSpace home.symm.continuous
  haveI : Subsingleton (Face A) := inferInstanceAs (Subsingleton (ConnectedComponents ↥(Aᶜ : Set M)))
  haveI : Nonempty (Face A) := ⟨ConnectedComponents.mk (home.symm 0)⟩
  have eq (t : Face A) : region A t = Aᶜ := by
    refine Subset.antisymm (region_subset _) ?_
    intro x hx
    exact (mem_region ⟨x,hx⟩ t).mpr (Subsingleton.elim _ _)
  let disk (t : Face A) : ↥(region A t) ≃ₜ Plane := (Homeomorph.setCongr (eq t)).trans home
  obtain ⟨_,fin,h⟩ := betti_of_support (D.closed _) (D.skeleton_count _) disk
  have count : Nat.card (Face A) = 1 := Nat.card_unique
  rw [Finset.card_univ,count] at h
  exact ⟨fin,by omega⟩

theorem handles {g : ℕ} (D : PolygonSchema M (handleWord g)) :
    Module.Finite F₂ (ambient M 1) ∧ dim (ambient M 1) = 2*g := by
  simpa [Nat.mul_comm] using D.singular_betti

theorem crosscaps {h : ℕ} (D : PolygonSchema M (crosscapWord h)) :
    Module.Finite F₂ (ambient M 1) ∧ dim (ambient M 1) = h := by
  simpa using D.singular_betti

end PolygonSchema
end HomologicalSnark.SurfaceTopology

namespace HomologicalSnark.Singular
open SurfaceTopology Presentation FlowerSingular FlowerCells
open CellularBetti (handleWord crosscapWord)
open EmbeddingFaces (Face region)

variable {X : TopCat.{0}} [T2Space X] [ChartedSpace Plane X] [ConnectedSpace X] [CompactSpace X]

/-- The genus conclusion uses a standard genus-g surface given by a disk
with g commutators, independently of the embedding being tested. -/
theorem flower_handle_genus {k r : ℕ} [NeZero k] (large : 5 ≤ k) (odd : k%2 = 1)
    (D : PolygonSchema X (handleWord r))
    (g : FlowerSingular.realization k ⟶ X) (inj : Function.Injective g)
    (disk : ∀ t : Face (range g), region (range g) t ≃ₜ Plane)
    (sf : ∀ a b c : Space k, Factor a.val → Factor b.val → Factor c.val →
      flowerClass g a + flowerClass g b ≠ flowerClass g c) :
    Nat.card (Face (range g)) = 2 ∧ r = k := by
  have betti : Module.finrank F₂ (H₁ X) = 2*r := D.handles.2
  have cases := flower_cellular_options large odd g inj disk sf
  omega

theorem blanusa_standard_surfaces {G : Presentation 27} (which : G = blanusaOne ∨ G = blanusaTwo)
    (D : Nonempty (PolygonSchema X (handleWord 2)) ∨ Nonempty (PolygonSchema X (crosscapWord 4)))
    (J : Incidence G) (g : HomologicalSnark.Singular.realization J ⟶ X) (inj : Function.Injective g)
    (disk : ∀ t : Face (range g), region (range g) t ≃ₜ Plane) :
    ∃ a b c : G.Cycle, G.Factor a.val ∧ G.Factor b.val ∧ G.Factor c.val ∧
      factorClass ((graphDrawing J).map g) a + factorClass ((graphDrawing J).map g) b =
        factorClass ((graphDrawing J).map g) c := by
  apply blanusa_cellular_embedding which J g inj disk
  rcases D with A|B
  · exact (Classical.choice A).handles.2
  · exact (Classical.choice B).crosscaps.2

theorem small_standard_surfaces {G : Presentation m} (J : Incidence G) (cover : OddMatchingCover G)
    (D : (∃ r ≤ 1, Nonempty (PolygonSchema X (handleWord r))) ∨
      ∃ h ≤ 3, Nonempty (PolygonSchema X (crosscapWord h))) (g : HomologicalSnark.Singular.realization J ⟶ X) :
    ∃ a b c : G.Cycle, G.Factor a.val ∧ G.Factor b.val ∧ G.Factor c.val ∧
      factorClass ((graphDrawing J).map g) a + factorClass ((graphDrawing J).map g) b =
        factorClass ((graphDrawing J).map g) c := by
  rcases D with ⟨r,small,⟨D⟩⟩|⟨h,small,⟨D⟩⟩
  · haveI : Module.Finite F₂ (H₁ X) := D.handles.1
    have b : Module.finrank F₂ (H₁ X) = 2*r := D.handles.2
    exact graph_map_low_betti J cover g (by omega)
  · haveI : Module.Finite F₂ (H₁ X) := D.crosscaps.1
    have b : Module.finrank F₂ (H₁ X) = h := D.crosscaps.2
    exact graph_map_low_betti J cover g (by omega)

end HomologicalSnark.Singular
end
