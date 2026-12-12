import HomologicalSnark.PolygonOrders
import HomologicalSnark.RotationAmbient

/-! The rotation correspondence for orientable polygonal embeddings, including
repeated vertices and repeated edges of a face. Genus is read from the ambient
singular first homology of the surface.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open CategoryTheory Set Topology
open scoped Classical
noncomputable section
namespace HomologicalSnark.PolygonGenus
open Singular Singular.OrientedPolygons Singular.EmbeddingFaces Singular.Rotation
open Presentation TraceGenus
open RotationGenus (genus Orbits faceTurn)

variable {F : Type} {G : Presentation 27} (J : EdgeIncidence G)
  (S : Scheme 27 F)

abbrev localTurn := successor S * TraceGenus.rev

theorem faces_turn : faceTurn (localTurn S) = successor S := by
  ext s : 1
  change successor S (TraceGenus.rev (TraceGenus.rev s)) = _
  rw [rev_rev]

theorem labels_onto (pos : ∀ f, 0 < S.length f) : Function.Surjective (OrientedPolygons.label S) := by
  intro i
  exact ⟨S.side ⟨i,⟨0,pos i⟩⟩,by simp [OrientedPolygons.label]⟩

theorem turn_count [Fintype F] (pos : ∀ f, 0 < S.length f) :
    Fintype.card (Orbits (faceTurn (localTurn S))) = Fintype.card F := by
  rw [faces_turn]
  exact count _ _ (labels_onto S pos) (same_face S) (same_face_cycle S)

def vertices (ι : Fin G.stars.length ≃ Vertex) (s : Flag) := ι (J.ends s.1 s.2)

/-- The surface condition forces a genuine three-cycle at every vertex. -/
theorem cubic_of_chart (ι : Fin G.stars.length ≃ Vertex)
    (size : triples (vertices J ι)) (corners : Fan.Corners J.ends S)
    [ChartedSpace Plane (Fan.surface J.ends S)] : Cubic (vertices J ι) (localTurn S) := by
  constructor
  · intro s
    unfold vertices
    apply congrArg ι
    change J.ends (successor S (TraceGenus.rev s)).1 (successor S (TraceGenus.rev s)).2 = _
    rw [corners,rev_at]
    simp
  intro s
  have h : 1 < (Finset.univ.filter fun b => vertices J ι b = vertices J ι s).card := by
    rw [size]; decide
  obtain ⟨b,hb,diff⟩ := Finset.exists_mem_ne h s
  change successor S (TraceGenus.rev s) ≠ s
  rw [rev_at]
  exact Fan.no_return J.ends S (Edmonds.loopless J) corners s b
    (ι.injective (Finset.mem_filter.mp hb).2) diff

def Free {X : TopCat.{0}} (g : realization J ⟶ X) :=
  ∀ a b c : G.Cycle, G.Factor a.val → G.Factor b.val → G.Factor c.val →
    factorClass ((graphDrawing J).map g) a + factorClass ((graphDrawing J).map g) b ≠
      factorClass ((graphDrawing J).map g) c

variable {X : TopCat.{0}} (e : Fan.surface J.ends S ≅ X)

/-- A presentation by oriented faces. No permutation of the vertex stars,
Betti number, homology map or rotation count is part of this datum. -/
def Polygonal (g : realization J ⟶ X) :=
  ∃ (A : Type) (_ : Fintype A) (P : Scheme 27 A),
    Fan.Corners J.ends P ∧ (∀ f, 0 < P.length f) ∧
      ∃ i : Fan.surface J.ends P ≅ X, g = Fan.embedGraph J.ends P ≫ i.hom

theorem cut [Fintype F] (pos : ∀ f, 0 < S.length f) (x : G.Cycle) :
    factorClass ((graphDrawing J).map (Fan.embedGraph J.ends S ≫ e.hom)) x = 0 ↔
      DartCut (localTurn S) x.val := by
  change factorClass ((drawing J S).map e.hom) x = 0 ↔ _
  rw [kernel_iff_cut_of_iso]
  unfold DartCut
  rw [faces_turn]
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨fun s => u (OrientedPolygons.label S s),fun s => congrArg u (same_face S s),hu⟩
  · rintro ⟨u,step,hu⟩
    choose p hp using labels_onto S pos
    have agree (s) : u (p (OrientedPolygons.label S s)) = u s :=
      invariant step (same_face_cycle S _ _ (hp _))
    refine ⟨fun f => u (p f),fun a => ?_⟩
    exact (hu a).trans (congrArg₂ Bool.xor (agree _).symm (agree _).symm)

theorem free_turn [Fintype F] (pos : ∀ f, 0 < S.length f) :
    Free J (Fan.embedGraph J.ends S ≫ e.hom) ↔ TurnFree G (localTurn S) := by
  unfold Free TurnFree
  have eq (a b c : G.Cycle) :
      let P := (graphDrawing J).map (Fan.embedGraph J.ends S ≫ e.hom)
      DartCut (localTurn S) (cycleSum (cycleSum a b) c).val ↔
        factorClass P a + factorClass P b = factorClass P c := by
    rw [← cut J S e pos, factorClass_add, factorClass_add]
    exact ⟨fun h => (eq_neg_of_add_eq_zero_left h).trans (neg_eq_of_add_eq_zero_left (add_self_mod_two _)),
      fun h => h ▸ add_self_mod_two _⟩
  simp only [eq,ne_eq]

variable (ι : Fin G.stars.length ≃ Vertex)
  (which : G = blanusaOne ∨ G = blanusaTwo)
  (frame : triples (vertices J ι) ∧ ∃ d, rootPaths (vertices J ι) d)
  (conn : Fan.ConnectedEdges J.ends)

include e which frame conn in
theorem rank_turn [Fintype F] [ChartedSpace Plane X]
    (corners : Fan.Corners J.ends S) (pos : ∀ f, 0 < S.length f) :
    Module.Finite F₂ (H₁ X) ∧ Module.finrank F₂ (H₁ X) = 2 * genus (localTurn S) := by
  letI : ChartedSpace Plane (Fan.surface J.ends S) := (TopCat.homeoOfIso e).symm.chartedSpace
  letI : Nonempty (Fin G.stars.length) := ⟨ι.symm 0⟩
  have R := Fan.realization J.ends S conn corners pos
  letI := R.t2Space
  letI := R.compactSpace
  letI := R.connectedSpace
  obtain ⟨_,fin,ambient⟩ := blanusa_embedding_betti which J _ R.embedding.isEmbedding.injective
    (fun f => (R.disks f).some)
  rw [Nat.card_congr R.faces.some.symm,Nat.card_eq_fintype_card] at ambient
  have c := cubic_of_chart J S ι frame.1 corners
  have vert := count _ _ (onto_vertices frame.1) c.1 (at_cycle frame.1 c)
  have eq := (RotationGenus.genus_count _ (TraceGenus.connected frame c)).2
  rw [vert,turn_count S pos,Fintype.card_fin,Fintype.card_fin] at eq
  let H := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} F₂) 1).obj coeff
  let l : H₁ (Fan.surface J.ends S) ≃ₗ[F₂] H₁ X := (H.mapIso e).toLinearEquiv
  refine ⟨Module.Finite.of_surjective l.toLinearMap l.surjective,?_⟩
  rw [← l.finrank_eq]
  have av : Fintype.card Vertex = 18 := Fintype.card_fin _
  have b : 2 * genus (localTurn S) + Fintype.card F = 11 := by omega
  exact Nat.add_right_cancel (ambient.trans b.symm)

/-- The graph lies in a closed surface of ambient mod-two Betti number
twice g. The faces are required to have compatible oriented polygonal
attaching data, independently of any enumeration of rotations. -/
def SupportsPolygon (g : Nat) : Prop :=
  ∃ (Y : TopCat.{0}) (_ : T2Space Y) (_ : CompactSpace Y) (_ : ConnectedSpace Y)
    (_ : ChartedSpace Plane Y) (f : realization J ⟶ Y),
    IsClosedEmbedding f ∧ (∀ t : Face (range f), Nonempty (region (range f) t ≃ₜ Plane)) ∧
    Polygonal J f ∧ Module.finrank F₂ (H₁ Y) = 2*g ∧ Free J f

include which frame conn in
theorem rotation_of_polygon {g : Nat} (h : SupportsPolygon J g) :
    SupportsRotation G (vertices J ι) g := by
  obtain ⟨Y,haus,comp,ct,chart,f,_,_,⟨A,fin,P,corners,pos,i,rfl⟩,rank,sf⟩ := h
  letI : ChartedSpace Plane (Fan.surface J.ends P) := (TopCat.homeoOfIso i).symm.chartedSpace
  have eq := (rank_turn J P i ι which frame conn corners pos).2
  exact ⟨_,cubic_of_chart J P ι frame.1 corners,by omega,(free_turn J P i pos).mp sf⟩

def polygonsOf (t : Turn) : Scheme 27 (Orbits (faceTurn t)) :=
  ofPermutation (faceTurn t) (RotationGenus.label _) (RotationGenus.label_surjective _)
    (fun a b => (RotationGenus.label_iff _ a b).symm)

theorem turns_of (t : Turn) : localTurn (polygonsOf t) = t := by
  unfold localTurn polygonsOf
  rw [successor_ofPermutation]
  ext s : 1
  change t (TraceGenus.rev (TraceGenus.rev s)) = t s
  rw [rev_rev]

def Stars := ∀ {A : Type} (P : Scheme 27 A), Cubic (vertices J ι) (localTurn P) →
  ∀ v, Nonempty (Fan.Star J.ends P v)

include which frame conn in
theorem polygon_of_rotation (stars : Stars J ι) {g : Nat}
    (h : SupportsRotation G (vertices J ι) g) : SupportsPolygon J g := by
  obtain ⟨t,c,hg,sf⟩ := h
  let P := polygonsOf t
  have turns : localTurn P = t := turns_of t
  have ok : Cubic (vertices J ι) (localTurn P) := turns.symm ▸ c
  have corners : Fan.Corners J.ends P := by
    intro s
    apply ι.injective
    have step := ok.1 (TraceGenus.rev s)
    change vertices J ι (successor P (TraceGenus.rev (TraceGenus.rev s))) = _ at step
    rw [rev_rev,rev_at] at step
    exact step
  have pos : ∀ f, 0 < P.length f := fun f => Fan.permutation_pos _ _ _ _ f
  letI : Nonempty (Fin G.stars.length) := ⟨ι.symm 0⟩
  have R := Fan.realization J.ends P conn corners pos
  let Y := Fan.surface J.ends P
  letI : ChartedSpace Plane Y := Fan.charted (Edmonds.loopless J) corners pos (stars P ok)
  let i := CategoryTheory.Iso.refl Y
  refine ⟨Y,R.t2Space,R.compactSpace,R.connectedSpace,inferInstance,Fan.embedGraph J.ends P,
    R.embedding,R.disks,⟨_,inferInstance,P,corners,pos,i,(Category.comp_id _).symm⟩,?_,?_⟩
  · have eq := (rank_turn J P i ι which frame conn corners pos).2
    rw [turns,hg] at eq
    exact eq
  · have good := (free_turn J P i pos).mpr (by rwa [turns])
    change Free J (Fan.embedGraph J.ends P ≫ 𝟙 (Fan.surface J.ends P)) at good
    rwa [Category.comp_id] at good

theorem first_correspondence (g : Nat) :
    SupportsPolygon firstIncidence g ↔ SupportsRotation blanusaOne firstAt g :=
  ⟨rotation_of_polygon firstIncidence (Equiv.refl _) (.inl rfl) first_frame first_connected,
    polygon_of_rotation firstIncidence (Equiv.refl _) (.inl rfl) first_frame first_connected
      (fun P => cubic_stars _ P first_frame.1)⟩

theorem second_correspondence (g : Nat) :
    SupportsPolygon secondIncidence g ↔ SupportsRotation blanusaTwo secondAt g :=
  ⟨rotation_of_polygon secondIncidence (Equiv.refl _) (.inr rfl) second_frame second_connected,
    polygon_of_rotation secondIncidence (Equiv.refl _) (.inr rfl) second_frame second_connected
      (fun P => cubic_stars _ P second_frame.1)⟩

theorem explicit_polygons : SupportsPolygon firstIncidence 3 ∧ SupportsPolygon secondIncidence 4 :=
  ⟨(first_correspondence _).mpr explicit_rotations.1,(second_correspondence _).mpr explicit_rotations.2⟩

end HomologicalSnark.PolygonGenus
end
