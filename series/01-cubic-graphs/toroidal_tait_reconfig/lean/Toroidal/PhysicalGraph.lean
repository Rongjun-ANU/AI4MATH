import Toroidal.TopologicalGraph
import Toroidal.PhysicalEdgeEmbedding

namespace Toroidal.PhysicalGraph
open Dir EmbeddedHoneycomb FlatHexagons TorusCover PhysicalEdgeEmbedding PlanarComplement
open Set Topology
noncomputable section
variable {a b : ℤ}
private abbrev X (a b : ℤ) := TorusCell a b

theorem origin_injective (K : AddSubgroup Cell) : Function.Injective (cellOrigin K) := by
  intro x y h
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  obtain ⟨w,rfl⟩ := QuotientAddGroup.mk'_surjective _ y
  have eq : QuotientAddGroup.mk' (K.map integerGrid) (integerGrid (z-w))=0 := by
    rw [map_sub,map_sub]; exact sub_eq_zero.mpr h
  obtain ⟨i,hi,he⟩ := (QuotientAddGroup.eq_zero_iff _).1 eq
  have k : z-w ∈ K := grid_embedding.injective he ▸ hi
  exact sub_eq_zero.mp (by rw [←map_sub]; exact (QuotientAddGroup.eq_zero_iff _).2 k)

theorem point_injective : Function.Injective (@point a b) := by
  rintro ⟨s,x⟩ ⟨t,y⟩ h
  cases s <;> cases t
  · exact congrArg (Prod.mk false) (origin_injective _ (add_right_cancel (show cellOrigin _ x+_=cellOrigin _ y+_ from h)))
  · exact (different_sides x y h).elim
  · exact (different_sides y x h.symm).elim
  · exact congrArg (Prod.mk true) (origin_injective _ (add_right_cancel (show cellOrigin _ x+_=cellOrigin _ y+_ from h)))

theorem interior_not_vertex (x : X a b) (d : Dir) (t : Time) (h₀ : t≠0) (h₁ : t≠1)
    (v : Vertex (X a b)) : edgePath x d t≠point v := by
  have lt₀ : 0<t.val := lt_of_le_of_ne t.property.1 (fun h => h₀ (Subtype.ext h.symm))
  have lt₁ : t.val<1 := lt_of_le_of_ne t.property.2 (fun h => h₁ (Subtype.ext h))
  rintro eq; obtain ⟨s,y⟩ := v; cases s
  · exact h₀ (interior_unique x y d .flat lt₀ lt₁ (eq.trans (endpoints y .flat).1.symm)).2.2
  · have flat := (endpoints y .flat).2
    rw [show project a b (offset .flat)=0 from map_zero _,add_zero] at flat
    exact h₁ (interior_unique x y d .flat lt₀ lt₁ (eq.trans flat.symm)).2.2

def tip (e : X a b × Dir) (s : Bool) : Vertex (X a b) :=
  if s then (true,e.1+project a b (offset e.2)) else (false,e.1)

/-- Vertices incident to selected edges. This also handles the empty support. -/
abbrev Nodes (B : Set (X a b × Dir)) := {v : Vertex (X a b) // ∃ (e : B) (s : Bool), tip e.val s=v}
def ends (B : Set (X a b × Dir)) (e : B) (s : Bool) : Nodes B := ⟨tip e.val s,e,s,rfl⟩
def site {B : Set (X a b × Dir)} (v : Nodes B) := point v.val
def arc (B : Set (X a b × Dir)) (e : B) : Path (site (ends B e false)) (site (ends B e true)) :=
  ⟨⟨edgePath e.val.1 e.val.2,continuous_segment _ _ _ _⟩,(endpoints _ _).1,(endpoints _ _).2⟩
def draw (B : Set (X a b × Dir)) := TopologicalGraph.realize (ends B) site (arc B)

theorem range_draw (B : Set (X a b × Dir)) : range (draw B)=⋃ e : B, range (edgePath e.val.1 e.val.2) := by
  rw [draw,TopologicalGraph.realize_range]
  apply union_eq_right.mpr
  rintro _ ⟨⟨v,e,s,rfl⟩,rfl⟩
  apply mem_iUnion.mpr; refine ⟨e,?_⟩
  cases s
  · exact (arc B e).source_mem_range
  · exact (arc B e).target_mem_range

theorem graph_embeds [Finite (X a b)] (B : Set (X a b × Dir)) : IsEmbedding (draw B) := by
  let : T1Space (Realization (lattice a b)) := QuotientAddGroup.t1Space_iff.mpr
    (grid_embedding.isClosedMap _ (isClosed_discrete _))
  apply TopologicalGraph.embedding
  · exact point_injective.comp Subtype.val_injective
  · intro e t h₀ h₁ v; exact interior_not_vertex _ _ _ h₀ h₁ _
  · intro e t h₀ h₁ f u h
    have lt₀ : 0<t.val := lt_of_le_of_ne t.property.1 (fun h => h₀ (Subtype.ext h.symm))
    have lt₁ : t.val<1 := lt_of_le_of_ne t.property.2 (fun h => h₁ (Subtype.ext h))
    obtain ⟨xz,dk,tu⟩ := interior_unique _ _ _ _ lt₀ lt₁ h
    exact ⟨Subtype.ext (Prod.ext xz dk),tu⟩

def active (c : Labels a b) : Set (X a b × Dir) := {e | c e.1 e.2≠e.2}

theorem range_active (c : Labels a b) : range (draw (active c))=support c := by
  rw [range_draw]; ext p; constructor
  · intro h; obtain ⟨e,t,ht⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨Rays.other e.val.2 (c e.val.1 e.val.2),mem_iUnion.mpr ⟨⟨e.val,e.property,rfl⟩,t,ht⟩⟩
  · intro h; obtain ⟨_,hk⟩ := mem_iUnion.mp h
    obtain ⟨e,t,he⟩ := mem_iUnion.mp hk
    exact mem_iUnion.mpr ⟨⟨e.val,e.property.1⟩,t,he⟩

/-- The realized, uncompressed graph of all changed edges in the paper is
homeomorphic to the geometric support, with the given physical parametrizations. -/
def supportHomeomorph [Finite (X a b)] (c : Labels a b) :
    TopologicalGraph.Space (ends (active c)) ≃ₜ ↥(support c) :=
  (graph_embeds _).toHomeomorph.trans (Homeomorph.setCongr (range_active c))

end
end Toroidal.PhysicalGraph
