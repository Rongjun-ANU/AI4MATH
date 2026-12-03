import Toroidal.EmbeddedRays

/-! The entire suppressed graph with its named branches and colors in the
original torus. Distinct rays can meet only at a common branch endpoint. -/
namespace Toroidal.CompressedGraph
open Dir Rays HoneycombEuler FaceCorners EmbeddedHoneycomb RayTraceCover PhysicalGraph EmbeddedRays Set Relation Topology
noncomputable section
variable {a b : ℤ} [Fintype (TorusCell a b)] (c : Labels a b) (hc : Proper c)
abbrev Edge (c : Labels a b) := BranchOn c false × Dir
def ends (e : Edge c) : Bool → End c
  | false => .inl e.1
  | true => .inr (opposite c hc e.2 e.1)
def trace (e : Edge c) := traceSet c false e.2 e.1.val
def arc (e : Edge c) : Path (point (vertex c (ends c hc e false))) (point (vertex c (ends c hc e true))) :=
  (embedded_ray c hc (.inl e.1) e.2).choose
theorem arc_range (e : Edge c) : range (arc c hc e)=trace c e :=
  (embedded_ray c hc (.inl e.1) e.2).choose_spec.1
theorem arc_embeds (e : Edge c) : IsEmbedding (arc c hc e) :=
  (embedded_ray c hc (.inl e.1) e.2).choose_spec.2

include hc in
theorem end_injective : Function.Injective (vertex c) := by
  rintro (x|x) (y|y) h
  · exact congrArg Sum.inl (Subtype.ext h)
  · have bad := (complementary _ _ (frame_good c hc y.val) y.property.1).1 y.property.2
    exact (bad ((show x.val=y.val from h) ▸ x.property.2)).elim
  · have bad := (complementary _ _ (frame_good c hc x.val) x.property.1).1 x.property.2
    exact (bad ((show y.val=x.val from h.symm) ▸ y.property.2)).elim
  · exact congrArg Sum.inr (Subtype.ext h)

private theorem terminal_unique {Y : Type*} {R : Y → Y → Prop} (one : Relator.RightUnique R)
    {v x y : Y} (p : ReflTransGen R v x) (q : ReflTransGen R v y)
    (sx : ∀ z, ¬R x z) (sy : ∀ z, ¬R y z) : x=y := by
  rcases ReflTransGen.total_of_right_unique one p q with h|h
  · exact ((reflTransGen_iff_eq sx).1 h).symm
  · exact (reflTransGen_iff_eq sy).1 h

include hc in
private theorem same_source {k u} {s t : BranchOn c false}
    (p : ReflTransGen (RayStep c false k) s.val u) (q : ReflTransGen (RayStep c false k) t.val u) : s=t :=
  Subtype.ext (terminal_unique (RayTraceCover.unique c hc true k) (reverse_path c _ _ p) (reverse_path c _ _ q)
    (no_return c hc (.inl s) k) (no_return c hc (.inl t) k))

private theorem branch_hit (e : Edge c) (v : End c) (hit : point (vertex c v)∈trace c e) :
    v=ends c hc e false ∨ v=ends c hc e true := by
  have path := (vertex_on_trace c false e.2 e.1.val (vertex c v)).1 hit
  cases v with
  | inl z => exact Or.inl (congrArg Sum.inl (same_source c hc (s:=z) .refl path))
  | inr z => exact Or.inr (congrArg Sum.inr ((opposite_iff c hc _ _ _).2 path).symm)

include hc in
private theorem any_branch {u : Vertex (TorusCell a b)} (br : branch c u) : ∃ z : End c, vertex c z=u := by
  by_cases h : positive u.1 false (sign flat (frameAt c u flat))
  · exact ⟨.inl ⟨u,br,h⟩,rfl⟩
  · exact ⟨.inr ⟨u,br,(complementary _ _ (frame_good c hc u) br).2 h⟩,rfl⟩

private theorem incoming {u} (e : Edge c) (h : point u∈trace c e) (nonbranch : ¬branch c u) :
    ∃ d, port u.1 true (frameAt c u) e.2 d := by
  have p := (vertex_on_trace c false e.2 _ _).1 h
  rcases p.cases_tail with eq|⟨w,_,d,out,rfl⟩
  · exact (nonbranch (eq ▸ e.1.property.1)).elim
  · exact ⟨d,(other_end c w false _ d).2 out⟩

include hc in
private theorem same_at_vertex {u} (e f : Edge c) (h : point u∈trace c e) (g : point u∈trace c f)
    (nonbranch : ¬branch c u) : e=f := by
  obtain ⟨i,hi⟩ := incoming c e h nonbranch
  obtain ⟨j,hj⟩ := incoming c f g nonbranch
  have classify : ∀ side (p : Dir → Dir), Function.Bijective p → (∃ d, p d=d) → ∀ k l i j,
      port side true p k i → port side true p l j → k=l := by unfold port positive; decide
  have colors := classify _ _ (frame_good c hc u) (by simpa [branch] using nonbranch) _ _ _ _ hi hj
  refine Prod.ext ?_ colors
  apply same_source c hc (k:=e.2) (u:=u)
  · exact (vertex_on_trace c false _ _ _).1 h
  · rw [colors]; exact (vertex_on_trace c false _ _ _).1 g

private theorem edge_coordinates {u : Vertex (TorusCell a b)} {d : Dir} {k} {rev}
    (h : port u.1 rev (frameAt c u) k d) : other d (c (cell u d) d)=k := by
  obtain ⟨s,x⟩ := u; cases s <;> exact h.2

include hc in
theorem edges_meet (e f : Edge c) {x} (he : x∈trace c e) (hf : x∈trace c f)
    (away : ∀ z : End c, x≠point (vertex c z)) : e=f := by
  by_cases vertexAt : ∃ u, x=point u
  · obtain ⟨u,rfl⟩ := vertexAt
    apply same_at_vertex c hc e f he hf
    intro br; obtain ⟨z,eq⟩ := any_branch c hc br
    exact away z (congrArg point eq.symm)
  have nonvertex (u : Vertex (TorusCell a b)) : x≠point u := fun h => vertexAt ⟨u,h⟩
  rcases he with eq|⟨v,i,p,h,t,ht⟩
  · exact (nonvertex _ eq).elim
  rcases hf with eq|⟨w,j,q,g,u,hu⟩
  · exact (nonvertex _ eq).elim
  have nt₀ : 0<t.val := by
    apply lt_of_le_of_ne t.property.1; intro hn
    rw [show t=0 from Subtype.ext hn.symm] at ht
    exact nonvertex _ (ht.symm.trans (endpoints _ _).1)
  have nt₁ : t.val<1 := by
    apply lt_of_le_of_ne t.property.2; intro hn
    rw [show t=1 from Subtype.ext hn] at ht
    exact nonvertex _ (ht.symm.trans (endpoints _ _).2)
  obtain ⟨cells,dirs,_⟩ := PhysicalEdgeEmbedding.interior_unique _ _ _ _ nt₀ nt₁ (ht.trans hu.symm)
  have col : e.2=f.2 := by
    rw [←edge_coordinates c h,←edge_coordinates c g,cells,dirs]
  have ends₁ : point (false,cell v i)∈trace c e := Or.inr ⟨v,i,p,h,0,(endpoints _ _).1⟩
  have ends₂ : point (false,cell w j)∈trace c f := Or.inr ⟨w,j,q,g,0,(endpoints _ _).1⟩
  rw [←cells] at ends₂
  refine Prod.ext ?_ col
  apply same_source c hc (k:=e.2) (u:=(false,cell v i))
  · exact (vertex_on_trace c false _ _ _).1 ends₁
  · rw [col]; exact (vertex_on_trace c false _ _ _).1 ends₂

theorem away (e : Edge c) {t : unitInterval} (left : t≠0) (right : t≠1)
    (z : End c) : arc c hc e t≠point (vertex c z) := by
  intro eq
  have hit : point (vertex c z)∈trace c e := arc_range c hc e ▸ (show _∈range (arc c hc e) from ⟨t,eq⟩)
  rcases branch_hit c hc e z hit with rfl|rfl
  · exact left ((arc_embeds c hc e).injective (eq.trans (arc c hc e).source.symm))
  · exact right ((arc_embeds c hc e).injective (eq.trans (arc c hc e).target.symm))

def draw := TopologicalGraph.realize (ends c hc) (fun z => point (vertex c z)) (arc c hc)

theorem embedded : IsEmbedding (draw c hc) := by
  let : T1Space (Realization (lattice a b)) := QuotientAddGroup.t1Space_iff.mpr
    (TorusCover.grid_embedding.isClosedMap _ (isClosed_discrete _))
  apply TopologicalGraph.embedding
  · exact point_injective.comp (end_injective c hc)
  · exact fun e _ left right => away c hc e left right
  · intro e t left right f u eq
    have same := edges_meet c hc e f (arc_range c hc e ▸ mem_range_self t)
      (arc_range c hc f ▸ (show arc c hc e t∈range (arc c hc f) from ⟨u,eq.symm⟩)) (away c hc e left right)
    subst f; exact ⟨rfl,(arc_embeds c hc e).injective eq⟩

theorem reverse_trace (z : End c) (k : Dir) :
    traceSet c (side z) k (vertex c z) ⊆ traceSet c (side (cross c hc k z)) k (vertex c (cross c hc k z)) := by
  have flip : side (cross c hc k z)= !(side z) := by cases z <;> rfl
  rintro x (rfl|⟨u,d,q,out,hit⟩)
  · exact (vertex_on_trace c _ _ _ _).2 (continues c hc z k .refl)
  · have edge : RayStep c (side z) k u (neighbor u d) := ⟨d,out,rfl⟩
    refine Or.inr ⟨neighbor u d,d,continues c hc z k (q.tail edge),by rw [flip]; exact (other_end c u (side z) k d).2 out,?_⟩
    have cells : cell (neighbor u d) d=cell u d := by
      obtain ⟨s,j⟩ := u; cases s <;> simp [neighbor,cell]
    simpa only [edgeSet,cells] using hit

theorem image (cop : IsCoprime a b) (s : BranchOn c false) : range (draw c hc)=support c := by
  rw [draw,TopologicalGraph.realize_range]
  have color (e : Edge c) : range (arc c hc e) ⊆ changed c e.2 := by
    intro x h
    rw [arc_range] at h
    exact (trace_front c hc (.inl e.1) e.2 h).1
  ext x; constructor
  · rintro (⟨z,rfl⟩|h)
    · obtain ⟨d,p⟩ := branch_direction z
      exact mem_iUnion.mpr ⟨d.2,color d p⟩
    · obtain ⟨e,he⟩ := mem_iUnion.mp h; exact mem_iUnion.mpr ⟨e.2,color e he⟩
  · intro hit; right
    obtain ⟨_,hk⟩ := mem_iUnion.mp hit
    obtain ⟨⟨⟨v,d⟩,active,_⟩,t,ht⟩ := mem_iUnion.mp hk
    obtain ⟨z,k,q,out⟩ := every_halfedge c hc cop (.inl s) (false,v) d active
    have isIn : x∈traceSet c (side z) k (vertex c z) := Or.inr ⟨(false,v),d,q,out,t,ht⟩
    cases z with
    | inl j => exact mem_iUnion.mpr ⟨(j,k),(arc_range c hc _).symm ▸ isIn⟩
    | inr j =>
      have h := reverse_trace c hc (.inr j) k isIn
      exact mem_iUnion.mpr ⟨((opposite c hc k).symm j,k),(arc_range c hc _).symm ▸ h⟩
where
  branch_direction (z : End c) : ∃ e : Edge c, point (vertex c z)∈range (arc c hc e) := by
    cases z with
    | inl u => exact ⟨(u,flat),(arc c hc (u,flat)).source_mem_range⟩
    | inr u =>
      let e : Edge c := ((opposite c hc flat).symm u,flat)
      have hz : ends c hc e true=Sum.inr u := congrArg Sum.inr ((opposite c hc flat).apply_symm_apply u)
      exact ⟨e,congrArg (fun z => point (vertex c z)) hz ▸ (arc c hc e).target_mem_range⟩

/-- Each individual color consists exactly of the full rays with that label.
At a common branch several such color sets may contain the same point. -/
theorem color_image (cop : IsCoprime a b) (s : BranchOn c false) (k : Dir) :
    (⋃ u : BranchOn c false, range (arc c hc (u,k)))=changed c k := by
  ext x; constructor
  · intro h; obtain ⟨u,h⟩ := mem_iUnion.mp h
    rw [arc_range] at h; exact (trace_front c hc (.inl u) k h).1
  · intro h; obtain ⟨⟨⟨v,d⟩,active,col⟩,t,ht⟩ := mem_iUnion.mp h
    obtain ⟨z,j,q,out⟩ := every_halfedge c hc cop (.inl s) (false,v) d active
    obtain rfl : j=k := out.2.symm.trans col
    have hit : x∈traceSet c (side z) j (vertex c z) := Or.inr ⟨(false,v),d,q,out,t,ht⟩
    cases z with
    | inl u => exact mem_iUnion.mpr ⟨u,(arc_range c hc _).symm ▸ hit⟩
    | inr u =>
      have eq := reverse_trace c hc (.inr u) j hit
      exact mem_iUnion.mpr ⟨(opposite c hc j).symm u,(arc_range c hc _).symm ▸ eq⟩

/-- Suppression of degree-two vertices is a homeomorphism of the full
realized graph onto the actual changed support. -/
def supportChart (cop : IsCoprime a b) (s : BranchOn c false) :
    TopologicalGraph.Space (ends c hc) ≃ₜ ↥(support c) :=
  (embedded c hc).toHomeomorph.trans (Homeomorph.setCongr (image c hc cop s))

end
end Toroidal.CompressedGraph
