import Toroidal.BoundaryPaths

namespace Toroidal.RayTraceCover
open Dir HoneycombEuler Rays FaceCorners EmbeddedHoneycomb FaceClosures BoundaryPaths Set Relation
noncomputable section
variable {a b : ℤ} [Fintype (X a b)] (c : Labels a b) (hc : Proper c)

def cell (u : Vertex (X a b)) (d : Dir) := if u.1 then u.2-project a b (offset d) else u.2
def edgeSet (u : Vertex (X a b)) (d : Dir) := range (edgePath (cell u d) d)

private def basicPath (x : X a b) (d : Dir) :
    Path (point (false,x)) (point (true,x+project a b (offset d))) where
  toFun := edgePath x d
  continuous_toFun := continuous_segment _ _ _ _
  source' := (endpoints x d).1
  target' := (endpoints x d).2

private theorem physical_step (u : Vertex (X a b)) (d : Dir) :
    ∃ p : Path (point u) (point (neighbor u d)), range p=edgeSet u d := by
  obtain ⟨s,x⟩ := u; cases s
  · exact ⟨basicPath x d,rfl⟩
  · let y := x-project a b (offset d)
    have hy : y+project a b (offset d)=x := sub_add_cancel _ _
    exact ⟨((basicPath y d).symm).cast (congrArg (fun z => point (true,z)) hy.symm) rfl,
      (basicPath y d).symm_range⟩

/-- All the physical edges reachable from this oriented starting vertex. -/
def traceSet (rev : Bool) (k : Dir) (u : Vertex (X a b)) : Set (Realization (lattice a b)) :=
  {x | x=point u ∨ ∃ v d, ReflTransGen (RayStep c rev k) u v ∧ port v.1 rev (frameAt c v) k d ∧ x∈edgeSet v d}

include hc

theorem unique (rev : Bool) (k : Dir) : Relator.RightUnique (RayStep c rev k) := by
  rintro u _ _ ⟨d,p,rfl⟩ ⟨e,q,rfl⟩
  exact congrArg (neighbor u) (unique_port _ _ _ (frame_good c hc u) _ _ _ p q)

theorem no_return (s : End c) (k : Dir) (v) : ¬ RayStep c (!(side s)) k (vertex c s) v := by
  rintro ⟨d,out,_⟩
  cases s with
  | inl s => exact (initial_ports _ false _ (frame_good c hc _) s.property.1 s.property.2 k).2 d out
  | inr s => exact (initial_ports _ true _ (frame_good c hc _) s.property.1 s.property.2 k).2 d out

theorem continues (s : End c) (k : Dir) {u} (h : ReflTransGen (RayStep c (side s) k) (vertex c s) u) :
    ReflTransGen (RayStep c (side (cross c hc k s)) k) (vertex c (cross c hc k s)) u := by
  have flip : side (cross c hc k s)= !(side s) := by cases s <;> rfl
  rw [flip]; apply reverse_path
  rcases ReflTransGen.total_of_right_unique (unique c hc _ k) h (traversal c hc s k) with done|extra
  · exact done
  · have stop (v) : ¬ RayStep c (side s) k (vertex c (cross c hc k s)) v := by
      simpa only [flip,Bool.not_not] using no_return c hc (cross c hc k s) k v
    exact ((reflTransGen_iff_eq stop).1 extra) ▸ .refl

theorem front (rev : Bool) (k : Dir) {u d} (out : port u.1 rev (frameAt c u) k d) :
    traceSet c rev k u=edgeSet u d ∪ traceSet c rev k (neighbor u d) := by
  obtain ⟨p,hp⟩ := physical_step u d
  have step : RayStep c rev k u (neighbor u d) := ⟨d,out,rfl⟩
  ext x; constructor
  · rintro (rfl|⟨v,j,path,atV,hit⟩)
    · exact Or.inl (hp ▸ p.source_mem_range)
    · rcases path.cases_head with rfl|⟨w,e,tail⟩
      · have eq := unique_port _ _ _ (frame_good c hc _) _ _ _ atV out
        exact Or.inl (eq ▸ hit)
      · have eq := unique c hc _ _ e step
        exact Or.inr (Or.inr ⟨v,j,eq ▸ tail,atV,hit⟩)
  · rintro (hit|rfl|⟨v,j,tail,atV,hit⟩)
    · exact Or.inr ⟨u,d,.refl,out,hit⟩
    · exact Or.inr ⟨u,d,.refl,out,hp ▸ p.target_mem_range⟩
    · exact Or.inr ⟨v,j,tail.head step,atV,hit⟩

/-- A path from a branch to its named terminal traverses every reachable
physical edge of the indicated color. Its range includes the endpoints. -/
theorem full_ray (s : End c) (k : Dir) :
    ∃ p : Path (point (vertex c s)) (point (vertex c (cross c hc k s))),
      range p=traceSet c (side s) k (vertex c s) := by
  let t := vertex c (cross c hc k s)
  have flip : side (cross c hc k s)= !(side s) := by cases s <;> rfl
  have stop (v) : ¬RayStep c (side s) k t v := by simpa only [flip,Bool.not_not] using no_return c hc (cross c hc k s) k v
  have claim {u} (q : ReflTransGen (RayStep c (side s) k) u t) :
      ∃ p : Path (point u) (point t), range p=traceSet c (side s) k u := by
    induction q using ReflTransGen.head_induction_on with
    | refl =>
      refine ⟨Path.refl _,?_⟩; rw [Path.refl_range]
      ext x; constructor
      · intro h; exact Or.inl h
      · rintro (h|⟨v,d,path,out,_⟩)
        · exact h
        · obtain rfl := (reflTransGen_iff_eq stop).1 path
          exact (stop _ ⟨d,out,rfl⟩).elim
    | @head u v e tail ih =>
      obtain ⟨d,out,rfl⟩ := e
      obtain ⟨p,hp⟩ := physical_step u d
      obtain ⟨q,hq⟩ := ih
      exact ⟨p.trans q,by rw [Path.trans_range,hp,hq,front c hc _ _ out]⟩
  exact claim (traversal c hc s k)

private def Ready (u : Vertex (X a b)) := ∀ d, frameAt c u d≠d →
  ∃ s k, ReflTransGen (RayStep c (side s) k) (vertex c s) u ∧ port u.1 (side s) (frameAt c u) k d

private theorem branch_ready {u : Vertex (X a b)} (h : branch c u) : Ready c u := by
  have emits : ∀ s rev f, Function.Bijective f → (∀ j, f j≠j) → positive s rev (sign flat (f flat)) →
      ∀ d, port s rev f (other d (f d)) d := by unfold port positive; decide
  intro d _
  let k := other d (frameAt c u d)
  by_cases hf : positive u.1 false (sign flat (frameAt c u flat))
  · exact ⟨.inl ⟨u,h,hf⟩,k,.refl,emits _ _ _ (frame_good c hc _) h hf d⟩
  · have ht : positive u.1 true (sign flat (frameAt c u flat)) := by
      exact (complementary u.1 _ (frame_good c hc u) h).2 hf
    exact ⟨.inr ⟨u,h,ht⟩,k,.refl,emits _ _ _ (frame_good c hc _) h ht d⟩

set_option synthInstance.maxSize 4096 in
private theorem propagate {u : Vertex (X a b)} {d : Dir} (ready : Ready c u) (active : frameAt c u d≠d) :
    Ready c (neighbor u d) := by
  by_cases br : branch c (neighbor u d)
  · exact branch_ready c hc br
  obtain ⟨s,k,p,out⟩ := ready d active
  have q := p.tail (show RayStep c (side s) k u (neighbor u d) from ⟨d,out,rfl⟩)
  have incoming := (other_end c u (side s) k d).2 out
  have select : ∀ z rev f, Function.Bijective f → (∃ j, f j=j) → ∀ k i j,
      port z (!rev) f k i → f j≠j → j=i ∨ port z rev f k j := by unfold port positive; decide
  intro j hj
  rcases select _ _ _ (frame_good c hc _) (by simpa [branch] using br) k d j incoming hj with rfl|forward
  · have flip : side (cross c hc k s)= !(side s) := by cases s <;> rfl
    exact ⟨cross c hc k s,k,continues c hc s k q,flip ▸ incoming⟩
  · exact ⟨s,k,q,forward⟩

/-- Every oriented changed half-edge, including either side of an edge of a
one-face map, occurs in the trace of a dart from a branch. -/
theorem every_halfedge (cop : IsCoprime a b) (s : End c) (u : Vertex (X a b)) (d : Dir)
    (active : frameAt c u d≠d) : ∃ v k, ReflTransGen (RayStep c (side v) k) (vertex c v) u ∧
      port u.1 (side v) (frameAt c u) k d := by
  have br := BranchConnectivity.isBranch c s
  have r₀ := branch_ready c hc br
  have zero : project a b (offset flat)=0 := map_zero _
  have start : Ready c (false,(vertex c s).2) ∧ c (vertex c s).2 flat≠flat := by
    have hd := br flat
    cases hv : vertex c s with
    | mk side x =>
      rw [hv] at hd r₀
      cases side
      · exact ⟨r₀,hd⟩
      · exact ⟨by simpa [neighbor,zero] using propagate c hc r₀ hd,by simpa [frameAt,atB,zero] using hd⟩
  have next {u w} (edge : ActiveEdge c u w) (r : Ready c u) : Ready c w := by
    obtain ⟨x,k,h,e|e⟩ := edge
    · obtain ⟨rfl,rfl⟩ := e; exact propagate c hc r h
    · obtain ⟨rfl,rfl⟩ := e
      have ne : frameAt c (true,x+project a b (offset k)) k≠k := by simpa [frameAt,atB] using h
      simpa [neighbor] using propagate c hc r ne
  have travel {v w} (path : ReflTransGen (ActiveEdge c) v w) : Ready c v → Ready c w := by
    induction path with
    | refl => exact id
    | tail _ e ih => exact fun r => next e (ih r)
  have atA (x : X a b) (k) (hx : c x k≠k) : Ready c (false,x) :=
    travel (Support.connected cop c hc _ _ flat k start.2 hx) start.1
  obtain ⟨b,x⟩ := u
  cases b
  · exact atA x d active d active
  · let y := x-project a b (offset d)
    have ne : c y d≠d := active
    have reach := propagate c hc (atA y d ne) (show frameAt c (false,y) d≠d from ne)
    have rb : Ready c (true,x) := by simpa [neighbor,y] using reach
    exact rb d active

private theorem tail_corner (x : X a b) (d : Dir) :
    corner c (false,x) d=region c ((mesh a b).right (x,d)) := by cases d <;> rfl

private theorem edge_front {u : Vertex (X a b)} {k d : Dir} {rev : Bool}
    (out : port u.1 rev (frameAt c u) k d) {y : Realization (lattice a b)} (hy : y∈edgeSet u d) :
    y∈changed c k ∩ frontier (regionOpen c (corner c u d)) := by
  have test : ∀ s r f k d, port s r f k d → f d≠d ∧ other d (f d)=k := by unfold port positive; decide
  obtain ⟨s,x⟩ := u
  cases s
  · have ne := test _ _ _ _ _ out
    exact ⟨mem_iUnion.mpr ⟨⟨(x,d),ne⟩,hy⟩,(frontier_edges c _ _).2
      ⟨x,d,ne.1,Or.inr (tail_corner c hc x d).symm,hy⟩⟩
  · let z := x-project a b (offset d)
    have eq : z+project a b (offset d)=x := sub_add_cancel _ _
    have hc' : corner c (true,x) d=region c ((mesh a b).left (z,d)) := eq ▸ head_corner c z d
    have ne : c z d≠d ∧ other d (c z d)=k := test _ _ _ _ _ out
    exact ⟨mem_iUnion.mpr ⟨⟨(z,d),ne⟩,hy⟩,(frontier_edges c _ _).2 ⟨z,d,ne.1,Or.inl hc'.symm,hy⟩⟩

theorem trace_front (s : End c) (k : Dir) : traceSet c (side s) k (vertex c s) ⊆
    changed c k ∩ frontier (regionOpen c (mark c hc (s,k))) := by
  rintro x (rfl|⟨u,d,path,out,hit⟩)
  · let d := direction c hc s k
    obtain ⟨p,eq⟩ := physical_step (vertex c s) d
    exact edge_front c hc (direction_port c hc s k) (eq ▸ p.source_mem_range)
  · have h := edge_front c hc out hit
    rwa [traced_corner c hc s k path out] at h

/-- Equality of the topological frontier with the six *entire physical ray
traces*, with their indicated colors and branch endpoints in cyclic order. -/
theorem six_rays_bound_face (cop : IsCoprime a b) (pos : 0<nBranch c) (h : End c × Dir) :
    let dart (i : ℕ) := (face c hc)^[i] h
    ∃ paths : ∀ i : Fin 6, Path (point (vertex c (dart i.val).1)) (point (vertex c (dart (i.val+1)).1)),
      (∀ i, range (paths i)=traceSet c (side (dart i.val).1) (dart i.val).2 (vertex c (dart i.val).1)) ∧
      (∀ i, range (paths i) ⊆ changed c (dart i.val).2) ∧
      frontier (regionOpen c (mark c hc h))=⋃ i, range (paths i) := by
  let dart (n : ℕ) := (face c hc)^[n] h
  have fixed (n : ℕ) : mark c hc (dart n)=mark c hc h := by
    induction n with
    | zero => rfl
    | succ n ih => exact (mark_face c hc (dart n)).trans ih
      |> fun proof => (show dart (n+1)=face c hc (dart n) from Function.iterate_succ_apply' _ _ _) ▸ proof
  have arc (i : Fin 6) : ∃ p : Path (point (vertex c (dart i.val).1)) (point (vertex c (dart (i.val+1)).1)),
      range p=traceSet c (side (dart i.val).1) (dart i.val).2 (vertex c (dart i.val).1) := by
    obtain ⟨p,hp⟩ := full_ray c hc (dart i.val).1 (dart i.val).2
    have dest : point (vertex c (dart (i.val+1)).1)=point (vertex c (cross c hc (dart i.val).2 (dart i.val).1)) := by
      rw [show dart (i.val+1)=face c hc (dart i.val) from Function.iterate_succ_apply' _ _ _]; rfl
    exact ⟨p.cast rfl dest,hp⟩
  choose paths ranges using arc
  refine ⟨paths,ranges,fun i x hx => (trace_front c hc _ _ ((ranges i) ▸ hx)).1,?_⟩
  obtain ⟨faces,_,records,_⟩ := HexagonalFaces.hexagons c hc cop pos
  have findIndex (g : End c × Dir) (hg : mark c hc g=mark c hc h) : ∃ i : Fin 6, dart i.val=g := by
    obtain ⟨i,hi,_⟩ := six_darts c hc h (projectDart g)
    apply Exists.intro i
    apply records.injective
    exact Prod.ext (faces.injective ((fixed _).trans hg.symm)) hi
  have covers {x : Realization (lattice a b)} {u : Vertex (X a b)} {d : Dir} (act : frameAt c u d≠d)
      (regionEq : corner c u d=mark c hc h) (hit : x∈edgeSet u d) : x∈⋃ i, range (paths i) := by
    obtain ⟨s,k,reach,out⟩ := every_halfedge c hc cop h.1 u d act
    obtain ⟨i,hi⟩ := findIndex (s,k) ((traced_corner c hc s k reach out).symm.trans regionEq)
    apply mem_iUnion.mpr; refine ⟨i,?_⟩
    rw [ranges,hi]; exact Or.inr ⟨u,d,reach,out,hit⟩
  ext x; constructor
  · intro hx
    obtain ⟨z,d,act,sideEq,hit⟩ := (frontier_edges c _ _).1 hx
    rcases sideEq with leftEq|rightEq
    · have act' : frameAt c (true,z+project a b (offset d)) d≠d := by simpa [frameAt,atB] using act
      exact covers act' ((head_corner c z d).trans leftEq) (by simpa [edgeSet,cell] using hit)
    · exact covers (u:=(false,z)) act ((tail_corner c hc z d).trans rightEq) hit
  · intro hx; obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    have inside := (trace_front c hc _ _ ((ranges i) ▸ hi)).2
    rw [Prod.mk.eta,fixed] at inside
    exact inside

end
end Toroidal.RayTraceCover
