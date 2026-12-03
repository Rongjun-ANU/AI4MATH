import Toroidal.FaceClosures

namespace Toroidal.BoundaryPaths
open Dir HoneycombEuler Rays FaceCorners EmbeddedHoneycomb OriginalRegions FaceClosures
open PhysicalTiles PhysicalCellPaths PlanarComplement Set Relation
noncomputable section
variable {a b : ℤ} [Finite (X a b)]

private theorem incident (x : X a b) (d : Dir) (t : Time) :
    edgePath x d t ∈ tileImage ((mesh a b).left (x,d)) ∧
    edgePath x d t ∈ tileImage ((mesh a b).right (x,d)) := by
  obtain ⟨i,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  let z := if d=Dir.up then i+(0,1) else i
  have eq : anchor z d=i := by cases d <;> simp [z,anchor]
  have tiles := side_tiles z d t
  have A : edgePath (project a b i) d t ∈ tileImage (project a b z) := by
    rw [placed,←eq,←line_projects]; exact ⟨_,tiles.1,rfl⟩
  have B : edgePath (project a b i) d t ∈ tileImage (project a b (neighborCenter z d)) := by
    rw [placed,←eq,←line_projects]; exact ⟨_,tiles.2,rfl⟩
  rcases PhysicalTiles.incidence (a:=a) (b:=b) z d with ⟨hl,hr,_⟩|⟨hr,hl,_⟩
  · rw [eq] at hl hr; exact ⟨hl ▸ A,hr ▸ B⟩
  · rw [eq] at hl hr; exact ⟨hl ▸ B,hr ▸ A⟩

private def forwardPath (x : X a b) (d : Dir) :
    Path (point (false,x)) (point (true,x+project a b (offset d))) where
  toFun := edgePath x d
  continuous_toFun := continuous_segment _ _ _ _
  source' := (endpoints x d).1
  target' := (endpoints x d).2

private theorem ports_changed : ∀ side rev (f : Dir → Dir) k d,
    port side rev f k d → f d≠d ∧ other d (f d)=k := by
  unfold port positive; decide

private theorem trace (c : Labels a b) {x : X a b} {d k : Dir} (hd : c x d≠d ∧ other d (c x d)=k)
    {w : X a b} (hw : w=(mesh a b).left (x,d) ∨ w=(mesh a b).right (x,d)) (t : Time) :
    edgePath x d t ∈ changed c k ∩ frontier (regionOpen c (region c w)) := by
  have color : edgePath x d t ∈ changed c k := mem_iUnion.mpr ⟨⟨(x,d),hd⟩,t,rfl⟩
  refine ⟨color,?_⟩; rw [frontier_face,closure_face]
  refine ⟨mem_iUnion.mpr ⟨⟨w,rfl⟩,?_⟩,mem_iUnion.mpr ⟨k,color⟩⟩
  rcases hw with rfl|rfl
  · exact (incident x d t).1
  · exact (incident x d t).2

omit [Finite (X a b)] in
theorem head_corner (c : Labels a b) (x : X a b) (d : Dir) :
    corner c (true,x+project a b (offset d)) d=region c ((mesh a b).left (x,d)) := by
  have hl : project a b (offset left)= -h a b := by change project a b (-((1,0):Cell))=_; rw [map_neg]; rfl
  cases d <;> simp only [corner,mesh,ite_true,hl,show project a b (offset flat)=0 from map_zero _,
    show project a b (offset up)=v a b from rfl]
  all_goals apply congrArg (region c); abel

/-- The actual segment in the prescribed difference color lies on the
topological frontier of the face on its right, in either traversal direction. -/
theorem step (c : Labels a b) {u : Vertex (X a b)} {d k : Dir} {rev : Bool}
    (out : port u.1 rev (frameAt c u) k d) :
    ∃ p : Path (point u) (point (neighbor u d)),
      range p ⊆ changed c k ∩ frontier (regionOpen c (corner c u d)) := by
  obtain ⟨s,x⟩ := u
  cases s
  · refine ⟨forwardPath x d,?_⟩; rintro _ ⟨t,rfl⟩
    have eq : corner c (false,x) d=region c ((mesh a b).right (x,d)) := by cases d <;> rfl
    rw [eq]; exact trace c (ports_changed _ _ _ _ _ out) (Or.inr rfl) t
  · let y := x-project a b (offset d)
    have hy : y+project a b (offset d)=x := sub_add_cancel _ _
    let p := ((forwardPath y d).symm).cast (congrArg (fun z => point (true,z)) hy.symm) rfl
    refine ⟨p,?_⟩
    change range (forwardPath y d).symm ⊆ _
    rw [Path.symm_range,← hy,head_corner]
    rintro _ ⟨t,rfl⟩
    have ne := ports_changed _ _ _ _ _ out
    exact trace c ne (Or.inl rfl) t

/-- For every dart of the suppressed map, the physical ray is a continuous
path between the named branch points on the frontier of its actual face. -/
theorem ray_on_frontier (c : Labels a b) (hc : Proper c) (s : End c) (k : Dir) :
    ∃ p : Path (point (vertex c s)) (point (vertex c (cross c hc k s))),
      range p ⊆ changed c k ∩ frontier (regionOpen c (mark c hc (s,k))) := by
  let R := RayStep c (side s) k
  have out := direction_port c hc s k
  obtain ⟨first,hfirst⟩ := step c out
  have follow {w : Vertex (X a b)} (path : ReflTransGen R (vertex c s) w) :
      ∃ p : Path (point (vertex c s)) (point w),
        range p ⊆ changed c k ∩ frontier (regionOpen c (mark c hc (s,k))) := by
    induction path with
    | refl =>
      refine ⟨Path.refl _,?_⟩; rw [Path.refl_range]
      exact singleton_subset_iff.mpr (hfirst first.source_mem_range)
    | tail prev edge ih =>
      obtain ⟨d,port,rfl⟩ := edge
      obtain ⟨p,hp⟩ := ih
      obtain ⟨q,hq⟩ := step c port
      rw [traced_corner c hc s k prev port] at hq
      exact ⟨p.trans q, Path.trans_range p q ▸ union_subset hp hq⟩
  exact follow (traversal c hc s k)

/-- Membership in the physical frontier is exactly incidence with a changed
edge of this region. Endpoints where three tiles meet are included. -/
theorem frontier_edges (c : Labels a b) (r : Region c) (p : Realization (lattice a b)) :
    p∈frontier (regionOpen c r) ↔ ∃ x d, c x d≠d ∧
      (region c ((mesh a b).left (x,d))=r ∨ region c ((mesh a b).right (x,d))=r) ∧
      p∈range (edgePath x d) := by
  constructor
  · rw [frontier_face,closure_face]
    rintro ⟨cl,hp⟩
    obtain ⟨⟨x,hr⟩,tile⟩ := mem_iUnion.mp cl
    obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    rw [placed] at tile
    obtain ⟨u,hu,rfl⟩ := tile
    obtain ⟨w,d,t,eq,ne⟩ := on_changed hp
    have hw := (side_tiles w d t).1
    rw [← eq] at hw
    have border (j : Cell) (k : Dir) (h : u∈hex j) (g : u∈hex (neighborCenter j k)) :
        ∃ t : Time, Q a b u=edgePath (project a b (anchor j k)) k t := by
      obtain ⟨t,h⟩ := PhysicalTiles.common_side j k h g
      exact ⟨t,h ▸ line_projects _ _ _⟩
    have labels (j : Cell) (k : Dir) (s : Region c)
        (h : region c (project a b j)=s ∨ region c (project a b (neighborCenter j k))=s) :
        region c ((mesh a b).left (project a b (anchor j k),k))=s ∨
        region c ((mesh a b).right (project a b (anchor j k),k))=s := by
      rcases PhysicalTiles.incidence (a:=a) (b:=b) j k with ⟨hl,hr,_⟩|⟨hr,hl,_⟩
      · rwa [hl,hr]
      · rw [hl,hr]; exact h.symm
    have original (h : region c (project a b w)=r) : ∃ x d, c x d≠d ∧
        (region c ((mesh a b).left (x,d))=r ∨ region c ((mesh a b).right (x,d))=r) ∧
        Q a b u∈range (edgePath x d) :=
      ⟨_,d,ne,labels w d r (Or.inl h),t,((congrArg (Q a b) eq).trans (line_projects _ _ _)).symm⟩
    have join (j : Cell) (k : Dir) (h : u∈hex j) (g : u∈hex (neighborCenter j k))
        (om : c (project a b (anchor j k)) k=k) :
        region c (project a b j)=region c (project a b (neighborCenter j k)) := by
      have e := cross_omitted c (project a b (anchor j k),k) om
      rcases PhysicalTiles.incidence (a:=a) (b:=b) j k with ⟨hl,hr,_⟩|⟨hr,hl,_⟩
      · rwa [hl,hr] at e
      · rw [hl,hr] at e; exact e.symm
    rcases neighbors hu hw with he|⟨k,he⟩|⟨k,he⟩
    · exact original (he ▸ hr)
    · subst w
      by_cases om : c (project a b (anchor z k)) k=k
      · exact original ((join z k hu hw om).symm.trans hr)
      · obtain ⟨t,ht⟩ := border z k hu hw
        exact ⟨_,k,om,labels z k r (Or.inl hr),t,ht.symm⟩
    · subst z
      by_cases om : c (project a b (anchor w k)) k=k
      · exact original ((join w k hw hu om).trans hr)
      · obtain ⟨t,ht⟩ := border w k hw hu
        exact ⟨_,k,om,labels w k r (Or.inr hr),t,ht.symm⟩
  · rintro ⟨x,d,ne,h,t,rfl⟩
    rcases h with h|h
    · rw [←h]; exact (trace c ⟨ne,rfl⟩ (Or.inl rfl) t).2
    · rw [←h]; exact (trace c ⟨ne,rfl⟩ (Or.inr rfl) t).2

/-- The six successive physical paths close in the original torus and run
through the six different directed base darts in the specified order. -/
theorem six_paths [Fintype (X a b)] (c : Labels a b) (hc : Proper c) (cop : IsCoprime a b)
    (pos : 0<nBranch c) (h : End c × Dir) :
    let dart (i : ℕ) := (face c hc)^[i] h
    dart 6=h ∧ (∀ y, ∃! i : Fin 6, projectDart (dart i.val)=y) ∧
    ∀ i : Fin 6, ∃ p : Path (point (vertex c (dart i.val).1)) (point (vertex c (dart (i.val+1)).1)),
      range p ⊆ changed c (dart i.val).2 ∩ frontier (regionOpen c (mark c hc h)) := by
  dsimp only
  refine ⟨(HexagonalFaces.hexagons c hc cop pos).2.2.2 h,six_darts c hc h,?_⟩
  have fixed (n : ℕ) : mark c hc ((face c hc)^[n] h)=mark c hc h := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',mark_face,ih]
  intro i
  obtain ⟨p,hp⟩ := ray_on_frontier c hc (((face c hc)^[i.val] h).1) (((face c hc)^[i.val] h).2)
  have dest : point (vertex c (((face c hc)^[i.val+1] h).1)) =
      point (vertex c (cross c hc (((face c hc)^[i.val] h).2) (((face c hc)^[i.val] h).1))) := by
    rw [Function.iterate_succ_apply']; rfl
  refine ⟨p.cast rfl dest,?_⟩
  change range p ⊆ _
  simpa only [Prod.mk.eta,fixed] using hp

end
end Toroidal.BoundaryPaths
