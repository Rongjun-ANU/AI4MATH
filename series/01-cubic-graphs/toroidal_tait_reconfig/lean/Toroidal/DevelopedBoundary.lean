import Toroidal.LiftedFaceWalk

/-! The lifted boundary of a physical face, with the parametrization used
by the marked graph cover on every side. -/
namespace Toroidal.DevelopedBoundary
open Dir TorusCover FlatHexagons EmbeddedHoneycomb HoneycombEuler PhysicalTiles PhysicalCellPaths
open RegionDevelopment RegionRows DevelopedHeights OriginalRegions FaceOccurrences PlanarComplement
open Rays FaceCorners CompressedGraph LiftedFaceWalk Set Topology
noncomputable section
variable {a b : ℤ} [Fintype (X a b)] (c : Labels a b) (hc : Proper c)

abbrev cycleEnds (i : Fin 6) : Bool → Fin 6 | false => i | true => i+1

def namedEdge (s : End c) (k : Dir) : Edge c :=
  match s with | .inl v => (v,k) | .inr u => ((opposite c hc k).symm u,k)

def sideTime (s : End c) : unitInterval ≃ₜ unitInterval :=
  match s with | .inl _ => Homeomorph.refl _ | .inr _ => unitInterval.symmHomeomorph

private theorem directed (s : End c) (k : Dir) :
    ∃ A : Path (point (vertex c s)) (point (vertex c (cross c hc k s))),
      IsEmbedding A ∧ range A=RayTraceCover.traceSet c (side s) k (vertex c s) ∧
      (∀ t, A t=arc c hc (namedEdge c hc s k) (sideTime c s t)) ∧
      (∀ t, t≠0 → t≠1 → sideTime c s t≠0 ∧ sideTime c s t≠1) := by
  cases s with
  | inl u =>
    exact ⟨arc c hc (u,k),arc_embeds c hc _,arc_range c hc _,
      fun _ => rfl,fun _ z o => ⟨z,o⟩⟩
  | inr u =>
    let v := (opposite c hc k).symm u
    let e : Edge c := (v,k)
    have matchEnd : point (vertex c (.inr u))=point (vertex c (ends c hc e true)) :=
      congrArg (fun z => point (vertex c (.inr z))) ((opposite c hc k).apply_symm_apply u).symm
    let A := (arc c hc e).symm.cast matchEnd rfl
    have forward := reverse_trace c hc (.inl v) k
    have backward := reverse_trace c hc (.inr u) k
    have traces : trace c e=RayTraceCover.traceSet c true k u.val := by
      apply Subset.antisymm _ backward
      simpa only [v,cross,vertex,side,Equiv.apply_symm_apply] using forward
    refine ⟨A,(arc_embeds c hc e).comp unitInterval.symmHomeomorph.isEmbedding,
      ((arc c hc e).symm_range.trans (arc_range c hc e)).trans traces,fun _ => rfl,?_⟩
    intro t z o
    exact ⟨fun h => o ((unitInterval.symm_inj).mp (h.trans unitInterval.symm_one.symm)),
      fun h => z ((unitInterval.symm_inj).mp (h.trans unitInterval.symm_zero.symm))⟩

private theorem six_cycle (i j : Fin 6)
    (head : i=j ∨ i=j+1) (tail : i+1=j ∨ i+1=j+1) : i=j := by
  revert i j; decide

/-- A six-cycle in the plane whose sides lie over embedded physical rays.
If two side interiors touch above the same physical edge, unique path
lifting forces their entire sides to agree. Distinct corners exclude this. -/
private theorem simple (u : Fin 6 → Plane) (inj : Function.Injective u)
    (p : ∀ i, Path (u i) (u (i+1))) (e : Fin 6 → Edge c)
    (clock : Fin 6 → unitInterval ≃ₜ unitInterval)
    (track : ∀ i t, Q a b (p i t)=arc c hc (e i) (clock i t))
    (interiorTime : ∀ i t, t≠0 → t≠1 → clock i t≠0 ∧ clock i t≠1)
    (marked : ∀ i, ∃ z : End c, Q a b (u i)=point (vertex c z)) :
    IsEmbedding (TopologicalGraph.realize cycleEnds u p) := by
  have disc : IsDiscrete ((lattice a b).map integerGrid : Set Plane) :=
    (show IsDiscrete (lattice a b : Set Grid) from isDiscrete_iff_discreteTopology.mpr inferInstance).image grid_embedding.isEmbedding.isInducing
  have cov := (((lattice a b).map integerGrid).isAddQuotientCoveringMap_of_comm disc).isCoveringMap
  have awayZ (i t) (z : t≠0) (o : t≠1) (w : End c) :
      Q a b (p i t)≠point (vertex c w) := by
    rw [track]; exact away c hc _ (interiorTime i t z o).1 (interiorTime i t z o).2 w
  have separate (i t) (z : t≠0) (o : t≠1) (j) : p i t≠u j := by
    intro xy; obtain ⟨w,hw⟩ := marked j
    exact awayZ i t z o w ((congrArg (Q a b) xy).trans hw)
  have endpoint (i j) (h : u i∈range (p j)) : i=j ∨ i=j+1 := by
    obtain ⟨t,ht⟩ := h
    by_cases z : t=0
    · exact Or.inl (inj (ht.symm.trans (z ▸ (p j).source)))
    by_cases o : t=1
    · exact Or.inr (inj (ht.symm.trans (o ▸ (p j).target)))
    exact (separate j t z o i ht).elim
  refine TopologicalGraph.embedding cycleEnds u p inj separate ?_
  intro i t z o j s xy
  have hit (i t) : Q a b (p i t)∈trace c (e i) := by rw [track,←arc_range c hc]; exact mem_range_self _
  have same : e i=e j := edges_meet c hc _ _ (hit i t) (xy.symm ▸ hit j s) (awayZ i t z o)
  let h := (clock i).trans (clock j).symm
  have eq (r) : Q a b (p i r)=Q a b (p j (h r)) := by
    rw [track,track,same]; dsimp only [h,Homeomorph.trans_apply]; rw [Homeomorph.apply_symm_apply]
  have times : h t=s := by
    apply (clock j).injective; apply (arc_embeds c hc (e j)).injective
    exact ((track j (h t)).symm.trans (eq t).symm).trans ((congrArg (Q a b) xy).trans (track j s))
  have lifts : (p i : unitInterval → Plane)=(p j) ∘ h := cov.eq_of_comp_eq
    (p i).continuous ((p j).continuous.comp h.continuous) (funext eq) t (by rw [Function.comp_apply,times,xy])
  have contained : range (p i)⊆range (p j) := by
    rintro x ⟨r,rfl⟩; exact ⟨h r,(congrFun lifts r).symm⟩
  obtain rfl : i=j := six_cycle _ _ (endpoint i j (contained (p i).source_mem_range))
    (endpoint (i+1) j (contained (p i).target_mem_range))
  exact ⟨rfl,by simpa [h] using times⟩

private theorem chart_of_rows (P : X a b → Grid) (lifted : ∀ x, project a b (P x)=x)
    (across : ∀ e : RegionEuler.Mesh.Omitted (keep c), P ((mesh a b).left e)-P ((mesh a b).right e)=delta e.val.2)
    (r : Region c)
    (fill : ∀ z d n, z∈centers c P r → advance d z n ∈centers c P r → ∀ i≤n, advance d z i ∈centers c P r) :
    ∃ F : C(PortalSquare.Square,Plane), IsEmbedding F ∧ range F=domain c P r ∧
      ∀ x, PortalSquare.Inside x → F x∈interior (domain c P r) := by
  obtain ⟨f,emb,rng,inter⟩ := ClosedPhysicalFaces.developed_disk_chart c P lifted across r fill
  let F := (BrickChart.unbrick : C(Plane,Plane)).comp f
  have image : BrickChart.unbrick '' range f=domain c P r := by
    ext x; constructor
    · rintro ⟨y,hit,rfl⟩
      obtain ⟨z,hz⟩ := mem_iUnion.mp (rng ▸ hit)
      exact mem_iUnion.mpr ⟨z,(BrickChart.maps_brick _ _).2 hz⟩
    · intro h; obtain ⟨z,hz⟩ := mem_iUnion.mp h
      have hb := (BrickChart.maps_brick z.val (BrickChart.unbrick.symm x)).1 (by simpa using hz)
      exact ⟨BrickChart.unbrick.symm x,rng.symm ▸ mem_iUnion.mpr ⟨z,hb⟩,BrickChart.unbrick.apply_symm_apply _⟩
  refine ⟨F,BrickChart.unbrick.isEmbedding.comp emb,(range_comp (⇑BrickChart.unbrick) (⇑f)).trans image,fun x inside => ?_⟩
  rw [←image,←BrickChart.unbrick.image_interior]
  exact ⟨f x,inter _ inside,rfl⟩

/-- For each physical face the prescribed six rays, with their original
parameters (reversed at sinks), form an embedded cycle on the frontier
of the developed disk. -/
theorem embedded_boundary (cop : IsCoprime a b) (pos : 0<nBranch c) :
    ∃ P : X a b → Grid, (∀ x, project a b (P x)=x) ∧
      (∀ r : Region c, (∃ H : ↥(interior (domain c P r)) ≃ₜ ↥(FaceClosures.regionOpen c r), ∀ x, (H x).val=Q a b x.val) ∧
        frontier (domain c P r)=domain c P r ∩ (Q a b) ⁻¹' support c) ∧
      (∀ r : Region c, ∃ F : C(PortalSquare.Square,Plane), IsEmbedding F ∧
      range F=domain c P r ∧ ∀ x, PortalSquare.Inside x → F x∈interior (domain c P r)) ∧
      ∀ dart : End c × Dir,
      let w (i : Fin 6) := (face c hc)^[i.val] dart
      ∃ (u : Fin 6 → Plane) (p : ∀ i, Path (u i) (u (i+1))),
        IsEmbedding (TopologicalGraph.realize cycleEnds u p) ∧
        ∀ i, range (p i)⊆frontier (domain c P (mark c hc dart)) ∧
          ∀ t, Q a b (p i t)=arc c hc (namedEdge c hc (w i).1 (w i).2) (sideTime c (w i).1 t) := by
  obtain ⟨P,hP,along,rows⟩ := row_convex c hc cop pos
  have localRow (r : Region c) (z d) (h₁ : z∈centers c P r) (h₂ : neighborCenter z d∈centers c P r) :
      c (project a b (anchor z d)) d=d := by
    have one : advance d z 1=neighborCenter z d := by rw [show 1=0+1 by rfl,advance_succ]; simp [advance]
    simpa [advance] using (rows r z d 1 h₁ (one.symm ▸ h₂)).2 0 (by decide)
  refine ⟨P,hP,fun r => DevelopedFaceInterior.stratum c P hP along r (localRow r),
    fun r => chart_of_rows c P hP along r (fun z d n h h' => (rows r z d n h h').1),fun dart => ?_⟩
  let w (i : Fin 6) := (face c hc)^[i.val] dart
  let r := mark c hc dart
  have row := localRow r
  have same (n : ℕ) : mark c hc ((face c hc)^[n] dart)=r := by
    induction n with | zero => rfl | succ n ih => rw [Function.iterate_succ_apply',mark_face,ih]
  obtain ⟨_,_,_,_,six⟩ := FaceClosures.six_sided_disks c hc cop pos
  have next (i : Fin 6) : w (i+1)=face c hc (w i) := by
    have wrap : (face c hc)^[(i+1 : Fin 6).val] dart=(face c hc)^[i.val+1] dart := by
      fin_cases i <;> first | rfl | exact (six dart).symm
    exact wrap.trans (Function.iterate_succ_apply' _ _ _)
  let liftPt (a : End c × Dir) := cornerLift P (vertex c a.1) (direction c hc a.1 a.2)
  let u (i : Fin 6) := liftPt (w i)
  have distinct : Function.Injective u := by
    intro i j eq
    have de := corner_injective c P hP along hc r row (w i) (w j) (same _) (same _) eq
    exact (six_darts c hc dart (projectDart (w j))).unique (congrArg projectDart de) rfl
  let e (i : Fin 6) := namedEdge c hc (w i).1 (w i).2
  let time (i : Fin 6) := sideTime c (w i).1
  obtain ⟨_,front⟩ := DevelopedFaceInterior.stratum c P hP along r row
  have get (i : Fin 6) : ∃ p : Path (u i) (u (i+1)),
      (∀ t, Q a b (p t)=arc c hc (e i) (time i t)) ∧
      (∀ t, t≠0 → t≠1 → time i t≠0 ∧ time i t≠1) ∧ range p⊆frontier (domain c P r) := by
    obtain ⟨A,emb,img,param,inside⟩ := directed c hc (w i).1 (w i).2
    obtain ⟨p,_,lifted,inD⟩ := prescribed_ray c P hP along hc (w i).1 (w i).2 A emb img
    refine ⟨p.cast rfl (congrArg liftPt (next i)),fun t => (lifted t).trans (param t),inside,?_⟩
    change range p⊆frontier (domain c P r)
    rw [front]
    rintro _ ⟨t,rfl⟩
    refine ⟨?_,?_⟩
    · rw [←same i.val]; exact inD (mem_range_self t)
    · have tr := img ▸ mem_range_self (f := A) t
      exact mem_iUnion.mpr ⟨(w i).2,(lifted t).symm ▸ (RayTraceCover.trace_front c hc (w i).1 (w i).2 tr).1⟩
  choose p hp using get
  refine ⟨u,p,simple c hc u distinct p e time (fun i => (hp i).1) (fun i => (hp i).2.1)
    (fun i => ⟨(w i).1,corner_projects P hP _ _⟩),fun i => ⟨(hp i).2.2,(hp i).1⟩⟩

end
end Toroidal.DevelopedBoundary
