import Toroidal.ModelIndex
import Toroidal.HexCap

/-! Glue the marked face disks in the original physical torus. The
resulting covering agrees with every named, parametrized colored ray. -/
namespace Toroidal.MarkedSurface
open Dir TorusCover FlatHexagons EmbeddedHoneycomb HoneycombEuler RegionRows PlanarComplement FaceOccurrences
open Rays FaceCorners CompressedGraph HexagonCover ModelIndex Topology Set MarkedGluing
noncomputable section
variable {a b : ℤ} [Fintype (X a b)] (c : Labels a b) (hc : Proper c)

private abbrev mk (K : AddSubgroup Grid) := QuotientAddGroup.mk' K

private theorem placed_side (K : AddSubgroup Grid) (x : Grid ⧸ K) (i : Fin 6) (t : unitInterval) :
    MarkedGluing.place K (x,⟨ModelFace.side i t,(ModelFace.on_face i t).le⟩)=
      segment K (x+mk K (ModelFace.source i)) standardA (standardB+integerGrid (generator (ModelFace.color i))) (ModelFace.clock i t) := by
  unfold MarkedGluing.place ModelFace.side HexagonWalls.edge EmbeddedHoneycomb.segment; rw [map_add (cellOrigin K),map_add (QuotientAddGroup.mk' _)]
  rw [show cellOrigin K (mk K (ModelFace.source i))=QuotientAddGroup.mk' _ (integerGrid (ModelFace.source i)) by rfl,add_assoc]

/-- Data for one physical face, with the standard hexagon as its domain and
the physical arcs on all six sides. -/
structure FaceDisk (P : X a b → Grid) {K : AddSubgroup Grid} (chart : Grid ⧸ K ≃ BranchOn c false)
    (x : Grid ⧸ K) where
  map : C(ModelFace.Hex,Plane)
  embedded : IsEmbedding map
  range_eq : range map=domain c P (regionAt c hc (chart x))
  side_iff : ∀ z, FlatHexagons.gauge z.val=1 ↔ map z∈frontier (range map)
  tracks : ∀ i t, Q a b (map ⟨ModelFace.side i t,(ModelFace.on_face i t).le⟩)=
    arc c hc (chart (x+mk K (ModelFace.source i)),ModelFace.color i) (ModelFace.clock i t)

private theorem fit (cop : IsCoprime a b) (pos : 0<nBranch c) (K : AddSubgroup Grid)
    (chart : Grid ⧸ K ≃ BranchOn c false)
    (walk : ∀ z d, chart (mk K (z+generator d))=shift c hc d (chart (mk K z))) :
    ∃ P : X a b → Grid, (∀ x, project a b (P x)=x) ∧
      (∀ r : Region c, (∃ H : ↥(interior (domain c P r)) ≃ₜ ↥(FaceClosures.regionOpen c r), ∀ x, (H x).val=Q a b x.val) ∧
        frontier (domain c P r)=domain c P r ∩ (Q a b) ⁻¹' support c) ∧
      Nonempty (∀ x, FaceDisk c hc P chart x) := by
  classical
  obtain ⟨P,hP,strata,charts⟩ := SquareBoundary.marked_face_boundaries c hc cop pos
  refine ⟨P,hP,strata,⟨fun x => Classical.choice ?_⟩⟩
  show Nonempty (FaceDisk c hc P chart x)
  obtain ⟨F,h,emb,rng,bdy,tracks⟩ := charts (.inl (chart x),Dir.up)
  let matchWall := ModelFace.chart.symm.trans h
  obtain ⟨H,boundaryValues⟩ := HexCap.extend matchWall
  let f := F.comp (H : C(ModelFace.Hex,PortalSquare.Square))
  have full : range f=range F := H.surjective.range_comp F
  refine ⟨⟨f,emb.comp H.isEmbedding,full.trans rng,fun z => ⟨?_,?_⟩,?_⟩⟩
  · intro zWall; rw [full,←bdy]
    let w : ModelFace.Wall := ⟨z.val,zWall⟩
    exact ⟨_,⟨matchWall w,mem_univ _,rfl⟩,congrArg F (boundaryValues w).symm⟩
  · rw [full,←bdy]; rintro ⟨_,⟨w,_,rfl⟩,eq⟩
    obtain ⟨v,hv⟩ := matchWall.surjective w
    have same : H ⟨v.val,v.property.le⟩=H z :=
      (boundaryValues v).trans ((congrArg Subtype.val hv).trans (emb.injective eq))
    exact H.injective same ▸ v.property
  · intro i t
    let u := TopologicalGraph.edge DevelopedBoundary.cycleEnds i t
    have step := boundaryValues (ModelFace.chart u)
    change H ⟨ModelFace.side i t,_⟩=(h (ModelFace.chart.symm (ModelFace.chart u))).val at step
    rw [ModelFace.chart.symm_apply_apply] at step
    change Q a b (F (H _))=_
    rw [step]
    have name := names c hc K chart walk x i
    exact (tracks i t).trans (congrArg₂ (arc c hc · ·) name.1 (name.2 t))

private theorem region_safe {r : Region c} {y} (h : y∈FaceClosures.regionOpen c r) : y∉support c := by
  obtain ⟨p,_,eq⟩ := h; exact eq ▸ p.property
private theorem same_region {r s : Region c} {y} (h : y∈FaceClosures.regionOpen c r) (k : y∈FaceClosures.regionOpen c s) : r=s := by
  obtain ⟨p,h,rfl⟩ := h; obtain ⟨q,k,eq⟩ := k
  have pq : q=p := Subtype.ext eq
  change OriginalRegions.label c p=r at h
  change OriginalRegions.label c q=s at k
  exact h.symm.trans (pq ▸ k)

set_option maxHeartbeats 1200000 in
/-- The theta covering used in Theorem 5.1. Its source is the
original physical torus. Each full ray has its prescribed linear theta
parameter, and every fiber has exactly as many points as source branches. -/
theorem covering (cop : IsCoprime a b) (pos : 0<nBranch c) :
    ∃ (K : AddSubgroup Grid) (chart : Grid ⧸ K ≃ BranchOn c false)
      (g : Realization (lattice a b) ≃ₜ Realization K),
      IsCoveringMap ((projection integerGrid K) ∘ g) ∧
      (∀ y, Nat.card (((projection integerGrid K) ∘ g) ⁻¹' {y})=Nat.card (BranchOn c false)) ∧
      (∀ (e : Edge c) (t : unitInterval), g (arc c hc e t)=
        segment K (chart.symm e.1) standardA (standardB+integerGrid (generator e.2)) t) ∧
      ∀ z : Grid, ∃ h : ↥(FaceClosures.regionOpen c (regionAt c hc (chart (mk K z)))) ≃ₜ range FlatHexagons.base,
        ∀ p, (h p).val=projection integerGrid K (g p.val) := by
  classical
  have count := (branch_counts c hc).2.1
  obtain ⟨s⟩ := (Nat.card_pos_iff.mp (show 0<Nat.card (BranchOn c false) by omega)).1
  obtain ⟨K,chart,walk,cover,fibers,_⟩ := actual_lattice_cover c hc cop pos s
  let : Finite (Grid ⧸ K) := Finite.of_equiv (BranchOn c false) chart.symm
  let : T1Space (Realization (lattice a b)) := QuotientAddGroup.t1Space_iff.mpr
    (grid_embedding.isClosedMap _ (isClosed_discrete _))
  obtain ⟨P,hP,strata,⟨D⟩⟩ := fit c hc cop pos K chart walk
  let r (x : Grid ⧸ K) := regionAt c hc (chart x)
  have bij : Function.Bijective r := (regions c hc cop pos).comp chart.bijective
  let cap (p : Parameter K) := Q a b ((D p.1).map p.2)
  have cont : Continuous cap := continuous_prod_of_discrete_left.mpr
    (fun x => QuotientAddGroup.continuous_mk.comp (D x).map.continuous)
  obtain ⟨skeleton,rayMap,_⟩ := MarkedSkeleton.marked_graph c hc K chart walk cop s
  have wallMap (p : Parameter K) (hp : wall p) :
      ∃ v : ↥(support c), v.val=cap p ∧ (skeleton v).val=MarkedGluing.place K p := by
    obtain ⟨x,z⟩ := p; obtain ⟨i,t,atSide⟩ := ModelFace.all_sides ⟨z.val,hp⟩
    have param : (⟨ModelFace.side i t,(ModelFace.on_face i t).le⟩ : ModelFace.Hex)=z := Subtype.ext atSide
    let edge := (chart (x+mk K (ModelFace.source i)),ModelFace.color i)
    obtain ⟨v,hv,gv⟩ := rayMap edge (ModelFace.clock i t)
    refine ⟨v,hv.trans ?_,?_⟩
    · exact ((D x).tracks i t).symm.trans (congrArg (fun z => Q a b ((D x).map z)) param)
    · change (skeleton v).val=MarkedGluing.place K (x,z)
      rw [←param,placed_side]
      change (skeleton v).val=segment K _ _ _ _ at gv
      simpa only [edge,Equiv.symm_apply_apply] using gv
  have inside (p : Parameter K) (hw : ¬wall p) : (D p.1).map p.2∈interior (domain c P (r p.1)) := by
    rw [←(D p.1).range_eq]
    by_contra outside
    exact hw (((D p.1).side_iff _).2 ⟨subset_closure (mem_range_self _),outside⟩)
  have inRegion (p : Parameter K) (hw : ¬wall p) : cap p∈FaceClosures.regionOpen c (r p.1) := by
    obtain ⟨H,Hproj⟩ := (strata (r p.1)).1
    let z := (⟨_,inside p hw⟩ : ↥(interior (domain c P (r p.1))))
    change Q a b z.val∈FaceClosures.regionOpen c (r p.1)
    rw [←Hproj z]; exact (H z).property
  have sur : Function.Surjective cap := by
    intro y; obtain ⟨p,rfl⟩ := QuotientAddGroup.mk'_surjective _ y
    obtain ⟨z,hz⟩ := PhysicalTiles.covers p
    obtain ⟨x,hx⟩ := bij.surjective (region c (project a b z))
    have hit := (fiber_iff c P hP (r x) p (occurrence P z p)).2 ⟨z,hz,hx.symm,rfl⟩
    obtain ⟨t,ht⟩ := (show occurrence P z p∈range (D x).map from (D x).range_eq.symm ▸ hit.1)
    exact ⟨(x,t),(congrArg (Q a b) ht).trans hit.2⟩
  have uniq (p q : Parameter K) (inner : ¬wall p) (eq : cap p=cap q) : p=q := by
    have openP := inRegion p inner
    have other : ¬wall q := by
      intro w; obtain ⟨v,hv,_⟩ := wallMap q w
      exact region_safe c openP ((hv.trans eq.symm) ▸ v.property)
    have idx : p.1=q.1 := bij.injective (same_region c (eq ▸ openP) (inRegion q other))
    obtain ⟨x,z⟩ := p; obtain ⟨y,w⟩ := q; change x=y at idx; subst y
    obtain ⟨H,Hproj⟩ := (strata (r x)).1
    let l := (⟨(D x).map z,inside (x,z) inner⟩ : ↥(interior (domain c P (r x))))
    let v := (⟨(D x).map w,inside (x,w) other⟩ : ↥(interior (domain c P (r x))))
    have same : H l=H v := Subtype.ext ((Hproj l).trans (eq.trans (Hproj v).symm))
    exact Prod.ext rfl ((D x).embedded.injective (congrArg Subtype.val (H.injective same)))
  have seams (p q : Parameter K) (hp : wall p) (hq : wall q) : cap p=cap q ↔ MarkedGluing.place K p=MarkedGluing.place K q := by
    obtain ⟨v,hv,gv⟩ := wallMap p hp; obtain ⟨w,hw,gw⟩ := wallMap q hq
    exact ⟨fun eq => gv.symm.trans ((congrArg (fun x : ↥(support c) => (skeleton x).val)
      (Subtype.ext (hv.trans (eq.trans hw.symm)))).trans gw),
      fun eq => hv.symm.trans ((congrArg Subtype.val (skeleton.injective (Subtype.ext (gv.trans (eq.trans gw.symm))))).trans hw)⟩
  obtain ⟨G,value⟩ := glue cap cont sur uniq seams
  have agree (v : ↥(support c)) : G v.val=(skeleton v).val := by
    obtain ⟨p,hp⟩ := sur v.val
    have on : wall p := by by_contra h; exact region_safe c (inRegion p h) (hp.symm ▸ v.property)
    obtain ⟨w,hw,gw⟩ := wallMap p on
    have same : w=v := Subtype.ext (hw.trans hp)
    exact (congrArg G hp.symm).trans ((value p).trans (gw.symm.trans (congrArg (fun x : ↥(support c) => (skeleton x).val) same)))
  refine ⟨K,chart,G,cover.comp_homeomorph G,fun y => ?_,fun e t => ?_,fun z => ?_⟩
  · let proj := projection integerGrid K
    let B : (((proj ∘ G) ⁻¹' {y}) : Set _) ≃ (proj ⁻¹' {y}) :=
      { toFun x := ⟨G x.val,x.property⟩
        invFun x := ⟨G.symm x.val,by change proj (G (G.symm x.val))=y; rw [G.apply_symm_apply]; exact x.property⟩
        left_inv x := Subtype.ext (G.symm_apply_apply x.val)
        right_inv x := Subtype.ext (G.apply_symm_apply x.val) }
    exact (Nat.card_congr B).trans (fibers y)
  · obtain ⟨v,hv,map⟩ := rayMap e t
    exact (congrArg G hv.symm).trans ((agree v).trans map)
  · let x := mk K z
    have placed (u : tile) : MarkedGluing.place K (x,⟨u.val,u.property.le⟩)=FlatHexagons.source K z u := by
      unfold MarkedGluing.place FlatHexagons.source FlatHexagons.place; rw [map_add]; rfl
    have onto : G '' FaceClosures.regionOpen c (r x)=range (FlatHexagons.source K z) := by
      ext v; constructor
      · rintro ⟨y,hy,rfl⟩; obtain ⟨⟨i,t⟩,hp⟩ := sur y
        have nw : ¬wall (i,t) := by
          intro w; obtain ⟨v,hv,_⟩ := wallMap (i,t) w
          exact region_safe c hy ((hv.trans hp) ▸ v.property)
        have idx : i=x := bij.injective (same_region c (hp ▸ inRegion (i,t) nw) hy)
        subst i
        let u : tile := ⟨t.val,lt_of_le_of_ne t.property nw⟩
        exact ⟨u,(placed u).symm.trans ((value (x,t)).symm.trans (congrArg G hp))⟩
      · rintro ⟨u,rfl⟩
        let t : ModelFace.Hex := ⟨u.val,u.property.le⟩
        exact ⟨cap (x,t),inRegion (x,t) (show ¬wall (x,t) from u.property.ne),(value (x,t)).trans (placed u)⟩
    let toFace := (G.image (FaceClosures.regionOpen c (r x))).trans (Homeomorph.setCongr onto)
    exact ⟨toFace.trans (FlatHexagons.faceMap K z),fun p => FlatHexagons.faceMap_projects K z (toFace p)⟩

/-- The same surface covering realizes the three color sets and both
types of branch point in the named sheet coordinates. -/
theorem realizes_cover (cop : IsCoprime a b) (pos : 0<nBranch c) :
    ∃ (K : AddSubgroup Grid) (chart : Grid ⧸ K ≃ BranchOn c false)
      (g : Realization (lattice a b) ≃ₜ Realization K), Realizes c hc K chart g ∧
      IsCoveringMap ((projection integerGrid K) ∘ g) ∧
      ∀ y, Nat.card (((projection integerGrid K) ∘ g) ⁻¹' {y})=Nat.card (BranchOn c false) := by
  obtain ⟨K,chart,g,cover,degree,tracks,_⟩ := covering c hc cop pos
  have count := (branch_counts c hc).2.1
  obtain ⟨s⟩ := (Nat.card_pos_iff.mp (show 0<Nat.card (BranchOn c false) by omega)).1
  refine ⟨K,chart,g,⟨fun k => ?_,fun x => ?_⟩,cover,degree⟩
  · rw [←color_image c hc cop s k]
    ext y; constructor
    · rintro ⟨x,h,rfl⟩; obtain ⟨u,t,rfl⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨chart.symm u,t,(tracks (u,k) t).symm⟩
    · intro h; obtain ⟨x,t,rfl⟩ := mem_iUnion.mp h
      refine ⟨arc c hc (chart x,k) t,mem_iUnion.mpr ⟨chart x,t,rfl⟩,?_⟩
      simpa only [Equiv.symm_apply_apply] using tracks (chart x,k) t
  · let e : Edge c := (chart x,Dir.flat)
    constructor
    · have eq := (congrArg g (arc c hc e).source).symm.trans (tracks e 0)
      simpa [e,CompressedGraph.ends,FaceCorners.vertex,EmbeddedHoneycomb.segment] using eq
    · have eq := (congrArg g (arc c hc e).target).symm.trans (tracks e 1)
      simpa [e,CompressedGraph.ends,FaceCorners.vertex,EmbeddedHoneycomb.segment,generator,add_sub_cancel,add_comm standardA] using eq

end
end Toroidal.MarkedSurface
