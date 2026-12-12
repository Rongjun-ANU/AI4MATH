import HomologicalSnark.PolygonFan
import HomologicalSnark.PolygonSectors

/-! The actual graph embedding and complementary disks of a polygonal quotient.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open CategoryTheory CategoryTheory.Limits Set Topology Convexity
open scoped unitInterval Simplicial OnePoint Classical
noncomputable section
namespace HomologicalSnark.Singular.OrientedPolygons.Fan
open Polygon PolygonSectors EmbeddingFaces

variable {V E F : Type} (ends : E → Fin 2 → V) (S : SideLists E F)

theorem interpolate (v : V → ℝ) (p : E → I → ℝ)
    (cont : ∀ e, Continuous (p e)) (l : ∀ e, p e 0 = v (ends e 1))
    (r : ∀ e, p e 1 = v (ends e 0)) :
    ∃ g : C(graphSpace ends,ℝ), (∀ a, g (vtx ends a) = v a) ∧
      ∀ e t, g (seg ends e t) = p e t := by
  let X := TopCat.of ℝ
  let u (a : V) : simplex 0 ⟶ X :=
    TopCat.ofHom (ContinuousMap.const _ (v a))
  let q (e : E) : simplex 1 ⟶ X :=
    TopCat.ofHom (⟨fun z => p e (StdSimplex.homeomorphI z.down),
      (cont e).comp (StdSimplex.homeomorphI.continuous.comp continuous_uliftDown)⟩ : C(simplex 1,ℝ))
  have glue (e : E) (i : Fin 2) :
      SimplexCategory.toTop.map (SimplexCategory.δ i) ≫ q e = u (ends e i) := by
    apply TopCat.ext
    intro z
    change ULift (StdSimplex ℝ (Fin 1)) at z
    have eq : z = ULift.up (StdSimplex.single 0) := Subsingleton.elim _ _
    subst z
    change p e (StdSimplex.homeomorphI (StdSimplex.map i.succAbove
      (StdSimplex.single (0 : Fin 1)))) = v (ends e i)
    rw [StdSimplex.map_single]
    fin_cases i <;> simp [Fin.succAbove,l,r]
  let g := graphDesc ends u q glue
  refine ⟨g.hom,fun a => ?_,fun e t => ?_⟩
  · have eq : (Singular.point ends a).down ≫ g = u a := by
      unfold g graphDesc Singular.point
      dsimp
      erw [Category.assoc,coequalizer.π_desc,Sigma.ι_comp_desc]
    exact ConcreteCategory.congr_hom eq (ULift.up (StdSimplex.single 0))
  · have eq := ConcreteCategory.congr_hom (interval_graphDesc ends u q glue e) (line t)
    change g (seg ends e t) = p e (StdSimplex.homeomorphI (StdSimplex.homeomorphI.symm t)) at eq
    rw [Homeomorph.apply_symm_apply] at eq
    exact eq

theorem graph_parts (x : graphSpace ends) :
    (∃ v, vtx ends v = x) ∨ ∃ e t, t ≠ 0 ∧ t ≠ 1 ∧ seg ends e t = x := by
  rcases graph_cases ends x with h | ⟨e,t,rfl⟩
  · exact .inl h
  by_cases a : t = 0
  · subst t
    exact .inl ⟨_,(seg_ends ends e).1.symm⟩
  by_cases b : t = 1
  · subst t
    exact .inl ⟨_,(seg_ends ends e).2.symm⟩
  exact .inr ⟨e,t,a,b,rfl⟩

private theorem separate_segment (e : E) (t : I) (a : t ≠ 0) (b : t ≠ 1)
    (x : graphSpace ends) (ne : seg ends e t ≠ x) :
    ∃ g : C(graphSpace ends,ℝ), g (seg ends e t) ≠ g x := by
  have bump (u : I) :
      ∃ g : C(graphSpace ends,ℝ), (∀ v, g (vtx ends v) = 0) ∧
      ∀ d s, g (seg ends d s) =
        if d = e then ((s : ℝ) - u) * (s : ℝ) * (1 - s) else 0 := by
    refine interpolate ends (fun _ => 0)
      (fun d s => if d = e then ((s : ℝ) - u) * (s : ℝ) * (1 - s) else 0) ?_ ?_ ?_
    · intro d
      split <;> fun_prop
    · intro d; simp
    · intro d; simp
  have hn := unitInterval.coe_ne_zero.mpr a
  have ho := sub_ne_zero.mpr (unitInterval.coe_ne_one.mpr b).symm
  rcases graph_parts ends x with ⟨v,rfl⟩ | ⟨d,u,_,_,rfl⟩
  · obtain ⟨g,h,k⟩ := bump 0
    exact ⟨g,by rw [k,h,ite_eq_left rfl]; exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hn) hn) ho⟩
  by_cases h : d = e
  · subst d
    have diff : (t : ℝ) ≠ u := fun eq => ne (congrArg (seg ends e) (Subtype.ext eq))
    obtain ⟨g,_,k⟩ := bump u
    refine ⟨g,?_⟩
    rw [k,k,ite_eq_left rfl,ite_eq_left rfl,sub_self,zero_mul,zero_mul]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr diff) hn) ho
  obtain ⟨g,_,k⟩ := bump 0
  refine ⟨g,?_⟩
  rw [k,k,ite_eq_left rfl,ite_eq_right h]
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hn) hn) ho

private theorem separate_graph (x y : graphSpace ends) (ne : x ≠ y) :
    ∃ g : C(graphSpace ends,ℝ), g x ≠ g y := by
  rcases graph_parts ends x with ⟨v,rfl⟩ | ⟨e,t,a,b,rfl⟩
  · rcases graph_parts ends y with ⟨w,rfl⟩ | ⟨e,t,a,b,rfl⟩
    · have h : w ≠ v := fun hw => ne (congrArg (vtx ends) hw.symm)
      let u (a : V) : ℝ := if a = v then 1 else 0
      obtain ⟨g,k,_⟩ := interpolate ends u
        (fun e t => (1 - (t : ℝ)) * u (ends e 1) + (t : ℝ) * u (ends e 0))
        (by intro e; fun_prop) (by intro e; simp) (by intro e; simp)
      exact ⟨g,by rw [k,k]; simp [u,h]⟩
    · obtain ⟨g,h⟩ := separate_segment ends e t a b _ ne.symm
      exact ⟨g,h.symm⟩
  · exact separate_segment ends e t a b _ ne

theorem graph_injective (corners : Corners ends S) :
    Function.Injective (embedGraph ends S) := by
  intro x y eq
  by_contra ne
  obtain ⟨g,h⟩ := separate_graph ends x y ne
  obtain ⟨f,hf⟩ := extend_scalar ends S corners g
  exact h ((hf x).symm.trans ((congrArg f eq).trans (hf y)))

private theorem next_side (f : F) (i : Fin (S.length f)) :
    successor S (S.side ⟨f,i⟩) = S.side ⟨f,finRotate (S.length f) i⟩ := by simp [successor]

/-- A whole closed disk mapped to the fan, sector by sector. Boundary
identifications are allowed. -/
theorem characteristic (f : F) (pos : 0 < S.length f) :
    ∃ g : C(disk,surface ends S), ∀ i r t,
      g (sector i r t) = sheet ends S (S.side ⟨f,i⟩) r t := by
  apply PolygonSectors.descend pos
  · exact fun i => continuous_sheet ends S _
  · exact fun i t => sheet_center ends S _ _
  · intro i r
    rw [sheet_next,next_side]

private def sidePoint (s : Σ k, Fin (S.length k)) (r t : I) :=
  PolygonSectors.point s.2 r t

private def detectPiece (f : F) (s : Side E) (r t : I) : OnePoint interiorDisk :=
  if label S s = f then
    collapse interiorDisk (sidePoint S (S.side.symm s) r t) else ∞

private theorem detector (f : F) :
    ∃ d : C(surface ends S,OnePoint interiorDisk),
      (∀ x, d (embedGraph ends S x) = ∞) ∧
      ∀ k (i : Fin (S.length k)) r t, d (sheet ends S (S.side ⟨k,i⟩) r t) =
        if k = f then collapse interiorDisk (PolygonSectors.point i r t) else ∞ := by
  have eq (k : F) (i : Fin (S.length k)) (r t : I) : detectPiece S f (S.side ⟨k,i⟩) r t =
      if k = f then collapse interiorDisk (PolygonSectors.point i r t) else ∞ := by
    unfold detectPiece label
    rw [Equiv.symm_apply_apply]
    rfl
  have cont (s : Side E) : Continuous (fun q : I × I => detectPiece S f s q.1 q.2) := by
    unfold detectPiece
    split
    · exact (continuous_collapse (U := interiorDisk) Metric.isOpen_ball).comp
        (continuous_point _)
    · exact continuous_const
  have center (s : Side E) (t : I) : detectPiece S f s 0 t = detectPiece S f s 0 0 := by
    simp [detectPiece,sidePoint,PolygonSectors.point]
  have seam (s : Side E) (r : I) : detectPiece S f s r 1 =
      detectPiece S f (successor S s) r 0 := by
    obtain ⟨⟨k,i⟩,rfl⟩ := S.side.surjective s
    rw [next_side,eq,eq,point_next]
  have edge (s : Side E) (t : I) : detectPiece S f s 1 t = ∞ := by
    unfold detectPiece
    split
    · apply collapse_outside
      simp [interiorDisk,Metric.mem_ball,sidePoint,norm_point]
    · rfl
  obtain ⟨d,h,h'⟩ := descend ends S (ContinuousMap.const _ ∞)
    (detectPiece S f) cont center seam edge
  exact ⟨d,h,fun k i r t => (h' _ _ _).trans (eq k i r t)⟩

private def inner : C(interiorDisk,disk) :=
  ⟨fun z => ⟨z.val,Metric.ball_subset_closedBall z.property⟩,continuous_subtype_val.subtype_mk _⟩

private theorem charts (pos : ∀ f, 0 < S.length f) :
    ∃ (u : F → C(interiorDisk,surface ends S)) (d : F → C(surface ends S,OnePoint interiorDisk)),
      (∀ f x, d f (embedGraph ends S x) = ∞) ∧
      (∀ f k z, d f (u k z) = if k = f then (z : OnePoint interiorDisk) else ∞) ∧
      ∀ x, x ∈ range (embedGraph ends S) ∨ ∃ k z, u k z = x := by
  choose g hg using fun f => characteristic ends S f (pos f)
  choose d hd dt using detector ends S
  refine ⟨fun f => (g f).comp inner,d,hd,?_,?_⟩
  · intro f k z
    change d f (g k (inner z)) = _
    obtain ⟨i,r,t,h⟩ := sector_surj (pos k) (inner z)
    have hz : PolygonSectors.point i r t = z.val := congrArg Subtype.val h
    rw [← h,hg,dt,hz,collapse_inside]
  · intro x
    rcases cases_surface ends S x with h|⟨s,r,t,rfl⟩
    · exact Or.inl h
    obtain ⟨⟨k,i⟩,rfl⟩ := S.side.surjective s
    by_cases hr : r = 1
    · subst r
      exact Or.inl ⟨_,(sheet_rim ends S _ _).symm⟩
    have lt : (r : ℝ) < 1 := lt_of_le_of_ne r.property.2 (unitInterval.coe_ne_one.mpr hr)
    have h : PolygonSectors.point i r t ∈ interiorDisk := by
      simpa [interiorDisk,Metric.mem_ball,norm_point] using lt
    exact Or.inr ⟨k,⟨_,h⟩,hg k i r t⟩

private theorem sep_by_map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (f : C(X,Y)) {x y : X} (h : f x ≠ f y) :
    ∃ u v, IsOpen u ∧ IsOpen v ∧ x ∈ u ∧ y ∈ v ∧ Disjoint u v := by
  obtain ⟨u,v,a,b,c,d,e⟩ := t2_separation h
  exact ⟨_,_,a.preimage f.continuous,b.preimage f.continuous,c,d,e.preimage f⟩

theorem hausdorff (corners : Corners ends S) (pos : ∀ f, 0 < S.length f) :
    T2Space (surface ends S) := by
  let : LocallyCompactSpace interiorDisk := Metric.isOpen_ball.locallyCompactSpace
  obtain ⟨u,d,hg,hd,cover⟩ := charts ends S pos
  constructor
  intro x y ne
  rcases cover x with ⟨a,rfl⟩ | ⟨f,z,rfl⟩ <;>
    rcases cover y with ⟨b,rfl⟩ | ⟨k,w,rfl⟩
  · have ab : a ≠ b := fun eq => ne (congrArg (embedGraph ends S) eq)
    obtain ⟨g,h⟩ := separate_graph ends _ _ ab
    obtain ⟨t,ht⟩ := extend_scalar ends S corners g
    exact sep_by_map t (by rw [ht,ht]; exact h)
  · exact sep_by_map (d k) (by rw [hg,hd,ite_eq_left rfl]; exact (OnePoint.coe_ne_infty w).symm)
  · exact sep_by_map (d f) (by rw [hd,hg,ite_eq_left rfl]; exact OnePoint.coe_ne_infty z)
  · apply sep_by_map (d f)
    rw [hd,ite_eq_left rfl,hd]
    split
    · rename_i e
      subst k
      exact fun eq => ne (congrArg (u f) (OnePoint.coe_injective eq))
    · exact OnePoint.coe_ne_infty z

theorem closed_embedding [Finite V] [Finite E] (corners : Corners ends S)
    (pos : ∀ f, 0 < S.length f) : IsClosedEmbedding (embedGraph ends S) := by
  let := compact_graph ends
  let := hausdorff ends S corners pos
  exact (embedGraph ends S).hom.continuous.isClosedEmbedding (graph_injective ends S corners)

/-- The complementary open disks, one for each side list. -/
theorem open_disks (pos : ∀ f, 0 < S.length f) :
    ∃ u : F → C(interiorDisk,surface ends S),
      (∀ f, IsOpenEmbedding (u f)) ∧
      (∀ f k, f ≠ k → Disjoint (range (u f)) (range (u k))) ∧
      ∀ x, x ∉ range (embedGraph ends S) ↔ ∃ f, x ∈ range (u f) := by
  let : LocallyCompactSpace interiorDisk := Metric.isOpen_ball.locallyCompactSpace
  obtain ⟨u,d,hg,hd,cover⟩ := charts ends S pos
  have ind (f k : F) (z : interiorDisk) :
      d f (u k z) ≠ ∞ ↔ k = f := by rw [hd]; split <;> simp_all only [OnePoint.coe_ne_infty,
        ne_eq,not_true_eq_false,not_false_eq_true,iff_self]
  have mark (f : F) (x : surface ends S) : x ∈ range (u f) ↔ d f x ≠ ∞ := by
    constructor
    · rintro ⟨z,rfl⟩
      exact (ind f f z).mpr rfl
    intro h
    rcases cover x with ⟨a,rfl⟩ | ⟨k,z,rfl⟩
    · exact (h (hg f a)).elim
    · rw [← (ind f k z).mp h]
      exact ⟨z,rfl⟩
  refine ⟨u,?_,?_,?_⟩
  · intro f
    have comp : (d f) ∘ (u f) = (OnePoint.some : interiorDisk → OnePoint interiorDisk) := by
      funext z
      exact (hd f f z).trans (ite_eq_left rfl)
    have emb : IsEmbedding (d f ∘ u f) := comp.symm ▸ OnePoint.isOpenEmbedding_coe.isEmbedding
    refine ⟨IsEmbedding.of_comp (u f).continuous (d f).continuous emb,?_⟩
    rw [show range (u f) = {x | d f x ≠ ∞} by ext x; exact mark f x]
    exact isOpen_ne_fun (d f).continuous continuous_const
  · intro f k ne
    apply disjoint_left.mpr
    rintro x hx ⟨z,rfl⟩
    exact ne ((ind f k z).mp ((mark f _).mp hx)).symm
  · intro x
    constructor
    · intro h
      rcases cover x with hx|⟨f,z,hz⟩
      · exact (h hx).elim
      · exact ⟨f,z,hz⟩
    · rintro ⟨f,hf⟩ ⟨a,rfl⟩
      exact ((mark f _).mp hf) (hg f a)

private theorem faces_of_disks {X : Type} [TopologicalSpace X] (A : Set X)
    (u : F → C(interiorDisk,X)) (emb : ∀ f, IsOpenEmbedding (u f))
    (sep : ∀ f k, f ≠ k → Disjoint (range (u f)) (range (u k)))
    (cover : ∀ x, x ∉ A ↔ ∃ f, x ∈ range (u f)) :
    ∃ e : F ≃ Face A, ∀ f, region A (e f) = range (u f) := by
  let z : interiorDisk := ⟨0,Metric.mem_ball_self zero_lt_one⟩
  let : ConnectedSpace interiorDisk :=
    isConnected_iff_connectedSpace.mp ((convex_ball (0 : ℂ) 1).isConnected ⟨_,z.property⟩)
  let v (f : F) (w : interiorDisk) : (Aᶜ : Set X) := ⟨_,(cover _).mpr ⟨f,w,rfl⟩⟩
  let W (f : F) : Set (Aᶜ : Set X) := Subtype.val ⁻¹' range (u f)
  have mem (f : F) (w : interiorDisk) : v f w ∈ W f := ⟨w,rfl⟩
  have op (f : F) : IsOpen (W f) := (emb f).isOpen_range.preimage continuous_subtype_val
  have cl (f : F) : IsClopen (W f) := by
    refine ⟨isOpen_compl_iff.mp (isOpen_iff_forall_mem_open.mpr ?_),op f⟩
    intro x hx
    obtain ⟨k,hk⟩ := (cover x.val).mp x.property
    have ne : f ≠ k := fun eq => hx (eq.symm ▸ hk)
    exact ⟨W k,fun _ hy hz => disjoint_left.mp (sep f k ne) hz hy,op k,hk⟩
  let e (f : F) : Face A := v f z
  have inside (f : F) (w : interiorDisk) : (v f w : Face A) = e f := by
    have h : Continuous (v f) := (u f).continuous.subtype_mk _
    apply ConnectedComponents.coe_eq_coe'.mpr
    exact (isConnected_range h).isPreconnected.subset_connectedComponent
      (mem_range_self z) (mem_range_self w)
  have reg (f : F) : region A (e f) = range (u f) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      have h : y ∈ connectedComponent (v f z) := ConnectedComponents.coe_eq_coe'.mp hy
      exact (cl f).connectedComponent_subset (mem f z) h
    · rintro ⟨w,rfl⟩
      exact ⟨v f w,inside f w,rfl⟩
  have bij : Function.Bijective e := by
    constructor
    · intro f k h
      by_contra ne
      have in_k : u f z ∈ range (u k) := by rw [← reg,← h,reg]; exact mem_range_self z
      exact disjoint_left.mp (sep f k ne) (mem_range_self z) in_k
    · intro a
      obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe a
      obtain ⟨f,w,hw⟩ := (cover x.val).mp x.property
      have eq : v f w = x := Subtype.ext hw
      exact ⟨f,(inside f w).symm.trans (congrArg ConnectedComponents.mk eq)⟩
  exact ⟨Equiv.ofBijective e bij,reg⟩

/-- Intrinsic complementary components correspond bijectively to the
polygon labels. Every component is homeomorphic to the Euclidean plane. -/
theorem face_disks (pos : ∀ f, 0 < S.length f) :
    Nonempty (F ≃ Face (range (embedGraph ends S))) ∧
      ∀ t : Face (range (embedGraph ends S)), Nonempty (region (range (embedGraph ends S)) t ≃ₜ Plane) := by
  obtain ⟨u,emb,sep,cover⟩ := open_disks ends S pos
  obtain ⟨e,h⟩ := faces_of_disks _ u emb sep cover
  refine ⟨⟨e⟩,fun t => ?_⟩
  obtain ⟨f,rfl⟩ := e.surjective t
  exact ⟨(Homeomorph.setCongr (h f)).trans ((emb f).isEmbedding.toHomeomorph.symm.trans
    (Homeomorph.unitBall.symm.trans Complex.orthonormalBasisOneI.repr.toHomeomorph))⟩

def planeChart (pos : ∀ f, 0 < S.length f) (t : Face (range (embedGraph ends S))) :
    region (range (embedGraph ends S)) t ≃ₜ Plane :=
  Classical.choice ((face_disks ends S pos).2 t)

theorem compact [Finite V] [Finite E] : CompactSpace (surface ends S) := by
  let := compact_graph ends
  let D := piece (E := E) (graphSpace ends)
  have spaces : ∀ j, CompactSpace (D j) := by
    rintro (u|s|s)
    · exact inferInstanceAs (CompactSpace (graphSpace ends))
    · exact inferInstanceAs (CompactSpace (ULift (StdSimplex ℝ (Fin 2))))
    · exact inferInstanceAs (CompactSpace (ULift (StdSimplex ℝ (Fin 3))))
  let e := (TopCat.homeoOfIso (TopCat.sigmaIsoSigma D)).symm
  have : CompactSpace (∐ D : TopCat) := e.surjective.compactSpace e.continuous
  let p := coequalizer.π (fromTriangle E (graphSpace ends))
    (ontoSkeleton (interval ends) (successor S) forward)
  exact ((TopCat.epi_iff_surjective p).mp inferInstance).compactSpace p.hom.continuous

end HomologicalSnark.Singular.OrientedPolygons.Fan
