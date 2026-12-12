import HomologicalSnark.PolygonStar

/-! Open plane charts throughout the polygonal realization, including the graph.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open CategoryTheory CategoryTheory.Limits Set Topology Convexity
open scoped unitInterval Simplicial OnePoint Classical
noncomputable section
namespace HomologicalSnark.Singular.OrientedPolygons.Fan
open Polygon PolygonSectors EmbeddingFaces

variable {V E F : Type} {ends : E → Fin 2 → V} {S : SideLists E F}

namespace Star

variable {v : V} (a : Star ends S v)

private def index (s : Side E) : Fin 3 :=
  if h : start ends s = v then (a.covers s h).choose else 0

private theorem index_dart (i : Fin 3) : a.index (a.dart i) = i := by
  rw [index,dite_eq_left (a.begins i)]
  exact a.unique (a.covers _ (a.begins i)).choose_spec

private def value (s : Side E) (r t : I) : OnePoint interiorDisk :=
  if start ends s = v then coord (plusSlot (a.index s)) (σ r) t
  else if start ends (rev s) = v then coord (minusSlot (a.index (rev s))) (σ t) (σ r)
  else ∞

private theorem value_plus (i : Fin 3) (r t : I) :
    a.value (a.dart i) r t = coord (plusSlot i) (σ r) t := by
  rw [value,ite_eq_left (a.begins i),index_dart]

private theorem value_minus (loops : NoLoops ends) (i : Fin 3) (r t : I) :
    a.value (rev (a.dart i)) r t = coord (minusSlot i) (σ t) (σ r) := by
  have ne : start ends (rev (a.dart i)) ≠ v := by
    exact fun h => start_ne ends loops _ ((a.begins i).trans h.symm)
  rw [value,ite_eq_right ne,rev_rev,ite_eq_left (a.begins i),index_dart]

private theorem continuous_value (s : Side E) :
    Continuous (fun p : I × I => a.value s p.1 p.2) := by
  unfold value
  split
  · have h := (continuous_coord (plusSlot (a.index s))).comp
      (show Continuous (fun p : I × I => (σ p.1,p.2)) by fun_prop)
    simp only [Function.comp_def] at h
    exact h
  split
  · have h := (continuous_coord (minusSlot (a.index (rev s)))).comp
      (show Continuous (fun p : I × I => (σ p.2,σ p.1)) by fun_prop)
    simp only [Function.comp_def] at h
    exact h
  · exact continuous_const

private theorem out_left (j : Fin 6) (x : I) : coord j 1 x = ∞ :=
  coord_out _ _ _ (le_add_of_nonneg_right x.property.1)

private theorem out_right (j : Fin 6) (x : I) : coord j x 1 = ∞ :=
  coord_out _ _ _ (le_add_of_nonneg_left x.property.1)

private theorem center (s : Side E) (t : I) : a.value s 0 t = ∞ := by
  unfold value
  split_ifs <;> simp [out_left,out_right]

private theorem seam (loops : NoLoops ends) (corners : Corners ends S)
    (s : Side E) (r : I) : a.value s r 1 = a.value (successor S s) r 0 := by
  by_cases h : start ends (rev s) = v
  · obtain ⟨i,eq⟩ := a.covers _ h
    have e : s = rev (a.dart i) := by rw [eq,rev_rev]
    rw [e,a.turn,value_minus _ loops,value_plus,unitInterval.symm_one,coord_next,rotate_minus]
  · have ne : start ends (successor S s) ≠ v := by
      have he : start ends (successor S s) = start ends (rev s) := by
        rw [start,corners]
        obtain ⟨e,i⟩ := s
        fin_cases i <;> rfl
      exact he ▸ h
    simp [value,h,ne,out_left,out_right]

private theorem rim_rev (loops : NoLoops ends) (s : Side E) (t : I) :
    a.value (rev s) 1 (σ t) = a.value s 1 t := by
  by_cases h : start ends s = v
  · obtain ⟨i,rfl⟩ := a.covers _ h
    rw [value_minus _ loops,value_plus,unitInterval.symm_symm,unitInterval.symm_one,
      coord_next (plusSlot i),rotate_plus]
  by_cases k : start ends (rev s) = v
  · obtain ⟨i,e⟩ := a.covers _ k
    have e' : s = rev (a.dart i) := by rw [e,rev_rev]
    rw [e',rev_rev,value_plus,value_minus _ loops,unitInterval.symm_one,coord_next,
      rotate_plus]
  simp [value,h,k]

private def vertex (v w : V) : OnePoint interiorDisk :=
  if w = v then collapse interiorDisk 0 else ∞

private theorem rim_start_value (s : Side E) :
    a.value s 1 0 = vertex v (start ends s) := by
  by_cases h : start ends s = v <;> simp [value,h,coord_zero,out_left,vertex]

private theorem graph_value (loops : NoLoops ends) :
    ∃ g : C(graphSpace ends,OnePoint interiorDisk),
      (∀ w, g (vtx ends w) = vertex v w) ∧
      ∀ s t, g (rim ends s t) = a.value s 1 t := by
  let Y := TopCat.of (OnePoint interiorDisk)
  let pointMap (w : V) : simplex 0 ⟶ Y :=
    TopCat.ofHom (ContinuousMap.const _ (vertex v w))
  let edgeMap (e : E) : simplex 1 ⟶ Y :=
    TopCat.ofHom (⟨fun z => a.value (e,1) 1 (StdSimplex.homeomorphI z.down),by
      have h : Continuous (fun z : simplex 1 => ((1 : I),StdSimplex.homeomorphI z.down)) :=
        continuous_const.prodMk (StdSimplex.homeomorphI.continuous.comp continuous_uliftDown)
      have k := (a.continuous_value (e,1)).comp h
      simp only [Function.comp_def] at k
      exact k⟩ : C(simplex 1,OnePoint interiorDisk))
  have glue (e : E) (i : Fin 2) :
      SimplexCategory.toTop.map (SimplexCategory.δ i) ≫ edgeMap e = pointMap (ends e i) := by
    apply TopCat.ext
    intro z
    change ULift (StdSimplex ℝ (Fin 1)) at z
    have eq : z = ULift.up (StdSimplex.single 0) := Subsingleton.elim _ _
    subst z
    change a.value (e,1) 1 (StdSimplex.homeomorphI (StdSimplex.map i.succAbove
      (StdSimplex.single (0 : Fin 1)))) = vertex v (ends e i)
    rw [StdSimplex.map_single]
    fin_cases i
    · change a.value (e,1) 1 (StdSimplex.homeomorphI (StdSimplex.single 1)) = _
      rw [StdSimplex.homeomorphI_single_one]
      have e0 := (a.rim_rev loops (e,0) 0).trans (a.rim_start_value (e,0))
      rw [unitInterval.symm_zero] at e0
      exact e0
    · change a.value (e,1) 1 (StdSimplex.homeomorphI (StdSimplex.single 0)) = _
      rw [StdSimplex.homeomorphI_single_zero]
      exact a.rim_start_value _
  let g := graphDesc ends pointMap edgeMap glue
  have path (e : E) (t : I) : g (seg ends e t) = a.value (e,1) 1 t := by
    have eq := ConcreteCategory.congr_hom (interval_graphDesc ends pointMap edgeMap glue e) (line t)
    change g (seg ends e t) = a.value (e,1) 1
      (StdSimplex.homeomorphI (StdSimplex.homeomorphI.symm t)) at eq
    rw [Homeomorph.apply_symm_apply] at eq
    exact eq
  refine ⟨g.hom,fun w => ?_,fun s t => ?_⟩
  · have eq : (Singular.point ends w).down ≫ g = pointMap w := by
      unfold g graphDesc Singular.point
      dsimp
      erw [Category.assoc,coequalizer.π_desc,Sigma.ι_comp_desc]
    exact ConcreteCategory.congr_hom eq (ULift.up (StdSimplex.single 0))
  · obtain ⟨e,i⟩ := s
    fin_cases i
    · exact (path e (σ t)).trans (a.rim_rev loops (e,0) t)
    · exact path e t

private theorem global_value (loops : NoLoops ends) (corners : Corners ends S) :
    ∃ d : C(surface ends S,OnePoint interiorDisk),
      (∀ w, d (embedGraph ends S (vtx ends w)) = vertex v w) ∧
      ∀ s r t, d (sheet ends S s r t) = a.value s r t := by
  obtain ⟨g,hg,hr⟩ := a.graph_value loops
  obtain ⟨d,hd,hs⟩ := descend ends S g a.value a.continuous_value
    (fun s t => (a.center s t).trans (a.center s 0).symm) (a.seam loops corners)
    (fun s t => (hr s t).symm)
  exact ⟨d,fun w => (hd _).trans (hg w),hs⟩

private def includePoint : C(interiorDisk,disk) :=
  ⟨fun z => ⟨z.val,Metric.ball_subset_closedBall z.property⟩,continuous_subtype_val.subtype_mk _⟩

private theorem coord_on_disk (loops : NoLoops ends) {d : C(surface ends S,OnePoint interiorDisk)}
    (hs : ∀ s r t, d (sheet ends S s r t) = a.value s r t)
    {g : C(disk,surface ends S)}
    (p : ∀ i r t, g (sector (plusSlot i) r t) = a.plus i r t)
    (q : ∀ i r t, g (sector (minusSlot i) r t) = a.minus i r t)
    (z : interiorDisk) : d (g (includePoint z)) = (z : OnePoint interiorDisk) := by
  have h (j : Fin 6) (r t : I) :
      d (g (sector j r t)) = collapse interiorDisk (PolygonSectors.point j r t) := by
    have slots : (∃ i, plusSlot i = j) ∨ (∃ i, minusSlot i = j) := by fin_cases j <;> decide
    rcases slots with ⟨i,rfl⟩|⟨i,rfl⟩
    · rw [p,plus,hs,value_plus,unitInterval.symm_symm,coord_point]
    · rw [q,minus,hs,value_minus _ loops,unitInterval.symm_symm,unitInterval.symm_symm,coord_point]
  obtain ⟨j,r,t,e⟩ := sector_surj (by decide : 0 < 6) (includePoint z)
  have ez : PolygonSectors.point j r t = z.val := congrArg Subtype.val e
  rw [← e,h,ez,collapse_inside]

private theorem sheet_in {g : C(disk,surface ends S)}
    (p : ∀ i r t, g (sector (plusSlot i) r t) = a.plus i r t)
    (q : ∀ i r t, g (sector (minusSlot i) r t) = a.minus i r t)
    (s : Side E) (r t : I) (h : a.value s r t ≠ ∞) :
    sheet ends S s r t ∈ range (g.comp includePoint) := by
  have mem (j : Fin 6) (d u : I) (lt : (d : ℝ) < 1) :
      g (sector j d u) ∈ range (g.comp includePoint) := by
    have hz : PolygonSectors.point j d u ∈ interiorDisk := by
      simpa [interiorDisk,Metric.mem_ball,norm_point] using lt
    exact ⟨⟨_,hz⟩,rfl⟩
  unfold value at h
  split at h
  · rename_i hv
    obtain ⟨i,rfl⟩ := a.covers s hv
    rw [index_dart] at h
    obtain ⟨d,u,lt,hr,ht⟩ := params _ _ _ h
    have m := mem (plusSlot i) d u lt
    rw [p,plus,hr,ht,unitInterval.symm_symm] at m
    exact m
  split at h
  · rename_i hv
    obtain ⟨i,e⟩ := a.covers _ hv
    rw [← e,index_dart] at h
    obtain ⟨d,u,lt,ht,hr⟩ := params _ _ _ h
    have m := mem (minusSlot i) d u lt
    rw [q,minus,hr,ht,unitInterval.symm_symm,unitInterval.symm_symm,e,rev_rev] at m
    exact m
  · exact (h rfl).elim

/-- A single chart contains the vertex and all three incident open edges. -/
theorem open_chart (loops : NoLoops ends) (corners : Corners ends S) (a : Star ends S v) :
    ∃ u : C(interiorDisk,surface ends S), IsOpenEmbedding u ∧
      embedGraph ends S (vtx ends v) ∈ range u ∧
      ∀ s t, start ends s = v → t ≠ 1 → embedGraph ends S (rim ends s t) ∈ range u := by
  let : LocallyCompactSpace interiorDisk := Metric.isOpen_ball.locallyCompactSpace
  obtain ⟨g,p,q⟩ := a.starMap
  obtain ⟨d,hv,hs⟩ := a.global_value loops corners
  let u := g.comp includePoint
  have comp : d ∘ u = (OnePoint.some : interiorDisk → OnePoint interiorDisk) :=
    funext (a.coord_on_disk loops hs p q)
  have emb : IsEmbedding (d ∘ u) := comp.symm ▸ OnePoint.isOpenEmbedding_coe.isEmbedding
  have inj := IsEmbedding.of_comp u.continuous d.continuous emb
  have holds (s : Side E) (t : I) (eq : start ends s = v) (ht : t ≠ 1) :
      embedGraph ends S (rim ends s t) ∈ range u := by
    obtain ⟨i,rfl⟩ := a.covers _ eq
    have lt := lt_of_le_of_ne t.property.2 (unitInterval.coe_ne_one.mpr ht)
    have hz : PolygonSectors.point (plusSlot i) t 1 ∈ interiorDisk := by
      simpa [interiorDisk,Metric.mem_ball,norm_point] using lt
    refine ⟨⟨_,hz⟩,?_⟩
    change g (sector (plusSlot i) t 1) = _
    rw [p]
    simp [plus,sheet_rim]
  have center_in : embedGraph ends S (vtx ends v) ∈ range u := by
    have h := holds _ 0 (a.begins 0) zero_ne_one
    rw [rim_start] at h
    have eq := a.begins 0
    unfold start at eq
    rw [eq] at h
    exact h
  refine ⟨u,⟨inj,?_⟩,center_in,holds⟩
  have eq : range u = {x | d x ≠ ∞} := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      change (d ∘ u) z ≠ ∞
      rw [comp]
      exact OnePoint.coe_ne_infty z
    intro h
    change d x ≠ ∞ at h
    have face (s : Side E) (r t : I) (hx : d (sheet ends S s r t) ≠ ∞) :
        sheet ends S s r t ∈ range u :=
      a.sheet_in p q s r t (by rw [← hs]; exact hx)
    rcases cases_surface ends S x with ⟨y,rfl⟩|⟨s,r,t,rfl⟩
    · rcases graph_cases ends y with ⟨w,rfl⟩|⟨e,t,rfl⟩
      · by_cases he : w = v
        · subst w
          exact center_in
        exact (h (by rw [hv,vertex,ite_eq_right he])).elim
      · change embedGraph ends S (rim ends (e,1) t) ∈ _
        rw [← sheet_rim]
        exact face _ _ _ (by rw [sheet_rim]; exact h)
    · exact face s r t h
  rw [eq]
  exact isOpen_ne_fun d.continuous continuous_const

end Star

/-- The face charts and vertex charts cover the whole quotient. -/
theorem local_disk (loops : NoLoops ends) (corners : Corners ends S)
    (pos : ∀ f, 0 < S.length f) (stars : ∀ v, Nonempty (Star ends S v))
    (x : surface ends S) :
    ∃ u : C(interiorDisk,surface ends S), IsOpenEmbedding u ∧ x ∈ range u := by
  have at_vertex (v : V) :
      ∃ u : C(interiorDisk,surface ends S), IsOpenEmbedding u ∧
        embedGraph ends S (vtx ends v) ∈ range u := by
    obtain ⟨u,h,hv,_⟩ := Star.open_chart loops corners (stars v).some
    exact ⟨u,h,hv⟩
  by_cases hx : x ∈ range (embedGraph ends S)
  · obtain ⟨y,rfl⟩ := hx
    rcases graph_cases ends y with ⟨v,rfl⟩|⟨e,t,rfl⟩
    · exact at_vertex v
    by_cases endpt : t = 1
    · rw [endpt,(seg_ends ends e).2]
      exact at_vertex _
    obtain ⟨u,h,_,he⟩ := Star.open_chart loops corners (stars (ends e 1)).some
    exact ⟨u,h,he (e,1) t rfl endpt⟩
  obtain ⟨u,emb,_,cover⟩ := open_disks ends S pos
  obtain ⟨f,h⟩ := (cover x).mp hx
  exact ⟨u f,emb f,h⟩

/-- The charted surface comes from the given quotient topology. -/
@[instance_reducible] def charted (loops : NoLoops ends) (corners : Corners ends S)
    (pos : ∀ f, 0 < S.length f) (stars : ∀ v, Nonempty (Star ends S v)) :
    ChartedSpace Plane (surface ends S) := by
  let e : Plane ≃ₜ interiorDisk :=
    Complex.orthonormalBasisOneI.repr.toHomeomorph.symm.trans Homeomorph.unitBall
  choose u emb cover using local_disk loops corners pos stars
  let w (x : surface ends S) : Plane → surface ends S := u x ∘ e
  let charts (x : surface ends S) :=
    (IsOpenEmbedding.toOpenPartialHomeomorph (w x) ((emb x).comp e.isOpenEmbedding)).symm
  refine ⟨range charts,charts,fun x => ?_,fun x => mem_range_self x⟩
  change x ∈ (IsOpenEmbedding.toOpenPartialHomeomorph (w x)
    ((emb x).comp e.isOpenEmbedding)).target
  rw [IsOpenEmbedding.toOpenPartialHomeomorph_target]
  obtain ⟨p,hp⟩ := cover x
  exact ⟨e.symm p,(congrArg (u x) (e.apply_symm_apply p)).trans hp⟩

end HomologicalSnark.Singular.OrientedPolygons.Fan
