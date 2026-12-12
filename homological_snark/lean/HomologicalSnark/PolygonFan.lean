import HomologicalSnark.GraphArcs
import HomologicalSnark.OrientedPolygons

/-! Radial coordinates on the triangles of a polygonal realization.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open CategoryTheory CategoryTheory.Limits Set Topology Convexity
open scoped unitInterval Simplicial
noncomputable section
namespace HomologicalSnark.Singular.OrientedPolygons.Fan
open Polygon

def line (t : I) : simplex 1 := ULift.up (StdSimplex.homeomorphI.symm t)

theorem line_surjective : Function.Surjective line := by
  rintro ⟨u⟩
  exact ⟨StdSimplex.homeomorphI u, congrArg ULift.up (StdSimplex.homeomorphI.symm_apply_apply u)⟩

private def coords (r t : I) : Fin 3 → ℝ :=
  ![1 - (r : ℝ), (r : ℝ) * (1 - t), (r : ℝ) * (t : ℝ)]

def triangle (r t : I) : simplex 2 :=
  ULift.up (show StdSimplex ℝ (Fin 3) from
    ⟨Finsupp.equivFunOnFinite.symm (coords r t),by
      intro i
      rw [Finsupp.equivFunOnFinite_symm_apply_apply]
      fin_cases i
      · exact sub_nonneg.mpr r.property.2
      · exact mul_nonneg r.property.1 (sub_nonneg.mpr t.property.2)
      · exact mul_nonneg r.property.1 t.property.1,by
      rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_three]
      simp [coords]
      ring⟩)

private theorem weights (r t : I) (i : Fin 3) :
    (triangle r t).down.weights i = coords r t i := rfl

theorem continuous_triangle : Continuous (fun p : I × I => triangle p.1 p.2) := by
  unfold triangle
  apply continuous_uliftUp.comp
  rw [(StdSimplex.isEmbedding_toFun_comp_weights _ _).continuous_iff]
  apply continuous_pi
  intro i
  change Continuous (fun p : I × I => coords p.1 p.2 i)
  fin_cases i <;> simp [coords] <;> fun_prop

theorem triangle_zero (t : I) : triangle 0 t = triangle 0 0 := by
  apply ULift.ext
  apply StdSimplex.ext
  ext i
  rw [weights,weights]
  fin_cases i <;> simp [coords]

theorem triangle_surjective (z : simplex 2) : ∃ r t, triangle r t = z := by
  let a := z.down.weights
  have nn (i : Fin 3) : 0 ≤ a i := z.down.nonneg i
  have total : a 0 + a 1 + a 2 = 1 := by
    have h := z.down.total
    rwa [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_three] at h
  let r : I := ⟨a 1 + a 2,add_nonneg (nn 1) (nn 2),by linarith [nn 0]⟩
  have he : (r : ℝ) = a 1 + a 2 := rfl
  have tEx : ∃ t : I, (r : ℝ) * t = a 2 := by
    rcases r.property.1.eq_or_lt with h|h
    · exact ⟨0,by change _ * (0 : ℝ) = _; rw [mul_zero]; linarith [nn 1,nn 2]⟩
    · refine ⟨⟨a 2 / r,div_nonneg (nn 2) h.le,(div_le_one h).mpr (by linarith [nn 1])⟩,?_⟩
      exact mul_div_cancel₀ _ h.ne'
  obtain ⟨t,ht⟩ := tEx
  refine ⟨r,t,ULift.ext (StdSimplex.ext ?_)⟩
  ext i
  rw [weights]
  change coords r t i = a i
  fin_cases i <;> simp [coords] <;> linarith

private theorem line_coords (i : Fin 3) (t : I) (j : Fin 3) :
    (StdSimplex.map i.succAbove (line t).down).weights j =
      (if i.succAbove 0 = j then 1 - (t : ℝ) else 0) +
      (if i.succAbove 1 = j then (t : ℝ) else 0) := by
  change (StdSimplex.map i.succAbove (StdSimplex.equivIcc.symm t)).weights j = _
  simp [StdSimplex.equivIcc_symm_apply,StdSimplex.weights_duple,Finsupp.single_apply]
  split <;> simp

theorem face_zero (t : I) :
    SimplexCategory.toTop.map (SimplexCategory.δ 0) (line t) = triangle 1 t := by
  apply ULift.ext
  apply StdSimplex.ext
  ext j
  change (StdSimplex.map (0 : Fin 3).succAbove (line t).down).weights j = _
  rw [line_coords,weights]
  fin_cases j <;> simp [coords,Fin.succAbove]

theorem face_one (r : I) :
    SimplexCategory.toTop.map (SimplexCategory.δ 1) (line r) = triangle r 1 := by
  apply ULift.ext
  apply StdSimplex.ext
  ext j
  change (StdSimplex.map (1 : Fin 3).succAbove (line r).down).weights j = _
  rw [line_coords,weights]
  fin_cases j <;> simp [coords,Fin.succAbove]

theorem face_two (r : I) :
    SimplexCategory.toTop.map (SimplexCategory.δ 2) (line r) = triangle r 0 := by
  apply ULift.ext
  apply StdSimplex.ext
  ext j
  change (StdSimplex.map (2 : Fin 3).succAbove (line r).down).weights j = _
  rw [line_coords,weights]
  fin_cases j <;> simp [coords,Fin.succAbove]

private theorem triangle_desc {Y : TopCat.{0}} (f : I → I → Y)
    (cont : Continuous (fun p : I × I => f p.1 p.2))
    (center : ∀ t, f 0 t = f 0 0) :
    ∃ g : simplex 2 ⟶ Y, ∀ r t, g (triangle r t) = f r t := by
  let : T2Space (simplex 2) := inferInstanceAs (T2Space (ULift (StdSimplex ℝ (Fin 3))))
  let p : C(I × I,simplex 2) := ⟨fun z => triangle z.1 z.2,continuous_triangle⟩
  have q : IsQuotientMap p := p.continuous.isClosedMap.isQuotientMap p.continuous fun z => by
    obtain ⟨r,t,h⟩ := triangle_surjective z
    exact ⟨(r,t),h⟩
  let h : C(I × I,Y) := ⟨fun z => f z.1 z.2,cont⟩
  have fac : Function.FactorsThrough h p := by
    rintro ⟨r,t⟩ ⟨s,u⟩ eq
    change f r t = f s u
    change triangle r t = triangle s u at eq
    have e (i : Fin 3) : coords r t i = coords s u i := by rw [← weights,← weights,eq]
    have rs : r = s := Subtype.ext (sub_right_injective (e 0))
    subst s
    by_cases hr : r = 0
    · subst r
      rw [center,center u]
    have tu : t = u := Subtype.ext (mul_left_cancel₀ (unitInterval.coe_ne_zero.mpr hr) (e 2))
    rw [tu]
  exact ⟨TopCat.ofHom (q.lift h fac), fun r t => ContinuousMap.congr_fun (q.lift_comp h fac) (r,t)⟩

variable {V E F : Type} (ends : E → Fin 2 → V) (S : SideLists E F)

abbrev surface := space (interval ends) (successor S) forward
abbrev embedGraph := graphMap (interval ends) (successor S) forward

def directed (s : Side E) (t : I) := if forward s then t else σ t

theorem continuous_directed (s : Side E) : Continuous (directed s) := by
  unfold directed
  split
  · exact continuous_id
  · exact unitInterval.continuous_symm

@[simp] theorem directed_twice (s : Side E) (t : I) : directed s (directed s t) = t := by
  unfold directed
  split <;> simp

def rim (s : Side E) (t : I) : graphSpace ends := seg ends s.1 (directed s t)

theorem rim_start (s : Side E) : rim ends s 0 = vtx ends (ends s.1 s.2) := by
  obtain ⟨e,i⟩ := s
  fin_cases i
  · simpa [rim,directed,forward] using (seg_ends ends e).2
  · simpa [rim,directed,forward] using (seg_ends ends e).1

def Corners : Prop :=
  ∀ s, ends (successor S s).1 (successor S s).2 = ends s.1 (1 - s.2)

theorem rim_next (corners : Corners ends S) (s : Side E) :
    rim ends s 1 = rim ends (successor S s) 0 := by
  rw [rim_start,corners]
  obtain ⟨e,i⟩ := s
  fin_cases i
  · simpa [rim,directed,forward] using (seg_ends ends e).1
  · simpa [rim,directed,forward] using (seg_ends ends e).2

def sheet (s : Side E) (r t : I) : surface ends S :=
  inclusion (interval ends) (successor S) forward (triangular s) (triangle r (directed s t))

theorem continuous_sheet (s : Side E) :
    Continuous (fun p : I × I => sheet ends S s p.1 p.2) :=
  (inclusion (interval ends) (successor S) forward (triangular s)).hom.continuous.comp
    (continuous_triangle.comp (continuous_fst.prodMk ((continuous_directed s).comp continuous_snd)))

theorem sheet_center (s : Side E) (t : I) : sheet ends S s 0 t = sheet ends S s 0 0 := by
  unfold sheet
  rw [triangle_zero,triangle_zero (directed s 0)]

theorem sheet_rim (s : Side E) (t : I) :
    sheet ends S s 1 t = embedGraph ends S (rim ends s t) := by
  have h := (glued (interval ends) (successor S) forward s 0).trans (ite_eq_left rfl)
  unfold sheet
  rw [← face_zero]
  exact ConcreteCategory.congr_hom h (line (directed s t))

private def radius (s : Side E) (r : I) : surface ends S :=
  inclusion (interval ends) (successor S) forward (radial s) (line r)

private theorem sheet_endpoint (s : Side E) (r : I) :
    sheet ends S s r 0 = radius ends S s r ∧
    sheet ends S s r 1 = radius ends S (successor S s) r := by
  have eq (i : Fin 3) (hi : i ≠ 0) :=
    ConcreteCategory.congr_hom ((glued (interval ends) (successor S) forward s i).trans
      (ite_eq_right hi)) (line r)
  have one := eq 1 (by decide)
  have two := eq 2 (by decide)
  change inclusion _ _ _ (triangular s)
    (SimplexCategory.toTop.map (SimplexCategory.δ 1) (line r)) =
    radius ends S (radiusIndex (successor S) forward s 1) r at one
  change inclusion _ _ _ (triangular s)
    (SimplexCategory.toTop.map (SimplexCategory.δ 2) (line r)) =
    radius ends S (radiusIndex (successor S) forward s 2) r at two
  rw [face_one] at one
  rw [face_two] at two
  cases h : forward s <;> simp [sheet,directed,h,radiusIndex] at one two ⊢
  · exact ⟨one,two⟩
  · exact ⟨two,one⟩

theorem sheet_next (s : Side E) (r : I) :
    sheet ends S s r 1 = sheet ends S (successor S s) r 0 :=
  (sheet_endpoint ends S s r).2.trans (sheet_endpoint ends S (successor S s) r).1.symm

theorem cases_surface (x : surface ends S) :
    (∃ y, embedGraph ends S y = x) ∨ ∃ s r t, sheet ends S s r t = x := by
  let D := piece (E := E) (graphSpace ends)
  let proj := coequalizer.π (fromTriangle E (graphSpace ends))
    (ontoSkeleton (interval ends) (successor S) forward)
  obtain ⟨z,rfl⟩ := (TopCat.epi_iff_surjective proj).mp inferInstance x
  obtain ⟨⟨i,y⟩,rfl⟩ := (TopCat.homeoOfIso (TopCat.sigmaIsoSigma D)).symm.surjective z
  have hi : (TopCat.homeoOfIso (TopCat.sigmaIsoSigma D)).symm ⟨i,y⟩ = Sigma.ι D i y :=
    TopCat.sigmaIsoSigma_inv_apply D i y
  rw [hi]
  rcases i with _ | s | s
  · exact Or.inl ⟨y,rfl⟩
  · right
    obtain ⟨r,rfl⟩ := line_surjective y
    exact ⟨s,r,0,(sheet_endpoint ends S s r).1⟩
  · right
    obtain ⟨r,t,rfl⟩ := triangle_surjective y
    exact ⟨s,r,directed s t,by unfold sheet; rw [directed_twice]; rfl⟩

private theorem desc_eval {Y : TopCat.{0}} (g : graphSpace ends ⟶ Y)
    (r : Side E → (simplex 1 ⟶ Y)) (t : Side E → (simplex 2 ⟶ Y)) (glue)
    (s : Side E) :
    inclusion (interval ends) (successor S) forward (triangular s) ≫
      Polygon.desc (interval ends) (successor S) forward g r t glue = t s := by
  let maps : ∀ j : Piece E, piece (graphSpace ends) j ⟶ Y :=
    fun j => j.rec (fun _ => g) (Sum.rec r t)
  have fac := (show coequalizer.π (fromTriangle E (graphSpace ends))
      (ontoSkeleton (interval ends) (successor S) forward) ≫
      Polygon.desc (interval ends) (successor S) forward g r t glue =
      Sigma.desc maps from coequalizer.π_desc ..)
  exact (Category.assoc ..).trans <|
    (congrArg (Sigma.ι (piece (graphSpace ends)) (triangular s) ≫ ·) fac).trans
      (Sigma.ι_comp_desc maps (triangular s))

/-- To give a continuous map on the realization, give compatible maps on the
graph, on each sector, and across the radial seams. -/
theorem descend {Y : Type} [TopologicalSpace Y] (g : C(graphSpace ends,Y))
    (p : Side E → I → I → Y)
    (cont : ∀ s, Continuous fun q : I × I => p s q.1 q.2)
    (center : ∀ s t, p s 0 t = p s 0 0)
    (seam : ∀ s r, p s r 1 = p (successor S s) r 0)
    (edge : ∀ s t, p s 1 t = g (rim ends s t)) :
    ∃ f : C(surface ends S,Y),
      (∀ x, f (embedGraph ends S x) = g x) ∧
      ∀ s r t, f (sheet ends S s r t) = p s r t := by
  let R (s : Side E) : simplex 1 ⟶ TopCat.of Y :=
    TopCat.ofHom (⟨fun z => p s (StdSimplex.homeomorphI z.down) 0,
      (cont s).comp ((StdSimplex.homeomorphI.continuous.comp continuous_uliftDown).prodMk
        continuous_const)⟩ : C(simplex 1,Y))
  have r_eq (s : Side E) (r : I) : R s (line r) = p s r 0 := by
    change p s (StdSimplex.homeomorphI (StdSimplex.homeomorphI.symm r)) 0 = _
    rw [Homeomorph.apply_symm_apply]
  choose T hT using fun s => triangle_desc (Y := TopCat.of Y)
    (fun r t => p s r (directed s t))
    ((cont s).comp (continuous_fst.prodMk ((continuous_directed s).comp continuous_snd)))
    (fun t => (center s _).trans (center s _).symm)
  let G : graphSpace ends ⟶ TopCat.of Y := TopCat.ofHom g
  have glue (s : Side E) (i : Fin 3) :
      SimplexCategory.toTop.map (SimplexCategory.δ i) ≫ T s =
      if i = 0 then (interval ends s.1).down ≫ G
      else R (radiusIndex (successor S) forward s i) := by
    apply TopCat.ext
    intro x
    obtain ⟨r,rfl⟩ := line_surjective x
    fin_cases i
    · change T s (SimplexCategory.toTop.map (SimplexCategory.δ 0) (line r)) =
        g (seg ends s.1 r)
      rw [face_zero,hT,edge,rim,directed_twice]
    · change T s (SimplexCategory.toTop.map (SimplexCategory.δ 1) (line r)) =
        R (radiusIndex (successor S) forward s 1) (line r)
      rw [face_one,hT,r_eq]
      cases h : forward s <;> simp [directed,radiusIndex,h,seam]
    · change T s (SimplexCategory.toTop.map (SimplexCategory.δ 2) (line r)) =
        R (radiusIndex (successor S) forward s 2) (line r)
      rw [face_two,hT,r_eq]
      cases h : forward s <;> simp [directed,radiusIndex,h,seam]
  let f := Polygon.desc (interval ends) (successor S) forward G R T glue
  refine ⟨f.hom,fun x => ?_,fun s r t => ?_⟩
  · exact ConcreteCategory.congr_hom (graphMap_desc _ _ _ G R T glue) x
  · have eq := ConcreteCategory.congr_hom (desc_eval ends S G R T glue s)
      (triangle r (directed s t))
    exact eq.trans ((hT s r _).trans (by rw [directed_twice]))

/-- Continuous scalar functions on the graph extend radially. -/
theorem extend_scalar (corners : Corners ends S) (g : C(graphSpace ends,ℝ)) :
    ∃ f : C(surface ends S,ℝ), ∀ x, f (embedGraph ends S x) = g x := by
  have h (s : Side E) : Continuous (rim ends s) :=
    (seg ends s.1).continuous.comp (continuous_directed s)
  obtain ⟨f,fg,_⟩ := descend ends S g (fun s r t => (r : ℝ) * g (rim ends s t))
    (fun s => (continuous_subtype_val.comp continuous_fst).mul
      (g.continuous.comp ((h s).comp continuous_snd)))
    (fun s t => by simp)
    (fun s r => by rw [rim_next ends S corners]) (fun s t => by simp)
  exact ⟨f,fg⟩

end HomologicalSnark.Singular.OrientedPolygons.Fan
