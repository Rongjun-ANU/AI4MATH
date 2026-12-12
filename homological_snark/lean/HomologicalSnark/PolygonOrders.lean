import HomologicalSnark.PolygonEmbedding
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected

/-! A fixed outgoing half-edge in the local turn would split a punctured
neighbourhood of its vertex. This rules it out for a surface.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open CategoryTheory Set Topology Filter
open scoped unitInterval Classical
noncomputable section
namespace HomologicalSnark.Singular.OrientedPolygons.Fan
open EmbeddingFaces

theorem small_puncture {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]
    (x : M) {U : Set M} (hu : U ∈ 𝓝 x) :
    ∃ B ∈ 𝓝 x, B ⊆ U ∧ IsPreconnected (B \ {x}) := by
  let φ := chartAt Plane x
  have src : x ∈ φ.source := mem_chart_source Plane x
  let W := φ.target ∩ φ.symm ⁻¹' U
  have hw : W ∈ 𝓝 (φ x) := inter_mem (φ.open_target.mem_nhds (φ.map_source src))
    ((φ.continuousAt_symm (φ.map_source src)).preimage_mem_nhds
      (by rw [φ.left_inv src]; exact hu))
  obtain ⟨ε,hε,sub⟩ := Metric.mem_nhds_iff.mp hw
  let ψ := OpenPartialHomeomorph.univBall (φ x) ε
  have pt : ψ.target = Metric.ball (φ x) ε := OpenPartialHomeomorph.univBall_target _ hε
  have ps (z : Plane) : z ∈ ψ.source := by simp [ψ]
  let f (z : Plane) := φ.symm (ψ z)
  have inW (z : Plane) : ψ z ∈ W := sub (pt ▸ ψ.map_source (ps z))
  have cont : Continuous f :=
    φ.continuousOn_symm.comp_continuous (OpenPartialHomeomorph.continuous_univBall _ _)
      fun z => (inW z).1
  have zero : f 0 = x := by simp [f,ψ,OpenPartialHomeomorph.univBall_apply_zero,φ.left_inv src]
  have one : Function.Injective f := fun a b e =>
    ψ.injOn (ps a) (ps b) (φ.symm.injOn (inW a).1 (inW b).1 e)
  have near : range f ∈ 𝓝 x := by
    apply mem_of_superset (inter_mem (φ.open_source.mem_nhds src)
      ((φ.continuousAt src).preimage_mem_nhds (Metric.ball_mem_nhds (φ x) hε)))
    rintro y ⟨hy,inside⟩
    have ty : φ y ∈ ψ.target := pt.symm ▸ inside
    exact ⟨ψ.symm (φ y),by unfold f; rw [ψ.right_inv ty,φ.left_inv hy]⟩
  refine ⟨_,near,range_subset_iff.mpr (fun z => (inW z).2),?_⟩
  have eq : range f \ {x} = f '' ({0}ᶜ : Set Plane) := by
    ext y
    constructor
    · rintro ⟨⟨z,rfl⟩,ne⟩
      exact ⟨z,fun e => ne (show f z = x from (congrArg f e).trans zero),rfl⟩
    · rintro ⟨z,ne,rfl⟩
      exact ⟨mem_range_self _,fun e => ne (one ((show f z = x from e).trans zero.symm))⟩
  rw [eq]
  exact (isPathConnected_compl_singleton_of_one_lt_rank
    (Module.one_lt_rank_of_one_lt_finrank (by simp [Plane])) (0 : Plane)).isConnected.isPreconnected.image
      _ cont.continuousOn

variable {V E F : Type} (ends : E → Fin 2 → V) (S : SideLists E F)

def peak (v : V) (e : E) (t : I) : ℝ :=
  if ends e 0 = v then t else if ends e 1 = v then 1 - (t : ℝ) else 0

theorem peak_cont (v : V) (e : E) : Continuous (peak ends v e) := by
  unfold peak
  by_cases a : ends e 0 = v <;> by_cases b : ends e 1 = v <;> simp [a,b] <;> fun_prop

theorem peaks (loops : ∀ e, ends e 0 ≠ ends e 1) (v : V) :
    ∃ g : C(graphSpace ends,ℝ), (∀ a, g (vtx ends a) = if a = v then 1 else 0) ∧
      (∀ e t, g (seg ends e t) = peak ends v e t) ∧
      (∀ y, g y ≤ 1) ∧ ∀ y, g y = 1 → y = vtx ends v := by
  obtain ⟨g,hg,ag⟩ := interpolate ends (fun a => if a = v then 1 else 0)
    (peak ends v) (peak_cont ends v) (by
      intro e
      have := loops e
      simp [peak]
      grind) (by intro e; simp [peak])
  refine ⟨g,hg,ag,?_,?_⟩
  · intro y
    rcases graph_cases ends y with ⟨a,rfl⟩|⟨e,t,rfl⟩
    · rw [hg]; split <;> simp
    rw [ag]
    have := t.property
    unfold peak
    split_ifs <;> linarith [t.property.1,t.property.2]
  · intro y
    rcases graph_parts ends y with ⟨a,rfl⟩|⟨e,t,a,b,rfl⟩
    · simp only [hg]
      split_ifs with h
      · exact fun _ => h ▸ rfl
      · simp
    rw [ag]
    have ta : (t : ℝ) ≠ 0 := unitInterval.coe_ne_zero.mpr a
    have tb : (t : ℝ) ≠ 1 := fun h => b (Subtype.ext h)
    unfold peak
    split_ifs <;> intro h
    · exact (tb h).elim
    · exact (ta (by linarith)).elim
    · norm_num at h

/-- A scalar function which has a strict peak at the chosen vertex. -/
theorem weight (loops : ∀ e, ends e 0 ≠ ends e 1) (corners : Corners ends S) (v : V) :
    ∃ w : C(surface ends S,ℝ),
      (∀ a, w (embedGraph ends S (vtx ends a)) = if a = v then 1 else 0) ∧
      (∀ e t, w (embedGraph ends S (seg ends e t)) = peak ends v e t) ∧
      (∀ s r t, w (sheet ends S s r t) = (r : ℝ) * w (embedGraph ends S (rim ends s t))) ∧
      ∀ y, w y = 1 → y = embedGraph ends S (vtx ends v) := by
  obtain ⟨g,hg,ag,le,one⟩ := peaks ends loops v
  have h (s : E × Fin 2) : Continuous (rim ends s) :=
    (seg ends s.1).continuous.comp (continuous_directed s)
  obtain ⟨w,wg,ws⟩ := descend ends S g (fun s r t => (r : ℝ) * g (rim ends s t))
    (fun s => (continuous_subtype_val.comp continuous_fst).mul
      (g.continuous.comp ((h s).comp continuous_snd)))
    (fun s t => by simp)
    (fun s r => by rw [rim_next ends S corners]) (fun s t => by simp)
  refine ⟨w,fun a => (wg _).trans (hg a),fun e t => (wg _).trans (ag e t),
    fun s r t => by rw [ws,wg],?_⟩
  intro y
  rcases cases_surface ends S y with ⟨z,rfl⟩|⟨s,r,t,rfl⟩
  · rw [wg]
    exact fun eq => congrArg _ (one z eq)
  rw [ws]
  intro eq
  have hr : r = 1 := by
    have a := mul_le_mul_of_nonneg_left (le (rim ends s t)) r.property.1
    exact Subtype.ext (show (r : ℝ) = 1 by linarith [r.property.2])
  subst r
  rw [sheet_rim]
  exact congrArg _ (one _ (by simpa using eq))

def colour (a e : E) : ℝ := if e = a then 1 else -1

def value (a e : E) (x : ℝ) := colour a e * x * (1-x)

theorem end_unique (loops : ∀ e, ends e 0 ≠ ends e 1) {s t : E × Fin 2}
    (he : s.1 = t.1) (hv : ends s.1 s.2 = ends t.1 t.2) : s = t := by
  rcases s with ⟨i,b⟩
  rcases t with ⟨j,c⟩
  change i = j at he
  subst j
  fin_cases b <;> fin_cases c
  · rfl
  · exact (loops i hv).elim
  · exact (loops i hv.symm).elim
  · rfl

abbrev opposite (a : E × Fin 2) := (a.1,1-a.2)

theorem seam_sign (loops : ∀ e, ends e 0 ≠ ends e 1) (corners : Corners ends S)
    {a : E × Fin 2} (bad : successor S (opposite a) = a) (s : E × Fin 2)
    (v : ends (successor S s).1 (successor S s).2 = ends a.1 a.2) :
    colour a.1 s.1 = colour a.1 (successor S s).1 := by
  have link : s.1 = a.1 ↔ (successor S s).1 = a.1 := by
    constructor
    · intro e
      have h : opposite s = a := end_unique ends loops e ((corners s).symm.trans v)
      have inv : opposite (opposite s) = s := by simp [opposite]
      have eq : s = opposite a := inv.symm.trans (congrArg opposite h)
      rw [eq,bad]
    · intro e
      have h := end_unique ends loops e v
      have eq : s = opposite a := (successor S).injective (h.trans bad.symm)
      rw [eq]
  simp only [colour,link]

theorem split_sign (loops : ∀ e, ends e 0 ≠ ends e 1) (corners : Corners ends S)
    {a : E × Fin 2} (bad : successor S (opposite a) = a) :
    ∃ w h : C(surface ends S,ℝ),
      let x := embedGraph ends S (vtx ends (ends a.1 a.2))
      w x = 1 ∧ (∀ y, 0 < w y → y ≠ x → h y ≠ 0) ∧
      ∀ e t, h (embedGraph ends S (seg ends e t)) = value a.1 e (peak ends (ends a.1 a.2) e t) := by
  let v := ends a.1 a.2
  obtain ⟨w,wv,we,ws,one⟩ := weight ends S loops corners v
  have nz (e x) (pos : 0 < x) (ne : x ≠ 1) : value a.1 e x ≠ 0 := by
    have h : colour a.1 e ≠ 0 := by unfold colour; split <;> norm_num
    exact mul_ne_zero (mul_ne_zero h pos.ne') (sub_ne_zero.mpr ne.symm)
  let p (e) (t : I) := value a.1 e (w (embedGraph ends S (seg ends e t)))
  obtain ⟨g,gv,ge⟩ := interpolate ends (fun _ => 0) p
    (by intro e; unfold p value; fun_prop)
    (by intro e; simp only [p,(seg_ends ends e).1,wv,value]; split <;> simp)
    (by intro e; simp only [p,(seg_ends ends e).2,wv,value]; split <;> simp)
  let u (s : E × Fin 2) (r t : I) := value a.1 s.1 (w (sheet ends S s r t))
  have seam (s) (r) : u s r 1 = u (successor S s) r 0 := by
    unfold u value
    rw [sheet_next]
    by_cases hc : ends (successor S s).1 (successor S s).2 = v
    · rw [seam_sign ends S loops corners bad s hc]
    · simp [ws,rim_start,wv,hc]
  obtain ⟨h,hg,hs⟩ := descend ends S g u
    (by intro s; unfold u value; have c := continuous_sheet ends S s; fun_prop)
    (by intro s t; unfold u; rw [sheet_center]) seam
    (by intro s t; unfold u; rw [sheet_rim,rim,ge])
  refine ⟨w,h,by simp [wv,v],?_,fun e t => by rw [hg,ge]; unfold p; rw [we]⟩
  intro y pos ne
  have h1 : w y ≠ 1 := mt (one y) ne
  rcases cases_surface ends S y with ⟨z,rfl⟩|⟨s,r,t,rfl⟩
  · rcases graph_cases ends z with ⟨b,rfl⟩|⟨e,t,rfl⟩
    · rw [wv] at pos h1
      by_cases e : b = v
      · simp [e] at h1
      · simp [e] at pos
    rw [hg,ge]
    exact nz _ _ pos h1
  rw [hs]
  exact nz _ _ pos h1

theorem near_vertex {v : V} {b : E × Fin 2} (hb : ends b.1 b.2 = v)
    {B : Set (surface ends S)} (near : B ∈ 𝓝 (embedGraph ends S (vtx ends v))) :
    ∃ t : I, embedGraph ends S (seg ends b.1 t) ∈ B ∧ 0 < peak ends v b.1 t ∧
      peak ends v b.1 t < 1 := by
  let f (t : I) := embedGraph ends S (seg ends b.1 t)
  have cont : Continuous f := by unfold f; fun_prop
  have dense (t : I) : t ∈ closure (Ioo (0 : I) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact ⟨bot_le,le_top⟩
  have visit (u : I) (hu : f u = embedGraph ends S (vtx ends v)) :
      ∃ t : I, f t ∈ B ∧ t ∈ Ioo (0 : I) 1 := by
    exact mem_closure_iff_nhds.mp (dense u) (f ⁻¹' B)
      (cont.continuousAt.preimage_mem_nhds (hu.symm ▸ near))
  obtain ⟨t,inside,l,r⟩ : ∃ t : I, f t ∈ B ∧ t ∈ Ioo (0 : I) 1 := by
    rcases b with ⟨e,i⟩
    fin_cases i
    · exact visit 1 (by change ends e 0 = v at hb; simp only [f,(seg_ends ends e).2,hb])
    · exact visit 0 (by change ends e 1 = v at hb; simp only [f,(seg_ends ends e).1,hb])
  refine ⟨t,inside,?_⟩
  have hlo := unitInterval.coe_pos.mpr l
  have hhi := unitInterval.coe_lt_one.mpr r
  have hit : ends b.1 0 = v ∨ ends b.1 1 = v := by
    rcases b with ⟨e,i⟩
    fin_cases i
    · exact Or.inl hb
    · exact Or.inr hb
  unfold peak
  split
  · exact ⟨hlo,hhi⟩
  next miss =>
    rw [ite_eq_left (hit.resolve_left miss)]
    constructor <;> linarith

/-- A face cannot turn immediately back along its entering edge at a
vertex of degree at least two in a charted polygon quotient. -/
theorem no_return [ChartedSpace Plane (surface ends S)]
    (loops : ∀ e, ends e 0 ≠ ends e 1) (corners : Corners ends S)
    (a b : E × Fin 2) (hb : ends b.1 b.2 = ends a.1 a.2) (diff : b ≠ a) :
    successor S (opposite a) ≠ a := by
  intro bad
  let v := ends a.1 a.2
  let x := embedGraph ends S (vtx ends v)
  obtain ⟨w,h,wx,nz,hs⟩ := split_sign ends S loops corners bad
  have near : {y | 0 < w y} ∈ 𝓝 x :=
    w.continuous.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (show 0 < w x by rw [show w x = 1 from wx]; norm_num))
  obtain ⟨B,nearB,sub,conn⟩ := small_puncture x near
  have hx : h x = 0 := by
    unfold x v
    rcases a with ⟨e,i⟩
    fin_cases i
    · change h (embedGraph ends S (vtx ends (ends e 0))) = 0
      rw [← (seg_ends ends e).2,hs]
      simp [value,peak]
    · change h (embedGraph ends S (vtx ends (ends e 1))) = 0
      rw [← (seg_ends ends e).1,hs]
      simp [value,peak,loops]
  obtain ⟨r,ar,lo,hi⟩ := near_vertex ends S (b := a) rfl nearB
  obtain ⟨t,bt,lo',hi'⟩ := near_vertex ends S hb nearB
  have pos : 0 < h (embedGraph ends S (seg ends a.1 r)) := by
    rw [hs]
    simpa only [value,colour,ite_true,one_mul] using mul_pos lo (sub_pos.mpr hi)
  have neg : h (embedGraph ends S (seg ends b.1 t)) < 0 := by
    have e : b.1 ≠ a.1 := fun eq => diff (end_unique ends loops eq hb)
    rw [hs]
    simpa [value,colour,e] using mul_pos lo' (sub_pos.mpr hi')
  obtain ⟨y,hy,zero⟩ := conn.intermediate_value
    ⟨bt,fun e => neg.ne ((congrArg h (show _ = x from e)).trans hx)⟩
    ⟨ar,fun e => pos.ne' ((congrArg h (show _ = x from e)).trans hx)⟩
    h.continuous.continuousOn ⟨neg.le,pos.le⟩
  exact nz y (sub hy.1) hy.2 zero

end HomologicalSnark.Singular.OrientedPolygons.Fan
end
