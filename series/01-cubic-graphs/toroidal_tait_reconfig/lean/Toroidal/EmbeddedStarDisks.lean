import Toroidal.MatchingNeighborhoods
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.MetricSpace.ProperSpace

/-! Simultaneous coordinate disks in an arbitrary plane-charted Hausdorff
surface. A graph embedding isolates the three half-edges at every vertex.
The first boundary hits lie on the original parametrized edges. -/
namespace Toroidal.EmbeddedStarDisks
open Set Topology Filter Metric Cellular Cellular.Rotation SingularCurves TopologicalGraph
noncomputable section
abbrev Plane := ℝ × ℝ
private abbrev I := unitInterval

variable {S : Type} [TopologicalSpace S]

/-- The closed coordinate ball lies in the target, so the inverse chart is
an actual embedding on it. We use the product norm (the ball is a square). -/
structure ChartDisk (x : S) where
  chart : OpenPartialHomeomorph S Plane
  center_mem : x ∈ chart.source
  radius : ℝ
  positive : 0 < radius
  fits : closedBall (chart x) radius ⊆ chart.target

namespace ChartDisk
variable {x : S} (D : ChartDisk x)
def disk := D.chart.symm '' closedBall (D.chart x) D.radius
def inside := D.chart.symm '' ball (D.chart x) D.radius
theorem isOpen_inside : IsOpen D.inside :=
  (D.chart.symm.isOpen_image_iff_of_subset_source (ball_subset_closedBall.trans D.fits)).2 isOpen_ball
theorem compact_disk : IsCompact D.disk :=
  (isCompact_closedBall _ _).image_of_continuousOn (D.chart.symm.continuousOn.mono D.fits)

def coordinates : closedBall (D.chart x) D.radius ≃ₜ D.disk :=
  D.chart.symm.homeomorphOfImageSubsetSource D.fits rfl

theorem simply_connected : IsSimplyConnected D.disk := by
  let := (convex_closedBall (D.chart x) D.radius).contractibleSpace
    ⟨_, mem_closedBall_self D.positive.le⟩
  exact D.coordinates.symm.toHomotopyEquiv.simplyConnectedSpace
theorem inside_subset : D.inside ⊆ D.disk := image_mono ball_subset_closedBall
theorem center_inside : x ∈ D.inside :=
  ⟨D.chart x, mem_ball_self D.positive, D.chart.left_inv D.center_mem⟩

private theorem chart_mem {y : S} (hy : y ∈ D.disk) :
    D.chart y ∈ closedBall (D.chart x) D.radius ∧ y ∈ D.chart.source := by
  obtain ⟨z, hz, rfl⟩ := hy
  rw [D.chart.right_inv (D.fits hz)]
  exact ⟨hz, D.chart.map_target (D.fits hz)⟩

private theorem line_mem {y : S} (hy : y ∈ D.disk) (t : I) :
    Path.segment (D.chart x) (D.chart y) t ∈ closedBall (D.chart x) D.radius := by
  apply (convex_closedBall (D.chart x) D.radius).segment_subset
    (mem_closedBall_self D.positive.le) (D.chart_mem hy).1
  rw [← Path.range_segment]; exact mem_range_self t

/-- The actual radial spoke in this chart from the center to a disk point. -/
def spoke {y : S} (hy : y ∈ D.disk) : Path x y where
  toFun t := D.chart.symm (Path.segment (D.chart x) (D.chart y) t)
  continuous_toFun := D.chart.symm.continuousOn.comp_continuous (Path.segment _ _).continuous
    (fun t => D.fits (D.line_mem hy t))
  source' := by rw [Path.source, D.chart.left_inv D.center_mem]
  target' := by rw [Path.target, D.chart.left_inv (D.chart_mem hy).2]

theorem spoke_mem {y : S} (hy : y ∈ D.disk) (t : I) : D.spoke hy t ∈ D.disk :=
  ⟨_, D.line_mem hy t, rfl⟩

/-- A boundary point labels its own ray. Two different labels cannot meet
at positive parameter values, even on the same flat side of the square. -/
theorem spokes_separate {y z : S}
    (hy : y ∈ D.chart.symm '' sphere (D.chart x) D.radius)
    (hz : z ∈ D.chart.symm '' sphere (D.chart x) D.radius)
    {s t : I} (pos : 0 < s)
    (same : D.spoke (image_mono sphere_subset_closedBall hy) s =
      D.spoke (image_mono sphere_subset_closedBall hz) t) : y = z ∧ s = t := by
  have dist_to {w : S} (hw : w ∈ D.chart.symm '' sphere (D.chart x) D.radius) :
      ‖D.chart w - D.chart x‖ = D.radius := by
    obtain ⟨a, ha, rfl⟩ := hw
    rw [D.chart.right_inv (D.fits (sphere_subset_closedBall ha))]
    exact (dist_eq_norm a (D.chart x)) ▸ (mem_sphere.mp ha)
  have coords := congrArg D.chart same
  change D.chart (D.chart.symm _) = D.chart (D.chart.symm _) at coords
  rw [D.chart.right_inv (D.fits (D.line_mem (image_mono sphere_subset_closedBall hy) s)),
    D.chart.right_inv (D.fits (D.line_mem (image_mono sphere_subset_closedBall hz) t))] at coords
  simp only [Path.segment_apply, AffineMap.lineMap_apply_module', add_left_inj] at coords
  have lengths := congrArg (fun w : Plane => ‖w‖) coords
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg s.property.1, abs_of_nonneg t.property.1,
    dist_to hy, dist_to hz] at lengths
  have st : s = t := Subtype.ext (mul_right_cancel₀ D.positive.ne' lengths)
  subst t
  have hz' : (s : ℝ) ≠ 0 := (show (0 : ℝ) < s.val from pos).ne'
  have eq := (smul_right_injective Plane hz') coords
  exact ⟨D.chart.injOn (D.chart_mem (image_mono sphere_subset_closedBall hy)).2
    (D.chart_mem (image_mono sphere_subset_closedBall hz)).2 (sub_left_inj.mp eq), rfl⟩

/-- A straight spoke in the smaller disk represents the original path
relative to both endpoints whenever the path stays in the larger disk. -/
theorem homotopic_spoke (outer : ChartDisk x) (fit : D.disk ⊆ outer.disk) {y : S}
    (hy : y ∈ D.disk) (p : Path x y) (inside : ∀ t, p t ∈ outer.disk) :
    p.Homotopic (D.spoke hy) := by
  let a : outer.disk := ⟨x, outer.inside_subset outer.center_inside⟩
  let b : outer.disk := ⟨y, fit hy⟩
  let restrict (q : Path x y) (hq : ∀ t, q t ∈ outer.disk) : Path a b :=
    ⟨⟨fun t => ⟨q t, hq t⟩, q.continuous.subtype_mk _⟩, Subtype.ext q.source, Subtype.ext q.target⟩
  let := outer.simply_connected.simplyConnectedSpace
  exact (SimplyConnectedSpace.paths_homotopic (restrict p inside)
    (restrict (D.spoke hy) (fun t => fit (D.spoke_mem hy t)))).map
    (⟨Subtype.val, continuous_subtype_val⟩ : C(outer.disk,S))
theorem boundary_point {y : S} (hy : y ∈ D.disk) (outside : y ∉ D.inside) :
    y ∈ D.chart.symm '' sphere (D.chart x) D.radius := by
  obtain ⟨z, hz, rfl⟩ := hy
  exact ⟨z, le_antisymm hz (le_of_not_gt fun h => outside ⟨z, h, rfl⟩), rfl⟩
theorem of_boundary [T2Space S] {y : S} (hy : y ∈ frontier D.inside) :
    y ∈ D.chart.symm '' sphere (D.chart x) D.radius := by
  have mem := closure_minimal D.inside_subset D.compact_disk.isClosed hy.1
  exact D.boundary_point mem (fun h => hy.2 (D.isOpen_inside.interior_eq.symm ▸ h))
end ChartDisk

private theorem disk_in_open [ChartedSpace Plane S] {x : S} {U : Set S}
    (op : IsOpen U) (mem : x ∈ U) : ∃ D : ChartDisk x, D.disk ⊆ U := by
  let e := chartAt Plane x
  have hx : x ∈ e.source := mem_chart_source Plane x
  have n : e.target ∩ e.symm ⁻¹' U ∈ 𝓝 (e x) :=
    (e.isOpen_inter_preimage_symm op).mem_nhds ⟨e.map_source hx, by
      change e.symm (e x) ∈ U; rwa [e.left_inv hx]⟩
  obtain ⟨r, hr, incl⟩ := Metric.mem_nhds_iff.mp n
  have fit := (closedBall_subset_ball (x := e x) (half_lt_self hr)).trans incl
  exact ⟨⟨e, hx, r/2, half_pos hr, fun _ h => (fit h).1⟩, by
    rintro _ ⟨z, hz, rfl⟩; exact (fit hz).2⟩

/-- The first departure from an open set is on its frontier; the whole
strict prefix is inside. The cut is on the original path. -/
theorem first_exit (p : C(I,S)) {U : Set S} (op : IsOpen U) (start : p 0 ∈ U)
    {b : I} (out : p b ∉ U) :
    ∃ t, 0 < t ∧ t ≤ b ∧ p t ∈ frontier U ∧ ∀ u < t, p u ∈ U := by
  let A := p ⁻¹' Uᶜ
  obtain ⟨t, ht, least⟩ := ((op.isClosed_compl.preimage p.continuous).isCompact :
    IsCompact A).exists_isLeast ⟨b, out⟩
  have pos : 0 < t := lt_of_le_of_ne bot_le (fun h => ht (h ▸ start))
  have before : Iio t ⊆ p ⁻¹' U := fun u hu => by
    by_contra hn
    exact (least (show u ∈ A from hn)).not_gt hu
  have lim : t ∈ closure (Iio t) := by
    rw [closure_Iio' (show (Iio t).Nonempty from ⟨0, pos⟩)]; exact (le_refl t)
  have closed_pre : IsClosed (p ⁻¹' closure U) := isClosed_closure.preimage p.continuous
  have hit := closure_minimal (before.trans (preimage_mono subset_closure)) closed_pre lim
  exact ⟨t, pos, least out, ⟨hit, fun h => ht (interior_subset h)⟩, fun _ hu => before hu⟩

/-- The last contact before a later exterior point. The edge can oscillate
through the boundary infinitely often before this cut. -/
theorem last_exit [T2Space S] {x : S} (D : ChartDisk x) (p : C(I,S))
    (start : p 0 ∈ D.inside) {b : I} (outside : p b ∉ D.disk) :
    ∃ t, 0 < t ∧ t < b ∧ p t ∈ D.chart.symm '' sphere (D.chart x) D.radius ∧
      ∀ u, t < u → u ≤ b → p u ∉ D.disk := by
  let A := Iic b ∩ p ⁻¹' D.disk
  have closed : IsClosed A := isClosed_Iic.inter (D.compact_disk.isClosed.preimage p.continuous)
  obtain ⟨t, ht, greatest⟩ := closed.isCompact.exists_isGreatest
    ⟨0, (show (0 : I) ≤ b from bot_le), D.inside_subset start⟩
  have lt : t < b := lt_of_le_of_ne ht.1 (fun eq => outside (eq ▸ ht.2))
  have after : ∀ u, t < u → u ≤ b → p u ∉ D.disk := fun _ hu hb h => hu.not_ge (greatest ⟨hb,h⟩)
  have tail : Ioc t b ⊆ p ⁻¹' D.insideᶜ := fun u hu h => after u hu.1 hu.2 (D.inside_subset h)
  have boundary : p t ∉ D.inside := by
    apply closure_minimal tail (D.isOpen_inside.isClosed_compl.preimage p.continuous)
    rw [closure_Ioc lt.ne]; exact ⟨le_rfl, lt.le⟩
  exact ⟨t, lt_of_le_of_ne bot_le (fun eq => boundary (eq ▸ start)), lt,
    D.boundary_point ht.2 boundary, after⟩

variable {V E : Type} [Fintype V] [Fintype E] {M : Rotation V E} {X : TopCat.{0}}
variable (pt : V → X) (P : ∀ e : E, Path (pt (Drawing.graphEnds M e false)) (pt (Drawing.graphEnds M e true)))
local notation "ends" => Drawing.graphEnds M

private def excluded (v : V) (e : E) : Set I :=
  {t | (ends e false ≠ v ∨ (1:ℝ)/3 ≤ t.val) ∧ (ends e true ≠ v ∨ t.val ≤ (2:ℝ)/3)}

omit [Fintype V] [Fintype E] in
private theorem excluded_closed (v : V) (e : E) : IsClosed (excluded (M := M) v e) :=
  (isClosed_const.union (isClosed_le continuous_const continuous_subtype_val)).inter
    (isClosed_const.union (isClosed_le continuous_subtype_val continuous_const))

omit [Fintype V] [Fintype E] in
private theorem edge_vertex {e : E} {t : I} {v : V} (eq : edge ends e t = vertex ends v) :
    (t = 0 ∧ ends e false = v) ∨ (t = 1 ∧ ends e true = v) := by
  have h := Quotient.exact eq
  change (if t = 0 then Sum.inl (ends e false) else if t = 1 then Sum.inl (ends e true)
          else Sum.inr (e,t)) = Sum.inl v at h
  by_cases h₀ : t = 0 <;> by_cases h₁ : t = 1 <;> simp_all

/-- Each physical disk misses the nonincident edges and all but the
endpoint thirds of the incident edges. -/
theorem vertex_disks [T2Space X] [ChartedSpace Plane X]
    (emb : IsEmbedding (realize ends pt P)) :
    ∃ D : (v : V) → ChartDisk (pt v),
      Pairwise (fun v w => Disjoint (D v).disk (D w).disk) ∧
      ∀ (v : V) (e : E) (t : I), P e t ∈ (D v).disk →
        (ends e false = v ∧ t.val < 1/3) ∨ (ends e true = v ∧ 2/3 < t.val) := by
  classical
  have inject : Function.Injective pt := fun _ _ h => vertex_injective ends (emb.injective h)
  have sep : Pairwise fun v w => Disjoint (𝓝 (pt v)) (𝓝 (pt w)) :=
    fun _ _ ne => disjoint_nhds_nhds.mpr (inject.ne ne)
  obtain ⟨U, spec, apart⟩ := sep.exists_mem_filter_basis_of_disjoint (fun v => nhds_basis_opens (pt v))
  let bad (v : V) := ⋃ e, P e '' excluded (M := M) v e
  have closed (v) : IsClosed (bad v) := isClosed_iUnion_of_finite fun e =>
    ((excluded_closed v e).isCompact.image (P e).continuous).isClosed
  have misses (v) : pt v ∉ bad v := by
    intro h; obtain ⟨e,t,ht,eq⟩ := mem_iUnion.mp h
    have same : edge ends e t = vertex ends v := emb.injective eq
    rcases edge_vertex same with ⟨rfl,hv⟩|⟨rfl,hv⟩
    · have h := ht.1.resolve_left (not_not_intro hv); norm_num at h
    · have h := ht.2.resolve_left (not_not_intro hv); norm_num at h
  choose D fit using fun v => disk_in_open ((spec v).2.inter (closed v).isOpen_compl)
    (show pt v ∈ U v ∩ (bad v)ᶜ from ⟨(spec v).1, misses v⟩)
  refine ⟨D, fun v w ne => (apart ne).mono (fun y hy => (fit v hy).1) (fun y hy => (fit w hy).1), ?_⟩
  intro v e t ht
  have hn : t ∉ excluded (M := M) v e := fun h => (fit v ht).2 (mem_iUnion.mpr ⟨e,t,h,rfl⟩)
  by_cases h : ends e false = v ∧ t.val < 1/3
  · exact Or.inl h
  · right
    have first : ends e false ≠ v ∨ (1:ℝ)/3 ≤ t.val := by
      by_cases same : ends e false = v
      · exact Or.inr (le_of_not_gt fun lt => h ⟨same, lt⟩)
      · exact Or.inl same
    exact ⟨by_contra fun ne => hn ⟨first, Or.inl ne⟩,
      lt_of_not_ge fun le => hn ⟨first, Or.inr le⟩⟩

private def fromEnd (s : Bool) : C(I,I) :=
  if s then ⟨unitInterval.symm, unitInterval.continuous_symm⟩ else ContinuousMap.id I

/-- The original incident edge parametrized outwards from the vertex. -/
def germ (v : V) (d : Dir) : C(I,X) :=
  (P (M.edge (v,d))).toContinuousMap.comp (fromEnd (M.incidence (v,d)).2)

omit [Fintype V] [Fintype E] in
theorem germ_zero (v : V) (d : Dir) : germ pt P v d 0 = pt v := by
  have end_eq : ends (M.edge (v,d)) (M.incidence (v,d)).2 = v :=
    congrArg Prod.fst (M.incidence.symm_apply_apply (v,d))
  cases side : (M.incidence (v,d)).2 <;>
    simpa [germ, fromEnd, side] using (congrArg pt (side ▸ end_eq))

/-- The midpoint of the original edge parameter. -/
def half : I := ⟨1/2, by constructor <;> norm_num⟩

private theorem interior_parameter (s : Bool) {t : I} (pos : 0 < t) (small : t ≤ half) :
    fromEnd s t ≠ 0 ∧ fromEnd s t ≠ 1 := by
  have mid : half < (1 : I) := by change (1:ℝ)/2 < 1; norm_num
  cases s <;> simp [fromEnd, pos.ne', (small.trans_lt mid).ne]

/-- Simultaneous disks with three distinct first hits on their actual
boundaries. Every earlier point of that half-edge lies in the open disk. -/
theorem three_exits [T2Space X] [ChartedSpace Plane X] (c : Tait M)
    (emb : IsEmbedding (realize ends pt P)) :
    ∃ (D : (v : V) → ChartDisk (pt v)) (cut : V → Dir → I),
      Pairwise (fun v w => Disjoint (D v).disk (D w).disk) ∧
      (∀ v e t, P e t ∈ (D v).disk →
        (ends e false = v ∧ t.val < 1/3) ∨ (ends e true = v ∧ 2/3 < t.val)) ∧
      (∀ v d, 0 < cut v d ∧ cut v d ≤ half ∧
        germ pt P v d (cut v d) ∈ frontier (D v).inside ∧
        ∀ t < cut v d, germ pt P v d t ∈ (D v).inside) ∧
      ∀ v, Function.Injective (fun d => germ pt P v d (cut v d)) := by
  obtain ⟨D, disjoint, isolate⟩ := vertex_disks pt P emb
  have middle (v : V) (d : Dir) : germ pt P v d half ∉ (D v).inside := by
    have fixed (s : Bool) : fromEnd s half = half := by
      cases s <;> apply Subtype.ext <;> norm_num [fromEnd, half, unitInterval.symm]
    intro h
    change P (M.edge (v,d)) (fromEnd _ half) ∈ _ at h
    rw [fixed] at h
    rcases isolate v _ _ ((D v).inside_subset h) with h|h <;> norm_num [half] at h
  have start (v : V) (d : Dir) : germ pt P v d 0 ∈ (D v).inside := by
    rw [germ_zero]; exact (D v).center_inside
  choose cut spec using fun v d => first_exit (germ pt P v d) (D v).isOpen_inside
    (start v d) (middle v d)
  refine ⟨D, cut, disjoint, isolate, spec, ?_⟩
  intro v d f eq
  have interior (a : Dir) :
      let t := fromEnd (M.incidence (v,a)).2 (cut v a)
      t ≠ 0 ∧ t ≠ 1 := by
    exact interior_parameter _ (spec v a).1 (spec v a).2.1
  have equal : edge ends (M.edge (v,d)) (fromEnd (M.incidence (v,d)).2 (cut v d)) =
      edge ends (M.edge (v,f)) (fromEnd (M.incidence (v,f)).2 (cut v f)) := emb.injective eq
  have label := interior_edge_label ends (interior d).1 (interior d).2 equal
  exact (c.frame v).injective ((c.agrees v d).symm.trans ((congrArg c.color label).trans (c.agrees v f)))

/-- The part discarded at a last exit can leave the smaller disk several
times. It stays in a larger simply connected disk; the retained half-edge
misses the smaller closed disk all the way to the edge midpoint. -/
theorem nested_disks [T2Space X] [ChartedSpace Plane X] (c : Tait M)
    (emb : IsEmbedding (realize ends pt P)) :
    ∃ (outer inner : (v : V) → ChartDisk (pt v)) (cut : V → Dir → I),
      Pairwise (fun v w => Disjoint (outer v).disk (outer w).disk) ∧
      (∀ v, (inner v).disk ⊆ (outer v).inside) ∧
      (∀ v d, 0 < cut v d ∧ cut v d < half ∧
        germ pt P v d (cut v d) ∈ (inner v).chart.symm '' sphere ((inner v).chart (pt v)) (inner v).radius ∧
        (∀ u ≤ cut v d, germ pt P v d u ∈ (outer v).inside) ∧
        ∀ u, cut v d < u → u ≤ half → germ pt P v d u ∉ (inner v).disk) ∧
      ∀ v, Function.Injective (fun d => germ pt P v d (cut v d)) := by
  obtain ⟨outer, first, apart, _, spec, _⟩ := three_exits pt P c emb
  let bad (v : V) := ⋃ d : Dir, germ pt P v d '' Icc (first v d) half
  have closed (v) : IsClosed (bad v) := isClosed_iUnion_of_finite fun d =>
    (isCompact_Icc.image (germ pt P v d).continuous).isClosed
  have misses (v) : pt v ∉ bad v := by
    intro h; obtain ⟨d,t,ht,eq⟩ := mem_iUnion.mp h
    have inside := interior_parameter (M.incidence (v,d)).2 ((spec v d).1.trans_le ht.1) ht.2
    have same : edge ends (M.edge (v,d)) (fromEnd (M.incidence (v,d)).2 t) = vertex ends v :=
      emb.injective eq
    rcases edge_vertex same with ⟨zero,_⟩|⟨one,_⟩
    · exact inside.1 zero
    · exact inside.2 one
  choose inner fit using fun v => disk_in_open ((outer v).isOpen_inside.inter (closed v).isOpen_compl)
    (show pt v ∈ (outer v).inside ∩ (bad v)ᶜ from ⟨(outer v).center_inside, misses v⟩)
  have start (v d) : germ pt P v d 0 ∈ (inner v).inside := by rw [germ_zero]; exact (inner v).center_inside
  have middle (v d) : germ pt P v d half ∉ (inner v).disk := fun h =>
    (fit v h).2 (mem_iUnion.mpr ⟨d, half, ⟨(spec v d).2.1, le_rfl⟩, rfl⟩)
  choose cut hit using fun v d => last_exit (inner v) (germ pt P v d) (start v d) (middle v d)
  refine ⟨outer, inner, cut, apart, fun v _ h => (fit v h).1, ?_, ?_⟩
  · intro v d
    obtain ⟨pos, lt, boundary, tail⟩ := hit v d
    have in_disk : germ pt P v d (cut v d) ∈ (inner v).disk := image_mono sphere_subset_closedBall boundary
    have early : cut v d < first v d := lt_of_not_ge fun late =>
      (fit v in_disk).2 (mem_iUnion.mpr ⟨d, cut v d, ⟨late,lt.le⟩, rfl⟩)
    exact ⟨pos, lt, boundary, fun u hu => (spec v d).2.2.2 u (hu.trans_lt early), tail⟩
  · intro v d f eq
    have int := interior_parameter (M.incidence (v,d)).2 (hit v d).1 (hit v d).2.1.le
    have same : edge ends (M.edge (v,d)) (fromEnd (M.incidence (v,d)).2 (cut v d)) =
        edge ends (M.edge (v,f)) (fromEnd (M.incidence (v,f)).2 (cut v f)) := emb.injective eq
    have label := interior_edge_label ends int.1 int.2 same
    exact (c.frame v).injective ((c.agrees v d).symm.trans ((congrArg c.color label).trans (c.agrees v f)))

def germPrefix (v : V) (d : Dir) (cut : I) : Path (pt v) (germ pt P v d cut) where
  toFun t := germ pt P v d (Icc.convexComb 0 cut t)
  continuous_toFun := (germ pt P v d).continuous.comp (by fun_prop)
  source' := by rw [Icc.convexComb_zero, germ_zero]
  target' := by rw [Icc.convexComb_one]

/-- For an arbitrary embedding, all three arms can be replaced up to
fixed-endpoint homotopy by pairwise disjoint radial spokes away from their
common center. Each retained half-edge misses its own closed vertex disk. -/
theorem radial_germs [T2Space X] [ChartedSpace Plane X] (c : Tait M)
    (emb : IsEmbedding (realize ends pt P)) :
    ∃ (D : (v : V) → ChartDisk (pt v)) (cut : V → Dir → I)
      (boundary : ∀ v d, germ pt P v d (cut v d) ∈ (D v).chart.symm '' sphere ((D v).chart (pt v)) (D v).radius),
      Pairwise (fun v w => Disjoint (D v).disk (D w).disk) ∧
      (∀ v d, 0 < cut v d ∧ cut v d < half ∧
        (germPrefix pt P v d (cut v d)).Homotopic
          ((D v).spoke (image_mono sphere_subset_closedBall (boundary v d))) ∧
        ∀ u, cut v d < u → u ≤ half → germ pt P v d u ∉ (D v).disk) ∧
      ∀ v d f (s t : I), 0 < s →
        (D v).spoke (image_mono sphere_subset_closedBall (boundary v d)) s =
        (D v).spoke (image_mono sphere_subset_closedBall (boundary v f)) t → d = f ∧ s = t := by
  obtain ⟨outer, inner, cut, apart, fit, hits, unique⟩ := nested_disks pt P c emb
  have incl (v : V) : (inner v).disk ⊆ (outer v).disk := (fit v).trans (outer v).inside_subset
  refine ⟨inner, cut, fun v d => (hits v d).2.2.1, fun v w ne => (apart ne).mono (incl v) (incl w), ?_, ?_⟩
  · intro v d
    obtain ⟨pos, small, boundary, before, tail⟩ := hits v d
    refine ⟨pos, small, (inner v).homotopic_spoke (outer v) (incl v)
      (image_mono sphere_subset_closedBall boundary) (germPrefix pt P v d (cut v d)) ?_, tail⟩
    intro t
    exact (outer v).inside_subset (before _ (Icc.convexComb_le (show (0 : I) ≤ cut v d from bot_le) t))
  · intro v d f s t pos eq
    obtain ⟨same, time⟩ := (inner v).spokes_separate (hits v d).2.2.1 (hits v f).2.2.1 pos eq
    exact ⟨unique v same, time⟩

end
end Toroidal.EmbeddedStarDisks
