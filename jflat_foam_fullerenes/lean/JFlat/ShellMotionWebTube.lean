/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellMotionWebCollar

/-! Shrinking an ambient tubular chart at a cut. A continuous
thickness on the plane keeps a closed inner collar within the
chart, disjoint from the dots and away from the opposite face. -/

namespace JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene
noncomputable section
open Set Topology Filter
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space Plane xy atLevel)
open scoped Classical

namespace Straighten
variable {b : Bool} {x : Space} {S : Set Space} {L : Set Plane}

variable {a : Scene} {G : WebEnd}

/-- An ambient chart at a cut plane. The plane is identified
pointwise in the product coordinates. The domain may have arbitrarily
small thickness. Either choice of transverse direction is allowed. -/
structure Tubular (b : Bool) (a : Scene) (G : WebEnd) where
  e : OpenPartialHomeomorph Space Space
  domain : ∀ x, depth b x = 0 → x ∈ e.source
  fixed : ∀ x, depth b x = 0 → e x = x
  body : ∀ x ∈ e.source, e x ∈ slab → (e x ∈ a.body ↔ xy x ∈ G.1)
  seam : ∀ x ∈ e.source, e x ∈ slab → (e x ∈ a.seam ↔ xy x ∈ G.2)

/-- Restrict a change of coordinates to an open subset of its domain. -/
def reframe (e : OpenPartialHomeomorph Space Space) (f : Space ≃ₜ Space)
    (U : Set Space) (u : IsOpen U) (m : MapsTo f U e.source) :
    OpenPartialHomeomorph Space Space where
  toFun := e ∘ f
  invFun := f.symm ∘ e.symm
  source := U
  target := e '' (f '' U)
  map_source' _ h := mem_image_of_mem _ (mem_image_of_mem _ h)
  map_target' := by
    rintro _ ⟨_,⟨x,h,rfl⟩,rfl⟩
    simp [e.left_inv (m h),h]
  left_inv' x h := by simp [e.left_inv (m h)]
  right_inv' := by
    rintro _ ⟨_,⟨x,h,rfl⟩,rfl⟩
    simp [e.left_inv (m h)]
  continuousOn_toFun := e.continuousOn.comp f.continuous.continuousOn m
  continuousOn_invFun := f.symm.continuous.comp_continuousOn (e.symm.continuousOn.mono (by
    rintro _ ⟨_,⟨x,h,rfl⟩,rfl⟩
    exact e.map_source (m h)))
  open_source := u
  open_target := e.isOpen_image_of_subset_source (f.isOpenMap _ u) (image_subset_iff.mpr m)

def strip (b : Bool) := {x | |depth b x| < 2}

theorem strip_open (b : Bool) : IsOpen (strip b) :=
  isOpen_lt (depth_cont b).abs continuous_const

theorem strip_mem (b : Bool) : slab ⊆ strip b := by
  intro x m
  have h := (between b x).mp m
  change |depth b x| < 2
  rw [abs_of_nonneg h.1]
  linarith [h.2]

theorem point_distance (b : Bool) (x : Space) (s t : ℝ) :
    dist (point b x s) (point b x t) = |s-t| := by
  cases b <;> simp [point,atLevel,Prod.dist_eq,Real.dist_eq,abs_nonneg]
  rw [show 1 - s + t - 1 = -(s-t) by ring,abs_neg]

theorem point_zero (b : Bool) (x : Space) (s : ℝ) :
    point b (point b x s) 0 = point b x 0 := rfl

namespace Tubular
variable (T : Tubular b a G)

def good := T.e.source ∩ {x | |depth b x| < 1 ∧ dist x (T.e x) < 1 ∧
  depth b (T.e x) < 1 ∧ T.e x ∉ a.dots}

theorem good_open : IsOpen T.good := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨s,p,q,r,d⟩
  have c := T.e.continuousAt s
  have u : IsOpen {x | x ∉ a.dots} := a.dots.finite_toSet.isClosed.isOpen_compl
  filter_upwards [T.e.open_source.mem_nhds s,(depth_cont b).abs.continuousAt
    (isOpen_Iio.mem_nhds p),(continuousAt_id.dist c) (isOpen_Iio.mem_nhds q),
    ((depth_cont b).continuousAt.comp c) (isOpen_Iio.mem_nhds r),c (u.mem_nhds d)] with y i j k l n
  exact ⟨i,j,k,l,n⟩

theorem good_zero (h : depth b x = 0) : x ∈ T.good := by
  refine ⟨T.domain _ h,?_⟩
  have z : x ∉ a.dots := by
    intro n
    have r := (a.valid x n).2
    cases b <;> simp [depth] at h <;> simp [h] at r
    linarith [r.2]
  simp [T.fixed _ h,h,z]

theorem bad_nonempty : T.goodᶜ.Nonempty := by
  refine ⟨point b 0 1,fun h => ?_⟩
  have z := h.2.1
  rw [point_depth,abs_one] at z
  exact lt_irrefl _ z

def width (x : Space) := Metric.infDist (point b x 0) T.goodᶜ / 3

theorem width_pos (x : Space) : 0 < T.width x :=
  div_pos ((T.good_open.isClosed_compl.notMem_iff_infDist_pos T.bad_nonempty).mp
    (not_not.mpr (T.good_zero (point_depth b x 0)))) (by norm_num)

theorem width_cont : Continuous T.width := by
  have p : Continuous (fun x => point b x 0) := by
    cases b <;> dsimp [point,atLevel,xy] <;> fun_prop
  exact ((Metric.continuous_infDist_pt _).comp p).div_const _

theorem shrink_mem (m : x ∈ strip b) :
    point b x (T.width x * depth b x) ∈ T.good := by
  by_contra n
  have h := Metric.infDist_le_dist_of_mem (x:=point b x 0)
    (show point b x (T.width x * depth b x) ∈ T.goodᶜ from n)
  rw [point_distance,zero_sub,abs_neg,abs_mul,abs_of_pos (T.width_pos x)] at h
  have p := T.width_pos x
  have u := mul_lt_mul_of_pos_left (show |depth b x| < 2 from m) p
  unfold width at p h u
  linarith

end Tubular

theorem closed_displaced {f : Space → Space} (h : ContinuousOn f slab)
    (d : ∀ x ∈ slab, dist x (f x) ≤ 4) : IsClosed (f '' slab) := by
  apply isClosed_iff_clusterPt.mpr
  intro y j
  have s : IsClosed slab := isClosed_Icc.preimage level
  have k := (isCompact_closedBall y 5).inter_right s
  have c := (k.image_of_continuousOn (h.mono inter_subset_right)).isClosed
  have p := (mem_closure_iff_frequently.mp (mem_closure_iff_clusterPt.mpr j)).and_eventually
    (Metric.ball_mem_nhds y (show (0:ℝ) < 1 by norm_num))
  refine image_mono (inter_subset_right (s:=Metric.closedBall y 5)) ?_
  apply c.mem_of_frequently_of_tendsto _ (tendsto_id : Tendsto id (𝓝 y) (𝓝 y))
  apply p.mono
  rintro _ ⟨⟨x,m,rfl⟩,r⟩
  refine ⟨x,⟨Metric.mem_closedBall.mpr ?_,m⟩,rfl⟩
  linarith [dist_triangle x (f x) y,d x m,r]

namespace Tubular
variable (T : Tubular b a G)

theorem width_point (x : Space) (s : ℝ) : T.width (point b x s) = T.width x := rfl

def shrink : Space ≃ₜ Space where
  toFun x := point b x (T.width x * depth b x)
  invFun x := point b x (depth b x / T.width x)
  left_inv x := by
    refine coord (b:=b) ?_ ?_ <;> try rfl
    rw [point_depth,point_depth,width_point,mul_div_cancel_left₀ _ (T.width_pos _).ne']
  right_inv x := by
    refine coord (b:=b) ?_ ?_ <;> try rfl
    rw [point_depth,point_depth,width_point,mul_div_cancel₀ _ (T.width_pos _).ne']
  continuous_toFun := by
    have := T.width_cont
    have := depth_cont b
    cases b <;> dsimp [point,atLevel,xy] <;> fun_prop
  continuous_invFun := by
    have := T.width_cont
    have := depth_cont b
    cases b <;> dsimp [point,atLevel,xy] <;>
      fun_prop (disch := intro x; exact (T.width_pos _).ne')

theorem shrink_depth (x : Space) : depth b (T.shrink x) = T.width x * depth b x :=
  point_depth ..

theorem shrink_fixed (m : depth b x = 0) : T.shrink x = x := by
  refine coord (b:=b) ?_ ?_ <;> try rfl
  rw [T.shrink_depth,m,mul_zero]

def fitted := reframe T.e T.shrink (strip b) (strip_open b) (fun _ m => (T.shrink_mem m).1)

theorem fitted_zero (m : depth b x = 0) : T.fitted x = x := by
  change T.e (T.shrink x) = x
  rw [T.shrink_fixed m,T.fixed _ m]

theorem fitted_not_zero (m : x ∈ strip b) (q : depth b x ≠ 0) : depth b (T.fitted x) ≠ 0 := by
  intro n
  have h := T.fitted_zero n
  have p : T.fitted x ∈ strip b := strip_mem b (zero_mem n)
  exact q ((congrArg (depth b) (T.fitted.injOn p m h)).symm.trans n)

end Tubular

theorem horizontal_side {I : Set ℝ} (p : IsPreconnected I) (b : Bool) :
    IsPreconnected {x | depth b x ∈ I} := by
  let f : Plane × ℝ → Space := fun z => atLevel z.1 (if b then 1-z.2 else z.2)
  have c : Continuous f := by cases b <;> dsimp [f,atLevel] <;> fun_prop
  have k : {x | depth b x ∈ I} = f '' ((univ : Set Plane) ×ˢ I) := by
    ext x
    constructor
    · exact fun m => ⟨(xy x,depth b x),⟨trivial,m⟩,point_self b x⟩
    rintro ⟨⟨u,t⟩,⟨_,h⟩,rfl⟩
    change depth b (point b (atLevel u 0) t) ∈ I
    rwa [point_depth]
  rw [k]
  exact (isPreconnected_univ.prod p).image _ c.continuousOn

def sidewise (b : Bool) (x y : Space) :=
  (0 < depth b x ∧ 0 < depth b y) ∨ (depth b x < 0 ∧ depth b y < 0)

theorem side_neighborhood {U : Set Space} (p : IsOpen U)
    (m : point b 0 0 ∈ U) : ∃ x ∈ U, ∃ y ∈ U, depth b x < 0 ∧ 0 < depth b y := by
  obtain ⟨r,k,h⟩ := Metric.isOpen_iff.mp p _ m
  refine ⟨point b 0 (-r/2),h ?_,point b 0 (r/2),h ?_,?_,?_⟩
  · rw [Metric.mem_ball,point_distance,sub_zero,abs_of_neg (by linarith : -r/2 < 0)]
    linarith
  · rw [Metric.mem_ball,point_distance,sub_zero,abs_of_pos (half_pos k)]
    linarith
  · rw [point_depth]; linarith
  · rw [point_depth]; linarith

namespace Tubular
variable (T : Tubular b a G)

theorem separate_signs {x y : Space} (m : x ∈ strip b) (n : y ∈ strip b)
    (u : depth b (T.fitted x) ≤ 0) (v : 0 ≤ depth b (T.fitted y)) :
    ¬ sidewise b x y := by
  have i (I : Set ℝ) (k : IsPreconnected I) (l : ∀ z ∈ I, |z| < 2 ∧ z ≠ 0)
      (g : depth b x ∈ I) (h : depth b y ∈ I) : False := by
    have r : {z | depth b z ∈ I} ⊆ strip b := fun _ j => (l _ j).1
    have f := (depth_cont b).comp_continuousOn (T.fitted.continuousOn.mono r)
    obtain ⟨z,j,t⟩ := (horizontal_side k b).intermediate_value g h f
      (show (0:ℝ) ∈ Icc _ _ from ⟨u,v⟩)
    exact T.fitted_not_zero (r j) (l _ j).2 t
  have s := abs_lt.mp (show |depth b x| < 2 from m)
  have t := abs_lt.mp (show |depth b y| < 2 from n)
  rintro (⟨p,q⟩|⟨p,q⟩)
  · refine i (Ioo 0 2) isPreconnected_Ioo ?_ ⟨p,s.2⟩ ⟨q,t.2⟩
    exact fun z h => ⟨by rw [abs_of_pos h.1]; exact h.2,h.1.ne'⟩
  refine i (Ioo (-2) 0) isPreconnected_Ioo ?_ ⟨s.1,p⟩ ⟨t.1,q⟩
  exact fun z h => ⟨by rw [abs_of_neg h.2]; linarith [h.1],h.2.ne⟩

theorem witness : ∃ x ∈ strip b, ∃ y ∈ strip b,
    depth b (T.fitted x) < 0 ∧ 0 < depth b (T.fitted y) := by
  have h : point b 0 0 ∈ T.fitted.target := by
    have q := point_depth b 0 0
    have r := T.fitted.map_source (strip_mem b (zero_mem q))
    rwa [T.fitted_zero q] at r
  obtain ⟨x,i,y,j,m,n⟩ := side_neighborhood T.fitted.open_target h
  exact ⟨_,T.fitted.map_target i,_,T.fitted.map_target j,
    by rwa [T.fitted.right_inv i],by rwa [T.fitted.right_inv j]⟩

end Tubular

def reflect (b : Bool) : Space ≃ₜ Space where
  toFun x := point b x (-(depth b x))
  invFun x := point b x (-(depth b x))
  left_inv x := by
    refine coord (b:=b) ?_ ?_ <;> try rfl
    rw [point_depth,point_depth,neg_neg]
  right_inv x := by
    refine coord (b:=b) ?_ ?_ <;> try rfl
    rw [point_depth,point_depth,neg_neg]
  continuous_toFun := by cases b <;> dsimp [point,depth,PL.up,atLevel,xy] <;> fun_prop
  continuous_invFun := by cases b <;> dsimp [point,depth,PL.up,atLevel,xy] <;> fun_prop

def chooseSide (b r : Bool) := if r then reflect b else Homeomorph.refl Space

theorem side_depth (b r : Bool) (x : Space) :
    depth b (chooseSide b r x) = if r then -(depth b x) else depth b x := by
  cases r
  · rfl
  exact point_depth ..

theorem side_xy (b r : Bool) (x : Space) : xy (chooseSide b r x) = xy x := by
  cases r <;> rfl

theorem side_fixed (r : Bool) (h : depth b x = 0) : chooseSide b r x = x := by
  refine coord (side_xy b r x) (b:=b) ?_
  simp [side_depth,h]

theorem side_strip (r : Bool) : MapsTo (chooseSide b r) (strip b) (strip b) := by
  intro x m
  change |depth b (chooseSide b r x)| < 2
  cases r <;> simpa [side_depth] using (show |depth b x| < 2 from m)

namespace Tubular
variable (T : Tubular b a G)

def aligned (r : Bool) :=
  reframe T.fitted (chooseSide b r) (strip b) (strip_open b) (side_strip r)

theorem aligned_zero (r : Bool) (m : depth b x = 0) : T.aligned r x = x := by
  change T.fitted (chooseSide b r x) = x
  rw [side_fixed r m,T.fitted_zero m]

def Correct (r : Bool) := ∀ x ∈ strip b,
  (depth b x < 0 → depth b (T.aligned r x) < 0) ∧
  (0 < depth b x → 0 < depth b (T.aligned r x))

theorem orient : ∃ r, T.Correct r := by
  obtain ⟨x,m,y,n,p,q⟩ := T.witness
  have a : depth b x ≠ 0 := by
    intro h
    rw [T.fitted_zero h,h] at p
    exact lt_irrefl _ p
  have c : depth b y ≠ 0 := by
    intro h
    rw [T.fitted_zero h,h] at q
    exact lt_irrefl _ q
  have d := T.separate_signs m n p.le q.le
  have i : ∃ r, depth b (chooseSide b r x) < 0 ∧ 0 < depth b (chooseSide b r y) := by
    rcases lt_or_gt_of_ne a with l|l
    · refine ⟨false,l,?_⟩
      exact lt_of_le_of_ne (not_lt.mp (fun k => d (.inr ⟨l,k⟩))) c.symm
    have k := lt_of_le_of_ne (not_lt.mp (fun k => d (.inl ⟨l,k⟩))) c
    exact ⟨true,by simpa [side_depth],by simpa [side_depth]⟩
  obtain ⟨r,u,v⟩ := i
  refine ⟨r,fun z h => ⟨fun g => ?_,fun g => ?_⟩⟩
  · by_contra! e
    apply T.separate_signs m (side_strip r h) p.le e
    cases r
    · exact .inr ⟨u,g⟩
    simp [side_depth] at u
    exact .inl ⟨u,by simpa [side_depth]⟩
  by_contra! e
  apply T.separate_signs (side_strip r h) n e q.le
  cases r
  · exact .inl ⟨g,v⟩
  simp [side_depth] at v
  exact .inr ⟨by simpa [side_depth],v⟩

end Tubular

namespace Tubular
variable (T : Tubular b a G)

theorem aligned_bound (r : Bool) (m : x ∈ slab) : dist x (T.aligned r x) ≤ 4 := by
  let z := T.shrink (chooseSide b r x)
  have g : z ∈ T.good := T.shrink_mem (side_strip r (strip_mem b m))
  have h : xy z = xy x := side_xy b r x
  have p : point b x (depth b z) = z := by
    rw [point,← h]
    exact point_self b z
  have k : dist x z < 3 := by
    have l := point_distance b x (depth b x) (depth b z)
    rw [point_self,p] at l
    exact l.trans_lt ((abs_sub _ _).trans_lt (add_lt_add
      (show |depth b x| < 2 from strip_mem b m) g.2.1 |>.trans_eq (by norm_num)))
  have q : dist z (T.aligned r x) < 1 := g.2.2.1
  linarith [dist_triangle x z (T.aligned r x)]

theorem inner {r : Bool} (o : T.Correct r) (m : x ∈ slab) :
    T.aligned r x ∈ slab ∧ depth b (T.aligned r x) < 1 := by
  have p := strip_mem b m
  have u : depth b (T.aligned r x) < 1 := (T.shrink_mem (side_strip r p)).2.2.2.1
  refine ⟨(between b _).mpr ⟨?_,u.le⟩,u⟩
  rcases ((between b x).mp m).1.eq_or_lt with l|l
  · rw [T.aligned_zero r l.symm,l]
  exact ((o x p).2 l).le

include T in
/-- Open product coordinates imply a normalized closed collar,
with no uniform lower bound on their thickness. -/
theorem genericAt : GenericAt b a G := by
  obtain ⟨r,o⟩ := T.orient
  let C : Chart b := {
    e := T.aligned r
    domain := strip_mem b
    closed := closed_displaced ((T.aligned r).continuousOn.mono (strip_mem b))
      (fun _ m => T.aligned_bound r m)
    inside := fun _ m => T.inner o m
    side := fun x m => (o x m).1
    fixed := fun x => T.aligned_zero r }
  have s (x : Space) (m : x ∈ slab) :
      T.shrink (chooseSide b r x) ∈ T.good := T.shrink_mem (side_strip r (strip_mem b m))
  refine ⟨⟨C,fun x m => ?_,fun x m => ?_,fun x m => (s x m).2.2.2.2⟩⟩
  · have j := T.body _ (s x m).1 (T.inner o m).1
    change C.e x ∈ a.body ↔ xy (chooseSide b r x) ∈ G.1 at j
    rwa [side_xy] at j
  have j := T.seam _ (s x m).1 (T.inner o m).1
  change C.e x ∈ a.seam ↔ xy (chooseSide b r x) ∈ G.2 at j
  rwa [side_xy] at j

end Tubular

/-- The closed subcollar and open product conventions are equivalent. -/
theorem tubular_iff {a : Scene} {G : WebEnd} :
    Nonempty (Tubular b a G) ↔ GenericAt b a G := by
  constructor
  · rintro ⟨T⟩
    exact T.genericAt
  rintro ⟨P⟩
  let U := P.e.source ∩ {x | depth b x < 1}
  have u : IsOpen U := P.e.open_source.inter (isOpen_lt (depth_cont b) continuous_const)
  let e := reframe P.e (Homeomorph.refl _) U u (fun _ h => h.1)
  have k (x : Space) (m : x ∈ e.source) (n : e x ∈ slab) : x ∈ slab := by
    refine (between b x).mpr ⟨not_lt.mp ?_,le_of_lt m.2⟩
    intro l
    exact (P.side x m.1 l).not_ge ((between b _).mp n).1
  exact ⟨⟨e,fun _ h => ⟨P.domain (zero_mem h),h.trans_lt zero_lt_one⟩,P.fixed,
    fun x m n => P.body x (k x m n),fun x m n => P.seam x (k x m n)⟩⟩

def plane (b : Bool) := {x | depth b x = 0}

/-- A product neighborhood of the support and marked seam. Its
ambient coordinates need only preserve the cutting plane setwise.
The sections specify the boundary in the original plane coordinates. -/
structure PairChart (b : Bool) (a : Scene) (G : WebEnd) where
  e : OpenPartialHomeomorph Space Space
  domain : plane b ⊆ e.source
  base : e '' plane b = plane b
  sections : ∀ x ∈ plane b, (x ∈ a.body ↔ xy x ∈ G.1) ∧ (x ∈ a.seam ↔ xy x ∈ G.2)
  body : ∀ x ∈ e.source, e x ∈ slab → (e x ∈ a.body ↔ e (point b x 0) ∈ a.body)
  seam : ∀ x ∈ e.source, e x ∈ slab → (e x ∈ a.seam ↔ e (point b x 0) ∈ a.seam)

namespace PairChart
variable (P : PairChart b a G)

theorem maps : MapsTo P.e (plane b) (plane b) :=
  fun _ m => P.base ▸ mem_image_of_mem P.e m

theorem target : plane b ⊆ P.e.target := by
  rw [← P.base]
  rintro _ ⟨y,m,rfl⟩
  exact P.e.map_source (P.domain m)

theorem back : MapsTo P.e.symm (plane b) (plane b) := by
  intro x m
  rw [← P.base] at m
  obtain ⟨y,h,rfl⟩ := m
  rwa [P.e.left_inv (P.domain h)]

theorem drop {z : Space} (m : z ∈ plane b) (r : ℝ) : point b (point b z r) 0 = z :=
  (point_zero _ _ _).trans (by rw [← show depth b z = 0 from m,point_self])

theorem set_depth (g : Space → Space) (c : ContinuousOn g (plane b)) :
    Continuous (fun x => point b (g (point b x 0)) (depth b x)) := by
  have t : Continuous (fun x => point b x 0) := by
    cases b <;> dsimp [point,atLevel,xy] <;> fun_prop
  have h : Continuous (fun x => g (point b x 0)) :=
    c.comp_continuous t (fun x => point_depth b x 0)
  have c : Continuous (fun x => if b then 1 - depth b x else depth b x) := by
    cases b
    · exact depth_cont false
    exact continuous_const.sub (depth_cont true)
  exact h.fst.prodMk (h.snd.fst.prodMk c)

def reset : Space ≃ₜ Space where
  toFun x := point b (P.e.symm (point b x 0)) (depth b x)
  invFun x := point b (P.e (point b x 0)) (depth b x)
  left_inv x := by
    have h : point b x 0 ∈ plane b := point_depth b x 0
    dsimp only
    rw [point_depth,drop (P.back h),P.e.right_inv (P.target h)]
    exact point_self b x
  right_inv x := by
    have h : point b x 0 ∈ plane b := point_depth b x 0
    dsimp only
    rw [point_depth,drop (P.maps h),P.e.left_inv (P.domain h)]
    exact point_self b x
  continuous_toFun := set_depth _ (P.e.symm.continuousOn.mono P.target)
  continuous_invFun := set_depth _ (P.e.continuousOn.mono P.domain)

theorem reset_on (m : x ∈ plane b) : P.reset x = P.e.symm x := by
  change point b (P.e.symm (point b x 0)) (depth b x) = _
  rw [show depth b x = 0 from m,← point_zero b x 0,drop m,← point_zero b _ 0,drop (P.back m)]

theorem reset_base (x : Space) : P.e (point b (P.reset x) 0) = point b x 0 := by
  have h : point b x 0 ∈ plane b := point_depth b x 0
  change P.e (point b (point b (P.e.symm (point b x 0)) (depth b x)) 0) = _
  rw [drop (P.back h),P.e.right_inv (P.target h)]

def normalized : Tubular b a G where
  e := reframe P.e P.reset (P.reset ⁻¹' P.e.source) (P.e.open_source.preimage P.reset.continuous)
    (fun _ h => h)
  domain x h := by
    change P.reset x ∈ P.e.source
    rw [P.reset_on h]
    exact P.domain (P.back h)
  fixed x h := by
    change P.e (P.reset x) = x
    rw [P.reset_on h,P.e.right_inv (P.target h)]
  body x m n := (P.body _ m n).trans (by
    rw [P.reset_base]
    exact (P.sections _ (point_depth b x 0)).1)
  seam x m n := (P.seam _ m n).trans (by
    rw [P.reset_base]
    exact (P.sections _ (point_depth b x 0)).2)

end PairChart

theorem pairChart_iff {a : Scene} {G : WebEnd} :
    Nonempty (PairChart b a G) ↔ GenericAt b a G := by
  constructor
  · rintro ⟨P⟩
    exact P.normalized.genericAt
  intro p
  obtain ⟨T⟩ := tubular_iff.mpr p
  have h (x : Space) (m : x ∈ plane b) :
      (T.e x ∈ a.body ↔ xy x ∈ G.1) ∧ (T.e x ∈ a.seam ↔ xy x ∈ G.2) := by
    have u : T.e x ∈ slab := (T.fixed _ m).symm ▸ zero_mem m
    exact ⟨T.body _ (T.domain _ m) u,T.seam _ (T.domain _ m) u⟩
  refine ⟨⟨T.e,fun _ i => T.domain _ i,?_,?_,?_,?_⟩⟩
  · exact (show EqOn T.e id (plane b) from fun _ m => T.fixed _ m).image_eq.trans (image_id _)
  · intro x m
    simpa [T.fixed _ m] using h x m
  · exact fun x i j => (T.body x i j).trans (h _ (point_depth b x 0)).1.symm
  exact fun x i j => (T.seam x i j).trans (h _ (point_depth b x 0)).2.symm

/-- Straightening of both product cuts, with possibly nonuniform
open domains and independent choices of transverse orientation. -/
theorem straighten_pair {a : Scene} {G H : WebEnd} (f : Foam a)
    (g : Foam (cylinder G)) (h : Foam (cylinder H))
    (p : PairChart false a G) (q : PairChart true a H) :
    ∃ c : Scene, Foam c ∧ EdgeAt false c G ∧ EdgeAt true c H ∧ Related a c :=
  straighten f g h p.normalized.genericAt q.normalized.genericAt

end Straighten
end
end JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene
