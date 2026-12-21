/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellFoam

/-! Straightening a marked product neighborhood at a cut. In the
coordinates of the collar we compress the existing foam, insert a
cylinder, then rescale in slab coordinates. The added width varies
continuously from zero to one. -/

namespace JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene
noncomputable section
open Set Topology Filter
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space Plane xy atLevel)
open scoped Classical

namespace Straighten
variable {b : Bool} {x : Space} {S : Set Space} {L : Set Plane}

/-- Ambient product coordinates for one cut. The chart is defined
across the cut and on a closed subcollar on its inner side. Its
normalized depth runs from zero to one. -/
structure Chart (b : Bool) where
  e : OpenPartialHomeomorph Space Space
  domain : slab ⊆ e.source
  closed : IsClosed (e '' slab)
  inside : ∀ x ∈ slab, e x ∈ slab ∧ depth b (e x) < 1
  side : ∀ x ∈ e.source, depth b x < 0 → depth b (e x) < 0
  fixed : ∀ x, depth b x = 0 → e x = x

structure Product (b : Bool) (a : Scene) (G : WebEnd) extends Chart b where
  body : ∀ x ∈ slab, e x ∈ a.body ↔ xy x ∈ G.1
  seam : ∀ x ∈ slab, e x ∈ a.seam ↔ xy x ∈ G.2
  clear : ∀ x ∈ slab, e x ∉ a.dots

def GenericAt (b : Bool) (a : Scene) (G : WebEnd) := Nonempty (Product b a G)

def point (b : Bool) (x : Space) (r : ℝ) := atLevel (xy x) (if b then 1-r else r)

theorem point_xy (b : Bool) (x : Space) (r : ℝ) : xy (point b x r) = xy x := rfl

theorem point_depth (b : Bool) (x : Space) (r : ℝ) : depth b (point b x r) = r := by
  cases b <;> simp [depth,point,PL.up,atLevel]

theorem point_self (b : Bool) (x : Space) : point b x (depth b x) = x := by
  cases b <;> simp [depth,point,PL.up,xy,atLevel]

theorem coord {y : Space} (m : xy x = xy y) (n : depth b x = depth b y) : x = y := by
  have g : point b x (depth b x) = point b y (depth b y) := by rw [point,point,m,n]
  rwa [point_self,point_self] at g

theorem depth_cont (b : Bool) : Continuous (depth b) := by
  cases b <;> unfold depth PL.up <;> dsimp <;> fun_prop

theorem zero_mem (u : depth b x = 0) : x ∈ slab :=
  (between b x).mpr (by rw [u]; exact ⟨le_rfl,zero_le_one⟩)

def affine (b : Bool) {r : ℝ} (p : 0 < r) (c : ℝ) : Space ≃ₜ Space where
  toFun x := point b x (r*(depth b x-c)+c)
  invFun x := point b x ((depth b x-c)/r+c)
  left_inv x := by
    refine coord (b:=b) ?_ ?_ <;> try rfl
    rw [point_depth,point_depth,add_sub_cancel_right,mul_div_cancel_left₀ _ p.ne',sub_add_cancel]
  right_inv x := by
    refine coord (b:=b) ?_ ?_ <;> try rfl
    rw [point_depth,point_depth,add_sub_cancel_right,mul_div_cancel₀ _ p.ne',sub_add_cancel]
  continuous_toFun := by cases b <;> dsimp [point,depth,PL.up,xy,atLevel] <;> fun_prop
  continuous_invFun := by cases b <;> dsimp [point,depth,PL.up,xy,atLevel] <;> fun_prop

theorem aff_depth (b : Bool) {r : ℝ} (p : 0 < r) (c : ℝ) (x : Space) :
    depth b (affine b p c x) = r*(depth b x-c)+c := point_depth ..

def rate (t : Time) := 1 + t.val
theorem positive (t : Time) : 0 < rate t := add_pos_of_pos_of_nonneg zero_lt_one t.2.1

def stretch (b : Bool) (t : Time) : Space ≃ₜ Space := affine b (positive t) 1

theorem stretch_cont (b : Bool) :
    Continuous fun p : Time × Space => stretch b p.1 p.2 := by
  change Continuous fun p : Time × Space => point b p.2 (rate p.1 * (depth b p.2-1)+1)
  have := depth_cont b
  cases b <;> dsimp [point,rate,xy,atLevel] <;> fun_prop

theorem squeeze_cont (b : Bool) :
    Continuous fun p : Time × Space => (stretch b p.1).symm p.2 := by
  change Continuous fun p : Time × Space => point b p.2 ((depth b p.2-1)/rate p.1+1)
  have := depth_cont b
  have q : Continuous fun p : Time × Space => rate p.1 := by unfold rate; fun_prop
  cases b <;> dsimp [point,xy,atLevel] <;> fun_prop (disch := intro t; exact (positive _).ne')

theorem stretch_depth (b : Bool) (t : Time) (x : Space) :
    depth b (stretch b t x) = rate t * (depth b x - 1) + 1 :=
  aff_depth ..

theorem stretch_start (b : Bool) (x : Space) : stretch b (clip 0) x = x := by
  refine coord (b:=b) ?_ ?_ <;> try rfl
  rw [stretch_depth]
  norm_num [clip,rate]

theorem stretch_finish (b : Bool) (x : Space) :
    stretch b (clip 1) (far b x) = x := by
  refine coord (b:=b) ?_ ?_ <;> try rfl
  rw [stretch_depth,far_depth]
  norm_num [clip,rate]
  ring

def exterior (b : Bool) := {x : Space | depth b x ≤ 0}

def extended (b : Bool) := {x : Space | depth b x ≤ 1}

theorem closed_exterior (b : Bool) : IsClosed (exterior b) :=
  isClosed_le (depth_cont b) continuous_const

theorem extended_eq (b : Bool) : extended b = slab ∪ exterior b := by
  ext x
  change depth b x ≤ 1 ↔ x ∈ slab ∨ depth b x ≤ 0
  rw [between b]
  constructor
  · exact fun h => or_iff_not_imp_right.mpr (fun n => ⟨(not_le.mp n).le,h⟩)
  rintro (m|m)
  · exact m.2
  exact m.trans zero_le_one

namespace Chart
variable (C : Chart b)

def zone := C.e '' slab ∪ exterior b

theorem zone_closed : IsClosed C.zone := C.closed.union (closed_exterior b)

def fromChart (x : Space) := if x ∈ exterior b then x else C.e x

def toChart (x : Space) := if x ∈ exterior b then x else C.e.symm x

theorem outside_to (m : depth b x ≤ 0) : C.toChart x = x := ite_eq_left m

theorem outside_from (m : depth b x ≤ 0) : C.fromChart x = x := ite_eq_left m

theorem from_mem (m : x ∈ slab) : C.fromChart x = C.e x := by
  by_cases n : x ∈ exterior b
  · rw [C.outside_from n,C.fixed _ (le_antisymm n ((between b x).mp m).1)]
  exact ite_eq_right n

theorem to_mem (m : x ∈ slab) : C.toChart (C.e x) = x := by
  by_cases n : C.e x ∈ exterior b
  · rw [C.outside_to n]
    have j := C.fixed _ (le_antisymm n ((between b _).mp (C.inside _ m).1).1)
    exact C.e.injOn (C.domain (C.inside _ m).1) (C.domain m) j
  exact (ite_eq_right n).trans (C.e.left_inv (C.domain m))

theorem from_maps : MapsTo C.fromChart (extended b) C.zone := by
  rw [extended_eq]
  rintro x (m|m)
  · rw [C.from_mem m]; exact .inl (mem_image_of_mem _ m)
  rw [C.outside_from m]
  exact .inr m

theorem to_maps : MapsTo C.toChart C.zone (extended b) := by
  rw [extended_eq]
  rintro x (⟨y,m,rfl⟩|m)
  · rw [C.to_mem m]; exact .inl m
  rw [C.outside_to m]
  exact .inr m

theorem from_to (m : x ∈ C.zone) : C.fromChart (C.toChart x) = x := by
  rcases m with ⟨y,h,rfl⟩|h
  · rw [C.to_mem h,C.from_mem h]
  rw [C.outside_to h,C.outside_from h]

theorem to_from (m : x ∈ extended b) : C.toChart (C.fromChart x) = x := by
  rw [extended_eq] at m
  rcases m with h|h
  · rw [C.from_mem h,C.to_mem h]
  rw [C.outside_from h,C.outside_to h]

theorem from_cont : ContinuousOn C.fromChart (extended b) := by
  rw [extended_eq]
  have m : IsClosed slab := isClosed_Icc.preimage level
  exact ((C.e.continuousOn.mono C.domain).congr (fun _ h => C.from_mem h)).union_of_isClosed
    (continuous_id.continuousOn.congr (fun _ h => C.outside_from h)) m (closed_exterior b)

theorem to_cont : ContinuousOn C.toChart C.zone := by
  have f : C.e '' slab ⊆ C.e.target := by
    rintro _ ⟨y,m,rfl⟩
    exact C.e.map_source (C.domain m)
  have g : EqOn C.toChart C.e.symm (C.e '' slab) := by
    rintro _ ⟨y,m,rfl⟩
    exact (C.to_mem m).trans (C.e.left_inv (C.domain m)).symm
  exact ((C.e.symm.continuousOn.mono f).congr g).union_of_isClosed
    (continuous_id.continuousOn.congr (fun _ h => C.outside_to h)) C.closed (closed_exterior b)

theorem inner (m : x ∈ C.zone) (n : depth b (C.toChart x) < 1) : C.zone ∈ 𝓝 x := by
  rcases lt_or_ge (depth b x) 0 with k|k
  · filter_upwards [(depth_cont b).continuousAt (isOpen_Iio.mem_nhds k)] with y h
    exact .inr (show depth b y ≤ 0 from le_of_lt h)
  obtain ⟨u,f,rfl⟩ : x ∈ C.e '' slab := by
    rcases m with h|h
    · exact h
    have v := le_antisymm h k
    exact ⟨x,zero_mem v,C.fixed _ v⟩
  have r := C.e.map_source (C.domain f)
  rw [C.to_mem f,← C.e.left_inv (C.domain f)] at n
  filter_upwards [C.e.open_target.mem_nhds r,
    ((depth_cont b).continuousAt.comp (C.e.continuousAt_symm r)) (isOpen_Iio.mem_nhds n)] with y h j
  rcases lt_or_ge (depth b (C.e.symm y)) 0 with a|a
  · have z := C.side _ (C.e.map_target h) a
    rw [C.e.right_inv h] at z
    exact .inr z.le
  exact .inl ⟨_,(between b _).mpr ⟨a,le_of_lt j⟩,C.e.right_inv h⟩

end Chart

def Preserves (b : Bool) (f : Space → Space) :=
  MapsTo f (extended b) (extended b) ∧ ∀ x, depth b x = 1 → f x = x

theorem preserve (b : Bool) (t : Time) : Preserves b (stretch b t) := by
  constructor
  · intro x h
    change depth b (stretch b t x) ≤ 1
    rw [stretch_depth]
    exact add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos (positive t).le (sub_nonpos.mpr h))
  intro x e
  refine coord (b:=b) ?_ ?_ <;> try rfl
  rw [stretch_depth,e,sub_self,mul_zero,zero_add]

theorem preserve_inv (b : Bool) (t : Time) : Preserves b (stretch b t).symm := by
  constructor
  · intro x h
    change depth b x ≤ 1 at h
    change depth b ((stretch b t).symm x) ≤ 1
    have y := stretch_depth b t ((stretch b t).symm x)
    rw [Homeomorph.apply_symm_apply] at y
    by_contra! n
    linarith [mul_pos (positive t) (sub_pos.mpr n)]
  intro x e
  exact (stretch b t).symm_apply_eq.mpr ((preserve b t).2 _ e).symm

namespace Chart
variable (C : Chart b)

def changeDepth (f : Space → Space) (x : Space) :=
  if x ∈ C.zone then C.fromChart (f (C.toChart x)) else x

theorem on_zone (f : Space → Space) (m : x ∈ C.zone) :
    C.changeDepth f x = C.fromChart (f (C.toChart x)) := ite_eq_left m

theorem off_zone (f : Space → Space) (m : x ∉ C.zone) :
    C.changeDepth f x = x := ite_eq_right m

theorem undo {f g : Space → Space} (p : Preserves b f) (d : Function.LeftInverse g f)
    (x : Space) : C.changeDepth g (C.changeDepth f x) = x := by
  by_cases m : x ∈ C.zone
  · have n := p.1 (C.to_maps m)
    rw [C.on_zone _ m,C.on_zone _ (C.from_maps n),C.to_from n,d _,C.from_to m]
  rw [C.off_zone _ m,C.off_zone _ m]

theorem change_cont {f : Time → Space → Space} (p : ∀ t, Preserves b (f t))
    (u : Continuous (fun z : Time × Space => f z.1 z.2)) :
    Continuous (fun z : Time × Space => C.changeDepth (f z.1) z.2) := by
  let R : Set (Time × Space) := Prod.snd ⁻¹' C.zone
  have a : IsClosed R := C.zone_closed.preimage continuous_snd
  let g : Time × Space → Space := fun z => C.fromChart (f z.1 (C.toChart z.2))
  change Continuous (R.piecewise g Prod.snd)
  apply continuous_piecewise _ _ continuous_snd.continuousOn
  · intro z m
    have h : z.2 ∈ C.zone := a.closure_eq.subset m.1
    have n : depth b (C.toChart z.2) = 1 := by
      refine le_antisymm (C.to_maps h) (not_lt.mp ?_)
      intro k
      exact m.2 (mem_interior_iff_mem_nhds.mpr (continuous_snd.continuousAt (C.inner h k)))
    unfold g
    rw [(p z.1).2 _ n,C.from_to h]
  rw [a.closure_eq]
  have t : ContinuousOn (fun z : Time × Space => C.toChart z.2) R :=
    C.to_cont.comp continuous_snd.continuousOn (fun _ m => m)
  exact C.from_cont.comp (u.comp_continuousOn (continuous_fst.continuousOn.prodMk t))
    (fun z h => (p z.1).1 (C.to_maps h))

def shift (t : Time) : Space ≃ₜ Space where
  toFun := C.changeDepth (stretch b t)
  invFun := C.changeDepth (stretch b t).symm
  left_inv := C.undo (preserve b t) (stretch b t).symm_apply_apply
  right_inv := C.undo (preserve_inv b t) (stretch b t).apply_symm_apply
  continuous_toFun := (C.change_cont (f:=fun t => stretch b t) (preserve b)
    (stretch_cont b)).comp (continuous_const.prodMk continuous_id)
  continuous_invFun := (C.change_cont (f:=fun t => (stretch b t).symm) (preserve_inv b)
    (squeeze_cont b)).comp (continuous_const.prodMk continuous_id)

def travel (t : Time) := (C.shift t).trans (stretch b t).symm

theorem forward : Continuous fun z : Time × Space => C.travel z.1 z.2 :=
  (squeeze_cont b).comp (continuous_fst.prodMk
    (C.change_cont (f:=fun t => stretch b t) (preserve b) (stretch_cont b)))

theorem backward : Continuous fun z : Time × Space => (C.travel z.1).symm z.2 :=
  (C.change_cont (f:=fun t => (stretch b t).symm) (preserve_inv b) (squeeze_cont b)).comp
    (continuous_fst.prodMk (stretch_cont b))

end Chart

namespace Chart
variable (C : Chart b)

theorem initial (x : Space) : C.travel (clip 0) x = x := by
  apply (stretch b (clip 0)).injective
  change stretch b (clip 0) ((stretch b (clip 0)).symm (C.changeDepth _ x)) = _
  rw [Homeomorph.apply_symm_apply,stretch_start]
  by_cases m : x ∈ C.zone
  · rw [C.on_zone _ m,stretch_start,C.from_to m]
  exact C.off_zone _ m

theorem no_zone (h : 1 ≤ depth b x) : x ∉ C.zone := by
  rintro (⟨u,m,rfl⟩|e)
  · exact (C.inside _ m).2.not_ge h
  exact zero_lt_one.not_ge (h.trans e)

theorem stationary (t : Time) (h : depth b x ≤ 0 ∨ depth b x = 1) : C.travel t x = x := by
  apply (stretch b t).injective
  change stretch b t ((stretch b t).symm (C.changeDepth _ x)) = _
  rw [Homeomorph.apply_symm_apply]
  rcases h with m|m
  · have r : depth b (stretch b t x) ≤ 0 := by
      rw [stretch_depth,rate]
      nlinarith [t.2.1]
    rw [C.on_zone _ (.inr m),C.outside_to m,C.outside_from r]
  rw [C.off_zone _ (C.no_zone m.ge)]
  exact ((preserve b t).2 _ m).symm

theorem below_iff (t : Time) (x : Space) : depth b (C.travel t x) ≤ 1 ↔ depth b x ≤ 1 := by
  constructor
  · intro k
    by_contra! n
    have m := (preserve b t).1 (show C.travel t x ∈ extended b from k)
    change stretch b t ((stretch b t).symm (C.changeDepth _ x)) ∈ extended b at m
    rw [Homeomorph.apply_symm_apply,C.off_zone _ (C.no_zone n.le)] at m
    exact n.not_ge m
  intro m
  refine (preserve_inv b t).1 ?_
  change C.changeDepth (stretch b t) x ∈ extended b
  by_cases q : x ∈ C.zone
  · rw [C.on_zone _ q]
    exact le_of_not_gt (fun j => C.no_zone (le_of_lt j)
      (C.from_maps ((preserve b t).1 (C.to_maps q))))
  rw [C.off_zone _ q]
  exact m

theorem slab_iff (t : Time) (x : Space) : x ∈ slab ↔ C.travel t x ∈ slab := by
  rw [between b,between b,mem_Icc,mem_Icc,C.below_iff]
  apply and_congr_left'
  constructor
  · intro h
    by_contra! k
    have q := (C.travel t).injective (C.stationary t (.inl k.le))
    exact k.not_ge (q.symm ▸ h)
  intro h
  by_contra! k
  rw [C.stationary t (.inl k.le)] at h
  exact k.not_ge h

def motion : Isotopy where
  stage t := (C.travel t).subtype (p:=fun x => x ∈ slab) (q:=fun x => x ∈ slab) (C.slab_iff t)
  direct := (C.forward.comp (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  inverse := (C.backward.comp (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  start x := Subtype.ext (C.initial _)
  fixed t x h := by
    apply Subtype.ext
    exact C.stationary t (by
      cases b <;> rcases h with m|m <;> simp [depth,m])

theorem finish (m : x ∈ slab) :
    C.motion.lift 1 x = far b (C.changeDepth (stretch b (clip 1)) x) := by
  rw [Isotopy.lift_in _ _ m]
  change (stretch b (clip 1)).symm (C.changeDepth _ x) = _
  exact (stretch b (clip 1)).symm_apply_eq.mpr (stretch_finish b _).symm

end Chart

theorem far_stretch (b : Bool) (x : Space) : far b (stretch b (clip 1) x) = x :=
  (stretch b (clip 1)).injective (stretch_finish b _)

theorem near_mem (b : Bool) (m : x ∈ slab) : near b x ∈ slab := by
  rcases (between b x).mp m with ⟨u,v⟩
  rw [between b,near_depth]
  exact ⟨by linarith,by linarith⟩

theorem far_mem (b : Bool) (m : x ∈ slab) : far b x ∈ slab := by
  rcases (between b x).mp m with ⟨u,v⟩
  rw [between b,far_depth]
  exact ⟨by linarith,by linarith⟩

theorem depth_finish (b : Bool) (x : Space) :
    depth b (stretch b (clip 1) x) = 2 * depth b x - 1 := by
  rw [stretch_depth]
  norm_num [rate,clip]
  ring

namespace Chart
variable (C : Chart b)

theorem end_off (m : x ∈ slab) (u : x ∉ C.e '' slab) :
    C.motion.lift 1 x = far b x := by
  rw [C.finish m,C.off_zone]
  rintro (q|q)
  · exact u q
  exact u ⟨_,m,C.fixed _ (le_antisymm q ((between b x).mp m).1)⟩

theorem end_on (m : x ∈ slab) :
    C.motion.lift 1 (C.e x) = far b (C.fromChart (stretch b (clip 1) x)) := by
  rw [C.finish (C.inside _ m).1,C.on_zone _ (.inl (mem_image_of_mem C.e m)),C.to_mem m]

theorem image (s : S ⊆ slab) (f : ∀ x ∈ slab, C.e x ∈ S ↔ xy x ∈ L) :
    C.motion.lift 1 '' S = joinAt b (bandAt L) S := by
  apply Subset.antisymm
  · rintro _ ⟨x,m,rfl⟩
    by_cases k : x ∈ C.e '' slab
    · obtain ⟨y,h,rfl⟩ := k
      have q := (f y h).mp m
      rw [C.end_on h]
      rcases le_total (depth b (stretch b (clip 1) y)) 0 with r|r
      · rw [C.outside_from r,far_stretch]
        have u : (near b).symm y ∈ slab := by
          have p := near_depth b ((near b).symm y)
          rw [Homeomorph.apply_symm_apply] at p
          rw [depth_finish] at r
          rw [between b]
          exact ⟨by linarith [((between b y).mp h).1],by linarith⟩
        have a := near_xy b ((near b).symm y)
        rw [Homeomorph.apply_symm_apply] at a
        exact .inl ⟨_,⟨u,a ▸ q⟩,(near b).apply_symm_apply _⟩
      have v : stretch b (clip 1) y ∈ slab :=
        (between b _).mpr ⟨r,(preserve b _).1 ((between b y).mp h).2⟩
      rw [C.from_mem v]
      exact .inr ⟨_,(f _ v).mpr q,rfl⟩
    rw [C.end_off (s m) k]
    exact .inr ⟨_,m,rfl⟩
  rintro _ (⟨y,⟨m,q⟩,rfl⟩|⟨y,m,rfl⟩)
  · have k := near_mem b m
    have l : depth b (stretch b (clip 1) (near b y)) ≤ 0 := by
      rw [depth_finish,near_depth]
      linarith [((between b y).mp m).2]
    exact ⟨_,(f _ k).mpr q,by rw [C.end_on k,C.outside_from l,far_stretch]⟩
  by_cases u : y ∈ C.e '' slab
  · obtain ⟨z,h,rfl⟩ := u
    have d := far_mem b h
    exact ⟨_,(f _ d).mpr ((f _ h).mp m),by rw [C.end_on d,stretch_finish,C.from_mem h]⟩
  exact ⟨_,m,C.end_off (s m) u⟩

end Chart

variable {a c : Scene} {G H : WebEnd}

/-- Inserting a straight cylinder at a product cut represents the
same isotopy class. Every marked point follows the ambient motion. -/
theorem GenericAt.unit (p : GenericAt b a G) :
    Related a (if b then a.stack (cylinder G) else (cylinder G).stack a) := by
  obtain ⟨P⟩ := p
  let C := P.toChart
  have d : a.dots.map (C.motion.lift 1) = a.dots.map (far b) := by
    apply List.map_congr_left
    intro x h
    apply C.end_off (a.dot_slab x h)
    rintro ⟨y,m,rfl⟩
    exact P.clear y m h
  apply exact_move C.motion
  · rw [C.image a.inside P.body]
    cases b
    · rfl
    · rw [joinAt,union_comm]; rfl
  · rw [C.image a.graph P.seam]
    cases b
    · rfl
    · rw [joinAt,union_comm]; rfl
  rw [d]
  cases b <;> simp [stack,cylinder,far,near]

theorem transfer (p : Foam a) (m : Related a c) (f : PL.Polyhedral c.body)
    (g : Wires c.seam) (d : c.dots.Nodup) : Foam c := by
  obtain ⟨D,h,k,_⟩ := m
  refine ⟨f,g,?_,?_,d⟩
  · rw [← k,← h]; exact image_mono p.internal
  intro y n r
  rw [← h] at n
  obtain ⟨x,s,rfl⟩ := n
  have t : PL.up x ∈ Ioo (0:ℝ) 1 := by
    have v := a.inside s
    have j : ¬Boundary x := by
      intro u
      rw [D.lift_fixed _ u] at r
      exact u.elim r.1.ne' r.2.ne
    exact ⟨lt_of_le_of_ne v.1 (fun e => j (.inl e.symm)),
      lt_of_le_of_ne v.2 (fun e => j (.inr e))⟩
  apply carry (p.ordinary _ s t) (D.lift 1)
  · exact Eventually.of_forall fun z => by rw [← h,(D.lift 1).injective.mem_set_image]
  rw [← k,(D.lift 1).injective.mem_set_image]

def insertBoth (a : Scene) (G H : WebEnd) := (cylinder G).stack (a.stack (cylinder H))

theorem inserted (p : GenericAt false a G) (q : GenericAt true a H) :
    Related a (insertBoth a G H) := by
  have u := (tube false G).unit
  have r : Related (cylinder G) (cylinder G) := u.trans u.symm
  exact p.unit.trans (r.stack q.unit)

theorem insert_foam (f : Foam a) (g : Foam (cylinder G)) (h : Foam (cylinder H))
    (p : GenericAt false a G) (q : GenericAt true a H) :
    Foam (insertBoth a G H) := by
  apply transfer f (inserted p q)
  · exact .join (scaled _ g.flat) (scaled _ (.join (scaled _ f.flat) (scaled _ h.flat)))
  · exact (wires_half _ g.wires).join
      (wires_half _ ((wires_half _ f.wires).join (wires_half _ h.wires)))
  exact dot_split g.distinct (dot_split f.distinct h.distinct)

/-- Any pair of normalized product cuts can be straightened
simultaneously up to the boundary-relative ambient isotopy relation. -/
theorem straighten (f : Foam a) (g : Foam (cylinder G)) (h : Foam (cylinder H))
    (p : GenericAt false a G) (q : GenericAt true a H) :
    ∃ c : Scene, Foam c ∧ EdgeAt false c G ∧ EdgeAt true c H ∧ Related a c :=
  ⟨_,insert_foam f g h p q,(tube false _).bottom _,((tube true _).top _).top _,inserted p q⟩

/-- A literal collar is a product chart. The smaller closed strip
misses the finite list of interior marked points. -/
theorem generic (p : EdgeAt b a G) : GenericAt b a G := by
  obtain ⟨r,k,h,u,v⟩ := p
  obtain ⟨d,m,l,q⟩ := room b a k
  have t : 0 < d/2 := half_pos m
  let E := affine b t 0
  have e (x : Space) : depth b (E x) = d/2 * depth b x := by
    dsimp [E]
    rw [aff_depth,sub_zero,add_zero]
  have j (x : Space) (s : x ∈ slab) : depth b (E x) < d := by
    rw [e]
    nlinarith [((between b x).mp s).2]
  have g (x : Space) (s : x ∈ slab) : E x ∈ slab := by
    rw [between b]
    exact ⟨by rw [e]; exact mul_nonneg t.le ((between b _).mp s).1,
      (j x s).le.trans (l.trans h)⟩
  have z : IsClosed slab := isClosed_Icc.preimage level
  let C : Chart b := {
    e := E.toOpenPartialHomeomorph
    domain := fun _ _ => trivial
    closed := E.isClosedMap _ z
    inside := fun x s => ⟨g x s,(j _ s).trans_le (l.trans h)⟩
    side := fun x _ n => by
      change depth b (E x) < 0
      rw [e]
      exact mul_neg_of_pos_of_neg t n
    fixed := fun x a => by
      change E x = x
      refine coord (b:=b) ?_ ?_ <;> try rfl
      rw [e,a,mul_zero] }
  exact ⟨⟨C,fun x s => u _ (g _ s) ((j _ s).le.trans l),
    fun x s => v _ (g _ s) ((j _ s).le.trans l),fun x s n => (j x s).not_ge (q _ n)⟩⟩

end Straighten
end
end JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene
