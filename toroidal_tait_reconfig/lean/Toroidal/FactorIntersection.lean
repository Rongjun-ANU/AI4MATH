import Toroidal.ThomUniqueness

/-! Intersection with an entire bicolored factor using the original graph
paths. Only the side on which the third-colored arc leaves a vertex is
needed. No deformation of the graph or triangulation of the surface is used. -/
namespace Toroidal.FactorIntersection
open CategoryTheory Cellular Cellular.Rotation SingularCurves SingularCup CollarIntersection
open ThomUniqueness Convexity Set Topology
noncomputable section

private abbrev I := unitInterval
variable {S : TopCat.{0}} {B : Type} [TopologicalSpace B] (C : Collar B S)

def OnSide (upper : Bool) (x : S) : Prop :=
  ∃ b t, (if upper then CollarDuality.center<t else t<CollarDuality.center) ∧ C.chart (b,t)=x

/-- A witness reads the side strictly inside the edge, with the entire
segment between that point and the specified endpoint in the collar. -/
def EndSide (p : C(I,S)) (finish upper : Bool) : Prop :=
  ∃ z : I, z∈Ioo 0 1 ∧ OnSide C upper (p z) ∧
    ∀ t, (if finish then z≤t else t≤z) → p t∈range C.chart

private def bit (b : Bool) : F₂ := if b then 1 else 0

private theorem minus_eq (a b : F₂) : a-b=a+b := by revert a b; decide

private theorem in_open_segment {a b : I} (ha : a∈Ioo 0 1) (hb : b∈Ioo 0 1) (t : I) :
    segment a b t∈Ioo 0 1 := by
  exact (convex_Ioo (0:ℝ) 1) ha hb (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel 1 t.val)

private theorem interval_near_end (U : Set I) (op : IsOpen U) (finish : Bool)
    (member : (if finish then (1:I) else 0)∈U) :
    ∃ z∈Ioo (0:I) 1, ∀ t : I, (if finish then z≤t else t≤z) → t∈U := by
  obtain ⟨ε,hε,ball⟩ := Metric.isOpen_iff.mp op _ member
  let d := min (ε/2) (1/2)
  have pos : 0<d := lt_min (half_pos hε) (by norm_num)
  have small : d<ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have top : d≤1/2 := min_le_right _ _
  cases finish
  · refine ⟨⟨d,pos.le,by linarith⟩,⟨pos,by change d<1; linarith⟩,?_⟩
    intro t ht; apply ball
    change dist t.val (0:ℝ)<ε
    rw [Real.dist_eq,sub_zero,abs_of_nonneg t.property.1]
    exact lt_of_le_of_lt ht small
  · refine ⟨⟨1-d,by linarith,by linarith⟩,⟨by change 0<1-d; linarith,by change 1-d<1; linarith⟩,?_⟩
    intro t ht; apply ball
    change dist t.val (1:ℝ)<ε
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr t.property.2)]
    change 1-d≤t.val at ht
    linarith

private theorem inside_segment {a b t u : I} (finish : Bool)
    (ha : if finish then u≤a else a≤u) (hb : if finish then u≤b else b≤u) :
    if finish then u≤segment a b t else segment a b t≤u := by
  have between : segment a b t ∈ uIcc a b := by
    exact convex_uIcc (a:ℝ) b left_mem_uIcc right_mem_uIcc
      (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel 1 t.val)
  cases finish
  · exact between.2.trans (sup_le ha hb)
  · exact (le_inf ha hb).trans between.1

/-- An edge whose open part misses the central curve has a well-defined
side at each endpoint on the curve. It can return to the collar arbitrarily
often away from this endpoint. -/
theorem unique_end_side (p : C(I,S)) (finish : Bool)
    (on : p (if finish then 1 else 0)∈C.core)
    (miss : ∀ t∈Ioo (0:I) 1, p t∉C.core) : ∃! side, EndSide C p finish side := by
  classical
  let U := p ⁻¹' interior (range C.chart)
  have endpoint : (if finish then (1:I) else 0)∈U := by
    obtain ⟨b,hb⟩ := on
    change p _∈interior (range C.chart)
    rw [←hb]; exact C.inside b CollarDuality.center (by norm_num [CollarDuality.center]) (by norm_num [CollarDuality.center])
  obtain ⟨z,hz,close⟩ := interval_near_end U (isOpen_interior.preimage p.continuous) finish endpoint
  have reflSide (t : I) : (if finish then t≤t else t≤t) := by simp
  have inside (t) (h : if finish then z≤t else t≤z) : p t∈range C.chart := interior_subset (close t h)
  obtain ⟨⟨b,k⟩,hk⟩ := inside z (reflSide z)
  have ne : k≠CollarDuality.center := by
    intro e; exact miss z hz (hk ▸ (at_core C b k).2 e)
  let side := decide (CollarDuality.center<k)
  have selected : OnSide C side (p z) := by
    refine ⟨b,k,?_,hk⟩
    rcases lt_or_gt_of_ne ne with h|h
    · simp [side,h.not_gt,h]
    · simp [side,h]
  refine ⟨side,⟨z,hz,selected,inside⟩,?_⟩
  intro s witness
  obtain ⟨y,hy,sy,near⟩ := witness
  obtain ⟨α,hα,off,norm,_⟩ := RelativeIntersection.normalized_cocycle C
  have zero (q : C(I,S)) (outside : ∀ t, q t∉C.core) : ev α q=0 :=
    off _ (fun t => outside (StdSimplex.homeomorphI t))
  obtain ⟨v,at_side,_,within⟩ := collar_primitive C α hα 1 zero (fun b => norm b _ (fun _ => rfl))
  have value {s x} (h : OnSide C s x) : v x=bit s := by
    obtain ⟨u,t,ht,rfl⟩ := h
    cases s
    · change t<CollarDuality.center at ht; simpa [ht.not_gt,bit] using at_side u t ht.ne
    · change CollarDuality.center<t at ht; simpa [ht,bit] using at_side u t ht.ne'
  have strip (t : I) : p (segment y z t)∈range C.chart := by
    rcases le_total y z with hyz|hzy <;> cases finish
    · exact inside _ (inside_segment false hyz le_rfl)
    · exact near _ (inside_segment true le_rfl hyz)
    · exact near _ (inside_segment false le_rfl hzy)
    · exact inside _ (inside_segment true hzy le_rfl)
  have eval := within (p.comp (segment y z)) strip
  rw [zero (p.comp (segment y z)) (fun t => miss (segment y z t) (in_open_segment hy hz t))] at eval
  have same : v (p z)=v (p y) := sub_eq_zero.mp (by simpa [ThomUniqueness.segment] using eval.symm)
  have bits := (value sy).symm.trans (same.symm.trans (value selected))
  exact (show Function.Injective bit by decide) bits

private theorem end_value (α : Cochain S 1) (ha : Closed α) (v : S → F₂)
    (off : ∀ (p : C(I,S)), (∀ t, p t∉C.core) → ev α p=0)
    (sides : ∀ s x, OnSide C s x → v x=bit s)
    (within : ∀ (p : C(I,S)), (∀ t, p t∈range C.chart) → ev α p=v (p 1)-v (p 0))
    (p : C(I,S)) (miss : ∀ t∈Ioo (0:I) 1, p t∉C.core)
    {i j : Bool} (start : EndSide C p false i) (finish : EndSide C p true j) :
    ev α p=(v (p 0)+v (p 1))+(bit i+bit j) := by
  obtain ⟨a,ha',sa,first⟩ := start
  obtain ⟨b,hb',sb,last⟩ := finish
  have left := within (p.comp (segment 0 a)) (fun t => first _ (Icc.convexComb_le bot_le t))
  have right := within (p.comp (segment b 1)) (fun t => last _ (Icc.le_convexComb le_top t))
  have mid := off (p.comp (segment a b)) (fun t => miss _ (in_open_segment ha' hb' t))
  have full : p.comp (segment 0 1)=p := by ext t; simp [ThomUniqueness.segment]
  have eq := split_path α ha p 0 a 1
  rw [full,split_path α ha p a b 1,left,mid,right,zero_add] at eq
  simp only [ContinuousMap.comp_apply,ThomUniqueness.segment,ContinuousMap.coe_mk,
    Icc.convexComb_zero,Icc.convexComb_one,sides _ _ sa,sides _ _ sb,minus_eq] at eq
  rw [eq]; abel

variable {V E : Type} [Fintype V] [Fintype E] {M : Rotation V E}
local notation "ends" => Drawing.graphEnds M

/-- Read the positive cyclic successor of the forward core ray. The shared
color is up. At its outgoing end forward is up, and at its incoming end
forward is left. The unshared color flat can be on either side. -/
def positiveExit (frame : Equiv.Perm Dir) (outgoing : Bool) : Bool :=
  frame (next (frame.symm (if outgoing then .up else .left))) == .flat

private theorem exit_sign : ∀ (p : Equiv.Perm Dir) (o : Bool),
    bit (positiveExit p o)=bit (Ribbon.reverseBit p)+bit o := by decide

private def endSum (w : V → F₂) (e : E) := w (ends e false)+w (ends e true)

private theorem matching_sum (c : Tait M) (d : Dir) (w : V → F₂) :
    (∑ e, if c.color e=d then endSum (M:=M) w e else 0)=∑ v, w v := by
  classical
  let T := {e : E // c.color e=d}
  have eq := Equiv.sum_comp (c.matchingEnds d) w
  rw [Fintype.sum_prod_type] at eq
  change (∑ e : T, ∑ s : Bool, w (ends e.val s))=_ at eq
  simp only [Fintype.sum_bool,add_comm] at eq
  rw [←Finset.sum_filter]
  exact (Finset.sum_subtype (p:=fun e => c.color e=d) _ (fun e => by simp) (endSum (M:=M) w)).trans eq

/-- Choose which end of each shared edge is outgoing in the oriented
bicolored curve. This singles out one vertex of each matching pair. -/
def outgoing (c : Tait M) (orient : E → Bool) (v : V) : Bool :=
  let p := (c.matchingEnds .up).symm v
  p.2 == orient p.1.val

private theorem outgoing_sum (c : Tait M) (orient : E → Bool) :
    (∑ v,bit (outgoing c orient v))=(Fintype.card V/2 : ℕ) := by
  classical
  let T := {e : E // c.color e=.up}
  let e := c.matchingEnds .up
  have n := Fintype.card_congr e
  change Fintype.card (T × Bool)=Fintype.card V at n
  simp only [Fintype.card_prod,Fintype.card_bool] at n
  have halves : Fintype.card V/2=Fintype.card T := by omega
  rw [halves,←Equiv.sum_comp e (fun v => bit (outgoing c orient v)),Fintype.sum_prod_type]
  have one (p : T) : (∑ s,bit (outgoing c orient (e (p,s))))=1 := by
    simp only [outgoing,show c.matchingEnds .up=e from rfl,Equiv.symm_apply_apply,Fintype.sum_bool]
    cases orient p.val <;> decide
  simp_rw [one]; simp [T]

private theorem sum_of_exits (c : Tait M) (orient : E → Bool) :
    (∑ v,bit (positiveExit (c.frame v) (outgoing c orient v)))=c.parity := by
  simp_rw [exit_sign]
  rw [Finset.sum_add_distrib,outgoing_sum,c.formula,add_comm]; rfl

/-- For the original parametrized edges, the unique normalized normal
functional evaluates to the signature. The data describe one collar and
the geometric side of each departing edge in its positive cyclic order. -/
theorem signature (c : Tait M) (pt : V → S)
    (P : ∀ e, Path (pt (ends e false)) (pt (ends e true)))
    (embed : IsEmbedding (TopologicalGraph.realize ends pt P))
    (core : ∀ x, x∈C.core ↔ ∃ e, c.color e≠.flat ∧ x∈range (P e))
    (orient : E → Bool)
    (order : ∀ e, c.color e=.flat → ∀ s, EndSide C (P e).toContinuousMap s
      (positiveExit (c.frame (ends e s)) (outgoing c orient (ends e s))))
    (α : Cochain S 1) (ha : Closed α) (norm : Normalized C α) :
    IntersectionTrace.functional α ha ((Drawing.ofPaths M S pt P).curveClass (c.bicolored .left)) =
      (Fintype.card V/2 : ℕ)+∑ v, if Ribbon.reverseBit (c.frame v) then 1 else 0 := by
  classical
  have off (p : C(I,S)) (h : ∀ t, p t∉C.core) : ev α p=0 :=
    norm.1 _ (fun z => h (StdSimplex.homeomorphI z))
  obtain ⟨v,side,_,within⟩ := collar_primitive C α ha 1 off norm.2
  have sided (s x) (h : OnSide C s x) : v x=bit s := by
    obtain ⟨b,t,ht,rfl⟩ := h
    cases s
    · change t<CollarDuality.center at ht
      simpa [ht.not_gt,bit] using side b t ht.ne
    · change CollarDuality.center<t at ht
      simpa [ht,bit] using side b t ht.ne'
  let w (u : V) := v (pt u)
  let sign (u : V) := bit (positiveExit (c.frame u) (outgoing c orient u))
  have shared (e : E) (he : c.color e=.up) : ev α (P e).toContinuousMap=endSum (M:=M) w e := by
    have inside (t : I) := (core _).2 ⟨e,by rw [he]; decide,mem_range_self t⟩
    have h := within (P e).toContinuousMap (fun t => by obtain ⟨b,hb⟩ := inside t; exact ⟨_,hb⟩)
    simpa [endSum,w,minus_eq,add_comm] using h
  have separate (e : E) (he : c.color e=.flat) (t : I) (ht : t∈Ioo 0 1) : P e t∉C.core := by
    intro member
    obtain ⟨f,hf,u,meet⟩ := (core _).1 member
    have same : TopologicalGraph.edge ends e t=TopologicalGraph.edge ends f u := embed.injective meet.symm
    exact hf ((TopologicalGraph.interior_edge_label ends ht.1.ne' ht.2.ne same) ▸ he)
  have single (e : E) (he : c.color e=.flat) :
      ev α (P e).toContinuousMap=endSum (M:=M) w e + endSum (M:=M) sign e := by
    have h := end_value C α ha v off sided within (P e).toContinuousMap (separate e he)
      (order e he false) (order e he true)
    simpa [endSum,sign,w] using h
  rw [IntersectionTrace.eval_curve,←c.formula,←sum_of_exits c orient]
  have term (e : E) : (c.bicolored .left).val e * α ((Drawing.ofPaths M S pt P).path e) =
      (if c.color e=.up then endSum (M:=M) w e else 0)+
      (if c.color e=.flat then endSum (M:=M) w e else 0)+
      (if c.color e=.flat then endSum (M:=M) sign e else 0) := by
    change (if c.color e=.left then 0 else 1)*ev α (P e).toContinuousMap=_
    cases he : c.color e <;> simp [he,shared,single]
  simp_rw [term]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,matching_sum,matching_sum,matching_sum]
  change (∑ u,w u)+(∑ u,w u)+(∑ u,sign u)=∑ u,sign u
  rw [←two_nsmul,(show ∀ x : F₂, 2 • x=0 by decide),zero_add]

/-- The neighborhood data that a regular oriented embedding supplies for
one bicolored factor. The last field specifies a side of an actual arc. -/
structure Marking (c : Tait M) (pt : V → S)
    (P : ∀ e, Path (pt (ends e false)) (pt (ends e true))) where
  core : ∀ x, x∈C.core ↔ ∃ e, c.color e≠.flat ∧ x∈range (P e)
  orient : E → Bool
  order : ∀ e, c.color e=.flat → ∀ s, EndSide C (P e).toContinuousMap s
    (positiveExit (c.frame (ends e s)) (outgoing c orient (ends e s)))

def normalParity (c : Tait M) (D : Drawing M S) : F₂ :=
  IntersectionTrace.functional _ (closed_winding C.normalMap) (D.curveClass (c.bicolored .left))

theorem marked_parity (c : Tait M) (pt : V → S)
    (P : ∀ e, Path (pt (ends e false)) (pt (ends e true)))
    (embed : IsEmbedding (TopologicalGraph.realize ends pt P)) (data : Marking C c pt P) :
    normalParity C c (Drawing.ofPaths M S pt P)=c.parity := by
  obtain ⟨α,ha,off,fiber,same⟩ := RelativeIntersection.normalized_cocycle C
  unfold normalParity
  rw [←same,c.formula]
  exact signature C c pt P embed data.core data.orient data.order α ha ⟨off,fun b => fiber b _ (fun _ => rfl)⟩

/-- Once the two colorings have their marked collars, the graph signature
gives Kempe invariance directly, including when the chosen factor changes. -/
theorem marked_kempe {B' : Type} [TopologicalSpace B'] (C' : Collar B' S)
    (c g : Tait M) (pt : V → S) (P : ∀ e, Path (pt (ends e false)) (pt (ends e true)))
    (embed : IsEmbedding (TopologicalGraph.realize ends pt P)) (mc : Marking C c pt P) (mg : Marking C' g pt P)
    (r s : Dir) (inside : V → Bool) (sw : c.switchOn g r s inside) :
    normalParity C c (Drawing.ofPaths M S pt P)=normalParity C' g (Drawing.ofPaths M S pt P) := by
  rw [marked_parity C c pt P embed mc,marked_parity C' g pt P embed mg]
  exact c.kempe_invariant g r s inside sw

theorem marked_relative_signature {B' : Type} [TopologicalSpace B'] (C' : Collar B' S)
    (c g : Tait M) (pt : V → S) (P : ∀ e, Path (pt (ends e false)) (pt (ends e true)))
    (embed : IsEmbedding (TopologicalGraph.realize ends pt P)) (mc : Marking C c pt P) (mg : Marking C' g pt P) :
    (if normalParity C c (Drawing.ofPaths M S pt P)+normalParity C' g (Drawing.ofPaths M S pt P)=0 then (1:ℤ) else -1)=
      ∏ v, ((Equiv.Perm.sign (g.frame v*(c.frame v)⁻¹) : ℤˣ) : ℤ) := by
  rw [marked_parity C c pt P embed mc,marked_parity C' g pt P embed mg]
  exact c.relative_signature g

end
end Toroidal.FactorIntersection
