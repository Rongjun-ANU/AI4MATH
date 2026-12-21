import Toroidal.CollarDuality

/-! Uniqueness of the mod-two Thom class of a bicollared curve in degree one.
A relative cocycle is determined, modulo a relative coboundary, by its values
on the normal intervals. The proof uses subdivisions of individual paths. -/
namespace Toroidal.ThomUniqueness
open CategoryTheory Cellular SingularCurves SingularCup CollarIntersection Convexity Set
open scoped Simplicial
noncomputable section

private abbrev I := unitInterval
variable {S : TopCat.{0}}
abbrev ev (α : Cochain S 1) (p : C(I,S)) := α (CollarDuality.edge p)
def segment (a b : I) : C(I,I) :=
  ⟨Icc.convexComb a b, Icc.continuous_convexComb_prod.comp
    (continuous_const.prodMk (continuous_const.prodMk continuous_id))⟩

private theorem const_zero (δ : Cochain S 1) (hd : Closed δ) (x : S) :
    ev δ (ContinuousMap.const I x)=0 := by
  let t : (Sing S) _⦋2⦌ := (S.toSSetObjEquiv _).symm (ContinuousMap.const (StdSimplex ℝ (Fin 3)) x)
  have face (i : Fin 3) : (Sing S).δ i t=CollarDuality.edge (ContinuousMap.const I x) := by
    apply (S.toSSetObjEquiv _).injective
    ext z
    rfl
  simpa only [face,sub_self,zero_add] using hd t

/-- A two-simplex identity with arbitrary real break points of a path.
The break points can occur at either endpoint or in either order. -/
theorem split_path (δ : Cochain S 1) (hd : Closed δ) (p : C(I,S)) (a b c : I) :
    ev δ (p.comp (segment a c)) =
    ev δ (p.comp (segment a b)) + ev δ (p.comp (segment b c)) := by
  let F : C(I×I,S) := ⟨fun z => p (Icc.convexComb a (Icc.convexComb b c z.2) z.1),by fun_prop⟩
  have sq := CollarDuality.square_boundary δ hd F
  have top : (⟨fun t => F (t,1),by fun_prop⟩ : C(I,S))=p.comp (segment a c) := by
    ext t; change p (Icc.convexComb a (Icc.convexComb b c 1) t)=_; rw [Icc.convexComb_one]; rfl
  have bottom : (⟨fun t => F (t,0),by fun_prop⟩ : C(I,S))=p.comp (segment a b) := by
    ext t; change p (Icc.convexComb a (Icc.convexComb b c 0) t)=_; rw [Icc.convexComb_zero]; rfl
  have right : (⟨fun t => F (1,t),by fun_prop⟩ : C(I,S))=p.comp (segment b c) := by
    ext t; change p (Icc.convexComb a _ 1)=_; rw [Icc.convexComb_one]; rfl
  have left : (⟨fun t => F (0,t),by fun_prop⟩ : C(I,S))=ContinuousMap.const I (p a) := by
    ext t; change p (Icc.convexComb a _ 0)=_; rw [Icc.convexComb_zero]; rfl
  rw [top,bottom,right,left] at sq
  change ev δ _-ev δ _=ev δ _-ev δ _ at sq
  rw [const_zero δ hd,sub_zero] at sq
  linear_combination sq

private theorem local_to_global (δ : Cochain S 1) (hd : Closed δ) (v : S → F₂)
    (U : Bool → Set S) (op : ∀ i, IsOpen (U i)) (cover : ∀ x, ∃ i, x∈U i)
    (local_value : ∀ (p : C(I,S)) i, (∀ t, p t∈U i) → ev δ p=v (p 1)-v (p 0)) :
    ∀ p : C(I,S), ev δ p=v (p 1)-v (p 0) := by
  intro p
  let A (i : Bool) := p ⁻¹' U i
  have all : univ ⊆ ⋃ i, A i := by
    intro x _; obtain ⟨i,hi⟩ := cover (p x); exact mem_iUnion.mpr ⟨i,hi⟩
  obtain ⟨t,start,mono,⟨n,finish⟩,small⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval (fun i => (op i).preimage p.continuous) all
  have step (k : ℕ) : ev δ (p.comp (segment (t k) (t (k+1))))=v (p (t (k+1)))-v (p (t k)) := by
    obtain ⟨i,hi⟩ := small k
    have inside (u : I) : segment (t k) (t (k+1)) u∈Icc (t k) (t (k+1)) := by
      exact ⟨Icc.le_convexComb (mono (Nat.le_succ k)) u,Icc.convexComb_le (mono (Nat.le_succ k)) u⟩
    have value := local_value (p.comp (segment (t k) (t (k+1)))) i (fun u => hi (inside u))
    simpa [segment] using value
  have cumulative (k : ℕ) : ev δ (p.comp (segment (t 0) (t k)))=v (p (t k))-v (p (t 0)) := by
    induction k with
    | zero =>
      have point : p.comp (segment (t 0) (t 0))=ContinuousMap.const I (p (t 0)) := by
        ext u; simp [segment]
      rw [point,const_zero δ hd,sub_self]
    | succ k ih =>
      rw [split_path δ hd p (t 0) (t k) (t (k+1)),ih,step]
      abel
  have out := cumulative n
  rw [start,finish n le_rfl] at out
  have full : p.comp (segment 0 1)=p := by ext u; simp [segment]
  rwa [full] at out

variable {B : Type} [TopologicalSpace B] (C : Collar B S)

/-- A relative representative vanishes on every singular edge off the
core and takes value one across each full normal interval. -/
def Normalized (α : Cochain S 1) : Prop :=
  (∀ s, (∀ t, S.toSSetObjEquiv _ s t∉C.core) → α s=0) ∧
  (∀ b, ev α ⟨fun t => C.chart (b,t),C.embedded.continuous.comp (continuous_const.prodMk continuous_id)⟩=1)

def vertical (b : B) : C(I,S) :=
  ⟨fun t => C.chart (b,t),C.embedded.continuous.comp (continuous_const.prodMk continuous_id)⟩

theorem at_core (b : B) (u : I) :
    C.chart (b,u)∈C.core ↔ u=CollarDuality.center := by
  constructor
  · rintro ⟨a,h⟩
    exact (congrArg Prod.snd (C.embedded.injective h)).symm
  · rintro rfl; exact ⟨b,rfl⟩

private theorem core_closed : IsClosed C.core := by
  let middle := (Prod.snd : B × I → I) ⁻¹' {CollarDuality.center}
  have h : IsClosed middle := isClosed_singleton.preimage continuous_snd
  have image : C.chart '' middle=C.core := by
    ext x; constructor
    · rintro ⟨⟨b,t⟩,ht,rfl⟩
      exact (at_core C b t).2 ht
    · rintro ⟨b,rfl⟩; exact ⟨(b,CollarDuality.center),rfl,rfl⟩
  rw [←image]; exact C.embedded.isClosedMap _ h

/-- On the collar every such cocycle has a primitive. Its lower and upper
values differ by exactly its value on a full normal interval. -/
theorem collar_primitive (δ : Cochain S 1) (hd : Closed δ) (k : F₂)
    (off : ∀ (p : C(I,S)), (∀ t, p t∉C.core) → ev δ p=0)
    (fiber : ∀ b, ev δ (vertical C b)=k) :
    ∃ v : S → F₂,
      (∀ b t, t≠CollarDuality.center →
        v (C.chart (b,t))=if CollarDuality.center<t then k else 0) ∧
      (∀ x, x∉range C.chart → v x=0) ∧
      ∀ (p : C(I,S)), (∀ t, p t∈range C.chart) → ev δ p=v (p 1)-v (p 0) := by
  classical
  let startValue (z : B×I) := ev δ ((vertical C z.1).comp (segment 0 z.2))
  have side (z : B×I) (hz : z.2≠CollarDuality.center) :
      startValue z=(if CollarDuality.center<z.2 then k else 0) := by
    rcases lt_or_gt_of_ne hz with lo|hi
    · rw [ite_eq_right lo.not_gt]
      apply off; intro t core
      have eq := (at_core C _ _).1 core
      have bounds : Icc.convexComb 0 z.2 t ∈ Icc 0 z.2 := by
        exact ⟨Icc.le_convexComb bot_le t,Icc.convexComb_le bot_le t⟩
      exact (not_le_of_gt lo) (eq ▸ bounds.2)
    · rw [ite_eq_left hi]
      have last : ev δ ((vertical C z.1).comp (segment z.2 1))=0 := by
        apply off; intro t core
        have eq := (at_core C _ _).1 core
        have bounds : Icc.convexComb z.2 1 t ∈ Icc z.2 1 := by
          exact ⟨Icc.le_convexComb le_top t,Icc.convexComb_le le_top t⟩
        exact (not_le_of_gt hi) (eq ▸ bounds.1)
      have full : (vertical C z.1).comp (segment 0 1)=vertical C z.1 := by ext u; simp [segment]
      have split := split_path δ hd (vertical C z.1) 0 z.2 1
      rw [full,fiber,last,add_zero] at split
      exact split.symm
  let v (x : S) := if h : x∈range C.chart then startValue h.choose else 0
  have at_chart (z : B×I) : v (C.chart z)=startValue z := by
    have h : C.chart z∈range C.chart := mem_range_self _
    exact (dite_eq_left h).trans (congrArg startValue (C.embedded.injective h.choose_spec))
  refine ⟨v,fun b t ht => (at_chart _).trans (side _ ht),fun _ h => dite_eq_right h,?_⟩
  intro p inside
  let e := C.embedded.isEmbedding.toHomeomorph
  let q : C(I,B×I) := (↑e.symm : C(range C.chart,B×I)).comp
    ⟨fun t => ⟨p t,inside t⟩,p.continuous.subtype_mk _⟩
  have chart_q (t : I) : C.chart (q t)=p t := congrArg Subtype.val (e.apply_symm_apply ⟨p t,inside t⟩)
  let F : C(I×I,S) := ⟨fun z => C.chart ((q z.1).1,Icc.convexComb 0 (q z.1).2 z.2),
    C.embedded.continuous.comp (by fun_prop)⟩
  have sq := CollarDuality.square_boundary δ hd F
  have top : (⟨fun t => F (t,1),by fun_prop⟩ : C(I,S))=p := by
    ext t; change C.chart (_ ,Icc.convexComb 0 (q t).2 1)=_; rw [Icc.convexComb_one]; exact chart_q t
  have bottom : ev δ ⟨fun t => F (t,0),by fun_prop⟩=0 := by
    apply off; intro t h
    obtain eq := (at_core C _ _).1 h
    rw [Icc.convexComb_zero] at eq
    have ne : (0:I)≠CollarDuality.center := fun h => by
      have hh := congrArg Subtype.val h
      norm_num [CollarDuality.center] at hh
    exact ne eq
  rw [top] at sq
  change ev δ p - ev δ _=startValue (q 1)-startValue (q 0) at sq
  rw [bottom,sub_zero,←at_chart,←at_chart,chart_q,chart_q] at sq
  exact sq

/-- The difference is a coboundary of a potential which is itself zero
off the core. This proves uniqueness already in relative cohomology. -/
theorem relative_primitive (α β : Cochain S 1) (ha : Closed α) (hb : Closed β)
    (a : Normalized C α) (b : Normalized C β) :
    ∃ v : S → F₂, (∀ x, x∉C.core → v x=0) ∧
      ∀ s, α s-β s=v (S.toSSetObjEquiv _ s (.single 1))-v (S.toSSetObjEquiv _ s (.single 0)) := by
  classical
  let δ : Cochain S 1 := fun s => α s-β s
  have hd : Closed δ := by intro s; dsimp [δ]; linear_combination ha s - hb s
  have off (p : C(I,S)) (outside : ∀ t, p t∉C.core) : ev δ p=0 := by
    have miss : ∀ z, S.toSSetObjEquiv _ (CollarDuality.edge p) z∉C.core := fun z => outside (StdSimplex.homeomorphI z)
    exact sub_eq_zero.mpr ((a.1 _ miss).trans (b.1 _ miss).symm)
  have fiber (u : B) : ev δ (vertical C u)=0 := sub_eq_zero.mpr ((a.2 u).trans (b.2 u).symm)
  obtain ⟨v,side,outside,in_chart⟩ := collar_primitive C δ hd 0 off fiber
  have outside_value (x : S) (miss : x∉C.core) : v x=0 := by
    by_cases h : x∈range C.chart
    · obtain ⟨⟨u,t⟩,rfl⟩ := h
      simpa using side u t (fun eq => miss ((at_core C u t).2 eq))
    · exact outside x h
  let U : Bool → Set S := fun i => if i then interior (range C.chart) else C.coreᶜ
  have op (i) : IsOpen (U i) := by cases i; exact (core_closed C).isOpen_compl; exact isOpen_interior
  have covers (x : S) : ∃ i, x∈U i := by
    by_cases h : x∈C.core
    · obtain ⟨u,rfl⟩ := h
      exact ⟨true,C.inside u CollarDuality.center (by norm_num [CollarDuality.center]) (by norm_num [CollarDuality.center])⟩
    · exact ⟨false,h⟩
  have each (p : C(I,S)) (i : Bool) (h : ∀ t, p t∈U i) : ev δ p=v (p 1)-v (p 0) := by
    cases i
    · rw [off p h,outside_value _ (h 1),outside_value _ (h 0),sub_self]
    · exact in_chart p (fun t => interior_subset (h t))
  refine ⟨v,outside_value,fun s => ?_⟩
  let p := (S.toSSetObjEquiv _ s).comp (↑StdSimplex.homeomorphI.symm : C(I,StdSimplex ℝ (Fin 2)))
  have same : CollarDuality.edge p=s := by
    apply (S.toSSetObjEquiv _).injective; ext t
    change S.toSSetObjEquiv _ s (StdSimplex.homeomorphI.symm (StdSimplex.homeomorphI t))=_
    rw [Homeomorph.symm_apply_apply]
  have eq := local_to_global δ hd v U op covers each p
  change δ (CollarDuality.edge p)=_ at eq
  rw [same] at eq
  have p₀ : p 0=S.toSSetObjEquiv _ s (.single 0) := by
    change S.toSSetObjEquiv _ s (StdSimplex.homeomorphI.symm 0)=_
    rw [←StdSimplex.homeomorphI_single_zero,Homeomorph.symm_apply_apply]
  have p₁ : p 1=S.toSSetObjEquiv _ s (.single 1) := by
    change S.toSSetObjEquiv _ s (StdSimplex.homeomorphI.symm 1)=_
    rw [←StdSimplex.homeomorphI_single_one,Homeomorph.symm_apply_apply]
  exact eq.trans (by rw [p₀,p₁])

/-- Existence and uniqueness on the entire ambient singular H₁ follow
from normal-interval normalization. No surface two-cycle is required. -/
theorem unique_normal_functional :
    ∃! L : H₁ S ⟶ R, ∃ (α : Cochain S 1) (ha : Closed α),
      Normalized C α ∧ L=IntersectionTrace.functional α ha := by
  obtain ⟨τ,hτ,off,fiber,same⟩ := RelativeIntersection.normalized_cocycle C
  have norm : Normalized C τ := ⟨off,fun b => fiber b _ (fun _ => rfl)⟩
  refine ⟨IntersectionTrace.functional _ (closed_winding C.normalMap),⟨τ,hτ,norm,same.symm⟩,?_⟩
  rintro L ⟨α,ha,a,rfl⟩
  obtain ⟨v,_,ends⟩ := relative_primitive C α τ ha hτ a norm
  exact (RelativeIntersection.functional_eq_of_endpoint_difference α τ ha hτ v ends).trans same

end
end Toroidal.ThomUniqueness
