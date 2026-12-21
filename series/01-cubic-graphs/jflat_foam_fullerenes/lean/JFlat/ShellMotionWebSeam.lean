/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellMotionWebWinding
import JFlat.ShellMotionWebTube

/-! The seam is intrinsic to the support of an ordinary foam.
The two singular models each contain a plane with an extra half-line
at its origin. The winding obstruction distinguishes these from the
two regular models. -/

namespace JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene
noncomputable section
open Set Topology Filter
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space Plane xy atLevel)
open scoped Classical

namespace Seam
open Winding (Planar pin)
open Local (Ordinary pages fan completeFour pair spike)
variable {S Z T U : Set Space} {x y : Space}

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A D : Set X} {B : Set Y} {z : X}

theorem pull {f : X → Y} (h : Planar B (f z)) (n : z ∈ A) (k : D ∈ 𝓝 z)
    (c : ContinuousOn f (D ∩ A)) (i : InjOn f (D ∩ A)) (m : MapsTo f (D ∩ A) B) :
    Planar A z := by
  obtain ⟨g,U,u,p,q⟩ := h
  obtain ⟨V,v,w⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    (c z ⟨mem_of_mem_nhds k,n⟩ u)
  have j : (V ∩ D) ∩ A ⊆ D ∩ A := fun _ a => ⟨a.1.2,a.2⟩
  have r : MapsTo f ((V ∩ D) ∩ A) (U ∩ B) :=
    fun _ a => ⟨w ⟨a.1.1,j a⟩,m (j a)⟩
  exact ⟨g ∘ f,V ∩ D,inter_mem v k,p.comp (c.mono j) r,q.comp (i.mono j) r⟩

theorem chart {i : X → B} (g : IsOpenEmbedding i) (p : X) :
    Planar B (i p).val ↔ Planar univ p := by
  let f := fun x => (i x).val
  have h : IsEmbedding f := IsEmbedding.subtypeVal.comp g.isEmbedding
  constructor
  · exact fun t => pull (f:=f) t trivial univ_mem h.continuous.continuousOn
      h.injective.injOn (fun x _ => (i x).2)
  intro t
  let _ : Nonempty X := ⟨p⟩
  let a := Function.invFun f
  have u : a (i p).val = p := Function.leftInverse_invFun h.injective _
  obtain ⟨U,o,r⟩ := isOpen_induced_iff.mp g.isOpen_range
  have k : U ∈ 𝓝 (i p).val := o.mem_nhds (show i p ∈ Subtype.val ⁻¹' U by
    rw [r]
    exact mem_range_self p)
  have j : EqOn (f ∘ a) id (U ∩ B) := by
    intro y m
    have b : (⟨y,m.2⟩ : B) ∈ range i := by rw [← r]; exact m.1
    obtain ⟨x,e⟩ := b
    exact Function.invFun_eq ⟨x,congrArg Subtype.val e⟩
  have c : ContinuousOn a (U ∩ B) := h.continuousOn_iff.mpr (continuous_id.continuousOn.congr j)
  have d : InjOn a (U ∩ B) :=
    fun _ m _ n e => (j m).symm.trans ((congrArg f e).trans (j n))
  exact pull (f:=a) (u.symm ▸ t) (i p).2 k c d (fun _ _ => trivial)

theorem neighborhood {y : Y} (h : Neighborhood S x B y) :
    Planar S x ↔ Planar B y := by
  obtain ⟨X,t,p,i,j,m,n,r,s⟩ := h
  rw [← r,← s,chart m,chart n]

theorem planar (A : Set Plane) (x : Plane) : Planar A x :=
  ⟨id,univ,univ_mem,continuous_id.continuousOn,Function.injective_id.injOn⟩

theorem chart_back {f : X → Y} (h : Planar B (f z)) (n : z ∈ A) (c : Continuous f)
    (i : InjOn f A) (m : MapsTo f A B) : Planar A z :=
  pull h n univ_mem c.continuousOn (i.mono inter_subset_right) (m.mono_left inter_subset_right)

def three (x : Space) : Axis := (x.1,max x.2.1 0,max (-x.2.1) 0,x.2.2)

theorem three_inj : Function.Injective three := by
  intro u v e
  have h := congrArg Local.flattenEdge e
  have k := congrArg (fun z : Axis => z.2.2.2) e
  simp [three,Local.flattenEdge] at h k
  exact Prod.ext h.1 (Prod.ext (by grind) k)

theorem three_maps : MapsTo three pin Local.pages := by
  intro u m
  refine ⟨trivial,?_⟩
  rcases m with h|⟨h,k⟩
  · change u.2.2 = 0 at h
    rcases le_total 0 u.2.1 with l|l
    · exact ⟨0,by simp,u.2.1,l,by simp [three,spoke,max_eq_left l,max_eq_right (neg_nonpos.mpr l),h]⟩
    exact ⟨1,by simp,-u.2.1,neg_nonneg.mpr l,
      by simp [three,spoke,max_eq_right l,max_eq_left (neg_nonneg.mpr l),h]⟩
  have z : u.2.1 = 0 := congrArg Prod.snd h
  exact ⟨2,by simp,u.2.2,k,by simp [three,z,spoke]⟩

theorem no_pages : ¬Planar Local.pages 0 := by
  intro h
  apply Winding.nonplanar
  apply chart_back (f:=three) _ (show (0:Space) ∈ pin from .inl rfl) (by unfold three; fun_prop) three_inj.injOn three_maps
  rw [show three 0 = 0 by ext <;> simp [three]]
  exact h

def four (x : Space) : Local.Vector :=
  spike 1 (max x.1 0 + x.2.2) + spike 2 (max (-x.1) 0 + x.2.2) +
    spike 3 (max x.2.1 0) + spike 4 (max (-x.2.1) 0)

def read (u : Local.Vector) : Space := (u 1-u 2,u 3-u 4,min (u 1) (u 2))

theorem four_inj : Function.Injective four := by
  apply Function.LeftInverse.injective (g:=read)
  intro x
  simp [read,four,spike]
  grind

theorem four_cont : Continuous four := by
  apply continuous_pi
  intro i
  simp only [four,Pi.add_apply,spike]
  split_ifs <;> fun_prop

theorem spike_zero (i : ℕ) : spike i 0 = 0 := by
  funext n
  simp [spike]

theorem four_maps : MapsTo four pin (Local.fan completeFour) := by
  intro u m
  rcases m with h|⟨h,k⟩
  · change u.2.2 = 0 at h
    rcases le_total 0 u.1 with l|l <;> rcases le_total 0 u.2.1 with r|r
    · exact ⟨(1,3),by simp [completeFour],u.1,u.2.1,l,r,by
        simp [four,Local.pair,h,max_eq_left l,max_eq_left r,max_eq_right (neg_nonpos.mpr l),
          max_eq_right (neg_nonpos.mpr r),spike_zero]⟩
    · exact ⟨(1,4),by simp [completeFour],u.1,-u.2.1,l,neg_nonneg.mpr r,by
        simp [four,Local.pair,h,max_eq_left l,max_eq_right r,max_eq_right (neg_nonpos.mpr l),
          max_eq_left (neg_nonneg.mpr r),spike_zero]⟩
    · exact ⟨(2,3),by simp [completeFour],-u.1,u.2.1,neg_nonneg.mpr l,r,by
        simp [four,Local.pair,h,max_eq_right l,max_eq_left r,max_eq_left (neg_nonneg.mpr l),
          max_eq_right (neg_nonpos.mpr r),spike_zero]⟩
    exact ⟨(2,4),by simp [completeFour],-u.1,-u.2.1,neg_nonneg.mpr l,neg_nonneg.mpr r,by
      simp [four,Local.pair,h,max_eq_right l,max_eq_right r,max_eq_left (neg_nonneg.mpr l),
        max_eq_left (neg_nonneg.mpr r),spike_zero]⟩
  have a : u.1 = 0 := congrArg Prod.fst h
  have z : u.2.1 = 0 := congrArg Prod.snd h
  exact ⟨(1,2),by simp [completeFour],u.2.2,u.2.2,k,k,by simp [four,Local.pair,a,z,spike_zero]⟩

theorem no_four : ¬Planar (Local.fan completeFour) 0 := by
  intro h
  apply Winding.nonplanar
  apply chart_back (f:=four) _ (show (0:Space) ∈ pin from .inl rfl) four_cont four_inj.injOn four_maps
  simpa [four,spike_zero] using h

theorem ordinary_mem (p : Ordinary S Z x) : x ∈ S := by
  rcases p with ⟨_,a|a⟩|⟨_,a|a⟩ <;> obtain ⟨X,t,p,i,j,_,_,h,_⟩ := a <;>
    exact h ▸ (i p).property

/-- A point of an ordinary foam is on its seam precisely when
its support has no continuous local injection into the plane. -/
theorem singular (p : Ordinary S Z x) : x ∈ Z ↔ ¬Planar S x := by
  rcases p with ⟨m,a|a⟩|⟨m,a|a⟩
  · exact iff_of_false m (not_not.mpr ((neighborhood a).mpr (planar _ _)))
  · exact iff_of_false m (not_not.mpr ((neighborhood a).mpr (planar _ _)))
  · exact iff_of_true m (mt (neighborhood a).mp no_pages)
  exact iff_of_true m (mt (neighborhood a).mp no_four)

theorem ambient_pull (e : OpenPartialHomeomorph Space Space)
    (m : x ∈ e.source) (h : ∀ᶠ y in 𝓝 x, y ∈ S ↔ e y ∈ T)
    (s : x ∈ S) (t : Planar T (e x)) : Planar S x := by
  let V := e.source ∩ {y | y ∈ S ↔ e y ∈ T}
  have u : V ∈ 𝓝 x := inter_mem (e.open_source.mem_nhds m) h
  have d : V ∩ S ⊆ e.source := fun _ a => a.1.1
  exact pull t s u (e.continuousOn.mono d) (e.injOn.mono d) (fun _ a => a.1.2.mp a.2)

/-- A local ambient homeomorphism of ordinary supports preserves
the seams. There is no seam hypothesis on the map. -/
theorem intrinsic (e : OpenPartialHomeomorph Space Space) (m : x ∈ e.source)
    (h : ∀ᶠ y in 𝓝 x, y ∈ S ↔ e y ∈ T) (p : Ordinary S Z x) (q : Ordinary T U (e x)) :
    x ∈ Z ↔ e x ∈ U := by
  rw [singular p,singular q]
  apply not_congr
  refine ⟨?_,ambient_pull e m h (ordinary_mem p)⟩
  intro a
  have n := e.map_source m
  apply ambient_pull e.symm n _ (ordinary_mem q)
  · rw [e.left_inv m]; exact a
  have j : ∀ᶠ z in 𝓝 (e x), e.symm z ∈ S ↔ e (e.symm z) ∈ T :=
    (e.continuousAt_symm n).eventually (by rwa [e.left_inv m])
  filter_upwards [j,e.open_target.mem_nhds n] with z i k
  rw [e.right_inv k] at i
  exact i.symm

theorem column {G : WebEnd} (g : Foam (cylinder G)) (m : xy x ∈ G.1) :
    Ordinary {y | xy y ∈ G.1} {y | xy y ∈ G.2} x := by
  let y := atLevel (xy x) (1/2)
  have u : PL.up y ∈ Ioo (0:ℝ) 1 := by change (1/2:ℝ) ∈ _; norm_num
  have t : y ∈ slab := ⟨u.1.le,u.2.le⟩
  let e := slideBy (PL.up x-1/2)
  have k : e y = x := by
    change atLevel (xy x) (1/2+(PL.up x-1/2)) = x
    rw [show 1/2+(PL.up x-1/2) = PL.up x by ring]
    rfl
  rw [← k]
  apply carry (g.ordinary y ⟨t,m⟩ u) e
  · filter_upwards [in_slab u] with z q
    exact and_iff_right q
  exact and_iff_right t

/-- The single support test in normalized product coordinates
determines the seam of an ordinary foam throughout the chart. -/
theorem product {G : WebEnd} (g : Foam (cylinder G)) (i : Z ⊆ S)
    (p : ∀ z ∈ S, Ordinary S Z z) (e : OpenPartialHomeomorph Space Space)
    (u : ∀ y ∈ e.source, e y ∈ S ↔ xy y ∈ G.1) :
    ∀ x ∈ e.source, e x ∈ Z ↔ xy x ∈ G.2 := by
  intro x m
  by_cases a : e x ∈ S
  · have h : ∀ᶠ y in 𝓝 x, y ∈ {z | xy z ∈ G.1} ↔ e y ∈ S := by
      filter_upwards [e.open_source.mem_nhds m] with z k
      exact (u _ k).symm
    exact (intrinsic e m h (column g ((u x m).mp a)) (p _ a)).symm
  refine iff_of_false (mt (@i _) a) (fun n => a ((u x m).mpr ?_))
  exact (g.internal (show atLevel (xy x) 0 ∈ (cylinder G).seam from
    ⟨⟨le_rfl,zero_le_one⟩,n⟩)).2

open Straighten (PairChart point point_depth)

/-- Use only the action of the chart on its base plane. The
empty product carries this coordinate change independently of the
foam whose sections will be computed. -/
def coordinates {b : Bool} (e : OpenPartialHomeomorph Space Space)
    (d : Straighten.plane b ⊆ e.source) (h : e '' Straighten.plane b = Straighten.plane b) :
    PairChart b (cylinder emptyEnd) emptyEnd :=
  ⟨e,d,h,by simp [emptyEnd,cylinder,bandAt],by simp [emptyEnd,cylinder,bandAt],
    by simp [emptyEnd,cylinder,bandAt]⟩

/-- The same result for charts preserving the cutting plane
setwise. Both the vertex test on the section and the product
condition on the seam follow from the body alone. -/
theorem product_setwise {G : WebEnd} {b : Bool} (g : Foam (cylinder G)) (i : Z ⊆ S)
    (p : ∀ z ∈ S, Ordinary S Z z) (e : OpenPartialHomeomorph Space Space)
    (d : Straighten.plane b ⊆ e.source) (h : e '' Straighten.plane b = Straighten.plane b)
    (s : ∀ x ∈ Straighten.plane b, x ∈ S ↔ xy x ∈ G.1)
    (u : ∀ x ∈ e.source, e x ∈ S ↔ e (point b x 0) ∈ S) :
    (∀ x ∈ Straighten.plane b, x ∈ Z ↔ xy x ∈ G.2) ∧
    (∀ x ∈ e.source, e x ∈ Z ↔ e (point b x 0) ∈ Z) := by
  let P := coordinates e d h
  let E := P.normalized.e
  have r (x : Space) : e (point b (P.reset x) 0) = point b x 0 := P.reset_base x
  have v (x : Space) (m : x ∈ E.source) : E x ∈ S ↔ xy x ∈ G.1 := by
    have k := u (P.reset x) m
    rw [r] at k
    exact k.trans (s _ (point_depth b x 0))
  have j := product g i p E v
  have t (x : Space) (m : x ∈ Straighten.plane b) : x ∈ Z ↔ xy x ∈ G.2 := by
    have k := j x (P.normalized.domain x m)
    change P.normalized.e x ∈ Z ↔ xy x ∈ G.2 at k
    rwa [P.normalized.fixed x m] at k
  refine ⟨t,?_⟩
  intro x m
  obtain ⟨y,rfl⟩ := P.reset.surjective x
  exact (j y m).trans (by rw [r]; exact (t _ (point_depth b y 0)).symm)

end Seam
end
end JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene
