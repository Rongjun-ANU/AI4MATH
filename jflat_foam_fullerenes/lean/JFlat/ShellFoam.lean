/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellSlabHom

/-! The ordinary local models and the PL conditions cut out a smaller
collection of arrows. The marked supports have distinct regular dots. -/

namespace JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab
noncomputable section
open Set Topology
open JFlat.PL (Space Plane atLevel xy)
open JFlat.Disk.Spherical.Fixed (Components atom transfer transfer_at)
open JFlat.Disk.Spherical.Fixed.Ordinary.Cellular
open Sweep
open scoped Classical
variable {S Z T U : Set Space} {P : Prescribed.Diagram} {W : Set Plane}
  {A B : Representative P W} {K : Type} [Field K]

open Filter
open Local (Ordinary)
namespace Scene
variable {x : Space} {F G J L : WebEnd} {a c : Scene} {r t : ℝ}

theorem carry (p : Ordinary S Z x) (e : Space ≃ₜ Space)
    (m : ∀ᶠ y in 𝓝 x, y ∈ S ↔ e y ∈ T) (n : x ∈ Z ↔ e x ∈ U) :
    Ordinary T U (e x) := by
  rcases p with ⟨r,h|h⟩|⟨r,h|h⟩
  · exact .inl ⟨mt n.mpr r,.inl (h.local_map e m)⟩
  · exact .inl ⟨mt n.mpr r,.inr (h.local_map e m)⟩
  · exact .inr ⟨n.mp r,.inl (h.local_map e m)⟩
  · exact .inr ⟨n.mp r,.inr (h.local_map e m)⟩

structure Foam (a : Scene) : Prop where
  flat : PL.Polyhedral a.body
  wires : Wires a.seam
  internal : a.seam ⊆ a.body
  ordinary : ∀ x ∈ a.body, PL.up x ∈ Ioo (0:ℝ) 1 → Ordinary a.body a.seam x
  distinct : a.dots.Nodup

theorem level : Continuous PL.up := by unfold PL.up; fun_prop

theorem in_slab (h : PL.up x ∈ Ioo (0:ℝ) 1) : ∀ᶠ y in 𝓝 x, y ∈ slab := by
  filter_upwards [level.continuousAt (isOpen_Ioo.mem_nhds h)] with y e
  exact ⟨e.1.le,e.2.le⟩

theorem actual (A : Representative P W) : Foam (scene A) := by
  obtain ⟨F,G,e⟩ := A.extension
  refine ⟨e.shape,e.axes,?_,?_,A.distinct.map Subtype.val_injective⟩
  · change A.seams ⊆ A.support
    rw [← e.body,← e.cut]
    exact inter_subset_inter e.singular Subset.rfl
  · change ∀ x ∈ A.support, PL.up x ∈ Ioo (0:ℝ) 1 → Ordinary A.support A.seams x
    rw [← e.body,← e.cut]
    intro x h m
    apply carry (e.neighborhoods x h.1) (Homeomorph.refl _)
    · filter_upwards [in_slab m] with y t
      exact (and_iff_left t).symm
    · exact (and_iff_left h.2).symm

theorem prism {D : Set Plane} (k : PL.Polygonal D) : PL.Polyhedral (bandAt D) := by
  have e : bandAt D = PL.liftSet atLevel D := by
    ext y
    constructor
    · rintro ⟨m,p⟩
      exact ⟨_,p,PL.up y,m,rfl⟩
    · rintro ⟨u,p,h,q,rfl⟩
      exact ⟨q,p⟩
  rw [e]
  exact PL.prism k

theorem columns {D : Set Plane} (k : D.Finite) : Wires (bandAt D) := by
  induction D,k using Set.Finite.induction_on with
  | empty =>
    rw [show bandAt ∅ = ∅ by ext; simp [bandAt]]
    exact .nil
  | @insert p D _ _ ih =>
    have f (s : ℝ) : PL.Cone.ray (atLevel p 0) (atLevel p 1) s = atLevel p s := by
      ext <;> simp [PL.Cone.ray,atLevel] <;> ring
    have h : bandAt (insert p D) = Between (atLevel p 0) (atLevel p 1) ∪ bandAt D := by
      ext x
      constructor
      · rintro ⟨m,l⟩
        rcases mem_insert_iff.mp l with rfl|e
        · exact .inl ⟨PL.up x,m,f _⟩
        exact .inr ⟨m,e⟩
      · rintro (⟨s,t,rfl⟩|⟨m,t⟩)
        · rw [f]; exact ⟨t,mem_insert _ _⟩
        · exact ⟨m,mem_insert_of_mem _ t⟩
    rw [h]
    exact .cons ⟨_,_,rfl⟩ ih

def slideBy (t : ℝ) : Space ≃ₜ Space where
  toFun x := atLevel (xy x) (PL.up x+t)
  invFun x := atLevel (xy x) (PL.up x-t)
  left_inv x := by simp [atLevel,xy,PL.up]
  right_inv x := by simp [atLevel,xy,PL.up]
  continuous_toFun := by unfold PL.up atLevel xy; fun_prop
  continuous_invFun := by unfold PL.up atLevel xy; fun_prop

theorem tube_ordinary (A : Representative P W) (h : x ∈ bandAt (Prescribed.view P all))
    (m : PL.up x ∈ Ioo (0:ℝ) 1) :
    Ordinary (bandAt (Prescribed.view P all)) (bandAt W) x := by
  obtain ⟨F,G,e⟩ := A.extension
  let v := atLevel (xy x) 1
  have z : PL.up v ∈ Ioo (3/4:ℝ) (5/4) := by change (1:ℝ) ∈ _; norm_num
  let j := slideBy (PL.up x-1)
  have eq : j v = x := by
    change atLevel (xy x) (1+(PL.up x-1)) = x
    rw [show 1+(PL.up x-1) = PL.up x by ring]
    rfl
  have a := e.neighborhoods v ((e.upper v z).mpr h.2)
  suffices p : Ordinary (bandAt (Prescribed.view P all)) (bandAt W) (j v) by rwa [eq] at p
  apply carry a j
  · have b : ∀ᶠ y in 𝓝 v, j y ∈ slab := j.continuous.continuousAt (in_slab (eq.symm ▸ m))
    filter_upwards [level.continuousAt (isOpen_Ioo.mem_nhds z),b] with y i k
    exact (e.upper _ i).trans (and_iff_right k).symm
  · have u : j v ∈ slab := eq.symm ▸ h.1
    exact (e.ends _ z).trans (and_iff_right u).symm

theorem boundary (A : Representative P W) (p : Prescribed.Plan P) (g : W.Finite) :
    Foam (cylinder (webEnd P W)) := by
  obtain ⟨F,G,e⟩ := A.extension
  refine ⟨prism p.whole,columns g,?_,fun _ => tube_ordinary A,by simp [cylinder]⟩
  intro x m
  have y : PL.up (atLevel (xy x) 1) ∈ Ioo (3/4:ℝ) (5/4) := by change (1:ℝ) ∈ _; norm_num
  exact ⟨m.1,(e.upper _ y).mp (e.singular ((e.ends _ y).mpr m.2))⟩

theorem empty : Foam (cylinder emptyEnd) := by
  refine ⟨prism .empty,columns finite_empty,fun _ m => m,?_,by simp [cylinder]⟩
  intro x m
  exact m.2.elim

end Scene

end
end JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab

/-! Gluing through the two product collars. Near the middle plane the
stack agrees with a cylinder on the common boundary. -/

namespace JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab
noncomputable section
open Set Topology
open JFlat.PL (Space Plane atLevel xy)
open JFlat.Disk.Spherical.Fixed (Components atom transfer transfer_at)
open JFlat.Disk.Spherical.Fixed.Ordinary.Cellular
open Sweep
open scoped Classical
variable {S Z T U : Set Space} {P : Prescribed.Diagram} {W : Set Plane}
  {A B : Representative P W} {K : Type} [Field K]

open Filter
open Local (Ordinary)
namespace Scene
variable {x : Space} {F G J L : WebEnd} {a c : Scene} {r t : ℝ}

theorem scaled (t : ℝ) (e : PL.Polyhedral S) : PL.Polyhedral (half t '' S) := by
  have h : (half t : Space → Space) = PL.axis (t/2) (1/2) := by
    funext x
    ext <;> simp [half,PL.axis,atLevel,xy,PL.up]
    ring
  rw [h]
  exact e.axis_image _ _

theorem wires_half (t : ℝ) (p : Wires S) : Wires (half t '' S) := by
  induction p with
  | nil => rw [image_empty]; exact .nil
  | cons q _ ih =>
    obtain ⟨x,y,rfl⟩ := q
    have e : half t '' Between x y = Between (half t x) (half t y) := by
      rw [Between,Between,image_image]
      exact EqOn.image_eq (fun s m => affine t x trivial y trivial s m)
    rw [image_union,e]
    exact .cons ⟨_,_,rfl⟩ ih

theorem dot_split (p : a.dots.Nodup) (q : c.dots.Nodup) : (a.stack c).dots.Nodup := by
  apply List.nodup_append.mpr
  refine ⟨p.map (half 0).injective,q.map (half 1).injective,?_⟩
  intro x m y k eq
  subst y
  obtain ⟨z,u,rfl⟩ := List.mem_map.mp m
  obtain ⟨y,v,e⟩ := List.mem_map.mp k
  have t := congrArg PL.up e
  rw [high,high] at t
  linarith [show PL.up z < 1 from (a.valid z u).2.2,show 0 < PL.up y from (c.valid y v).2.1]

theorem mid {L : Set Plane} (s : S ⊆ slab) (u : T ⊆ slab)
    (p : Collar true r S L) (q : Collar false t T L)
    (m : x ∈ slab) (lo : 1-r ≤ 2*PL.up x) (hi : 2*PL.up x ≤ 1+t) :
    x ∈ bandAt L ↔ x ∈ paste S T := by
  have h : 0 ≤ PL.up x ∧ PL.up x ≤ 1 := m
  constructor
  · intro k
    rcases le_total (2*PL.up x) 1 with i|i
    · have y : (half 0).symm x ∈ slab := by
        change PL.up ((half 0).symm x) ∈ Icc (0:ℝ) 1
        rw [low]
        exact ⟨by linarith,by linarith⟩
      refine .inl ⟨_,(p _ y ?_).mpr k.2,(half 0).apply_symm_apply _⟩
      simp only [depth,ite_true,low]
      linarith
    · have y : (half 1).symm x ∈ slab := by
        change PL.up ((half 1).symm x) ∈ Icc (0:ℝ) 1
        rw [low]
        exact ⟨by linarith,by linarith⟩
      refine .inr ⟨_,(q _ y ?_).mpr k.2,(half 1).apply_symm_apply _⟩
      change PL.up ((half 1).symm x) ≤ t
      rw [low]; linarith
  · intro e
    refine ⟨m,?_⟩
    rcases e with ⟨y,k,rfl⟩|⟨y,k,rfl⟩
    · rw [high] at lo
      exact (p _ (s k) (by change 1-PL.up y ≤ r; linarith)).mp k
    · rw [high] at hi
      exact (q _ (u k) (by change PL.up y ≤ t; linarith)).mp k

theorem middle (h : EdgeAt true a G) (k : EdgeAt false c G)
    (m : (PL.up x) = 1/2) :
    ∀ᶠ y in 𝓝 x, (y ∈ bandAt G.1 ↔ y ∈ paste a.body c.body) ∧
      (y ∈ bandAt G.2 ↔ y ∈ paste a.seam c.seam) := by
  obtain ⟨r,p,_,i,j⟩ := h
  obtain ⟨t,q,_,g,l⟩ := k
  have u : PL.up x ∈ Ioo ((1-r)/2) ((1+t)/2) := ⟨by linarith,by linarith⟩
  filter_upwards [in_slab (show PL.up x ∈ Ioo (0:ℝ) 1 from ⟨by linarith,by linarith⟩),
    level.continuousAt (isOpen_Ioo.mem_nhds u)] with y b d
  have lo : 1-r ≤ 2*PL.up y := by linarith [d.1]
  have hi : 2*PL.up y ≤ 1+t := by linarith [d.2]
  exact ⟨mid a.inside c.inside i g b lo hi,mid a.graph c.graph j l b lo hi⟩

theorem lower (u : T ⊆ slab) (m : PL.up x < 1) :
    x ∈ S ↔ half 0 x ∈ paste S T := by
  have n : half 0 x ∉ half 1 '' T := by
    rintro ⟨y,p,e⟩
    have h := congrArg PL.up e
    rw [high,high] at h
    linarith [show 0 ≤ PL.up y from (u p).1]
  simp only [paste,mem_union,n,or_false,(half 0).injective.mem_set_image]

theorem upper (s : S ⊆ slab) (m : 0 < PL.up x) :
    x ∈ T ↔ half 1 x ∈ paste S T := by
  have n : half 1 x ∉ half 0 '' S := by
    rintro ⟨y,p,e⟩
    have h := congrArg PL.up e
    rw [high,high] at h
    linarith [show PL.up y ≤ 1 from (s p).2]
  simp only [paste,mem_union,n,false_or,(half 1).injective.mem_set_image]

theorem Foam.stack (p : Foam a) (q : Foam c) (u : EdgeAt true a G) (v : EdgeAt false c G)
    (g : Foam (cylinder G)) : Foam (a.stack c) := by
  refine ⟨.join (scaled _ p.flat) (scaled _ q.flat),
    (wires_half _ p.wires).join (wires_half _ q.wires),?_,?_,dot_split p.distinct q.distinct⟩
  · exact union_subset_union (image_mono p.internal) (image_mono q.internal)
  · intro x e m
    by_cases h : PL.up x = 1/2
    · have j := middle u v h
      have t := g.ordinary x (j.self_of_nhds.1.mpr e) m
      exact carry t (Homeomorph.refl _) (j.mono (fun _ k => k.1)) j.self_of_nhds.2
    rcases e with ⟨y,r,rfl⟩|⟨y,r,rfl⟩
    · rw [high] at h m
      have k : PL.up y < 1 := by
        have i : PL.up y ≤ 1 := (a.inside r).2
        by_contra! o
        exact h (by linarith)
      refine carry (p.ordinary _ r ⟨by linarith [m.1],k⟩) (half 0) ?_ (lower c.graph k)
      filter_upwards [level.continuousAt (isOpen_Iio.mem_nhds (show PL.up y ∈ Iio (1:ℝ) from k))] with z t
      exact lower c.inside t
    · rw [high] at h m
      have k : 0 < PL.up y := by
        have i : 0 ≤ PL.up y := (c.inside r).1
        by_contra! o
        exact h (by linarith)
      refine carry (q.ordinary _ r ⟨k,by linarith [m.2]⟩) (half 1) ?_ (upper a.graph k)
      filter_upwards [level.continuousAt (isOpen_Ioi.mem_nhds (show PL.up y ∈ Ioi (0:ℝ) from k))] with z t
      exact upper a.inside t

end Scene

end
end JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab

/-! Ordinary PL arrows between collared boundaries. Their equality is
exactly the slab isotopy and facet slide relation. The same finite CW
structure contains the seams and the marked points. -/

namespace JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab
noncomputable section
open Set Topology
open JFlat.PL (Space Plane atLevel xy)
open JFlat.Disk.Spherical.Fixed (Components atom transfer transfer_at)
open JFlat.Disk.Spherical.Fixed.Ordinary.Cellular
open Sweep
open scoped Classical
variable {S Z T U : Set Space} {P : Prescribed.Diagram} {W : Set Plane}
  {A B : Representative P W} {K : Type} [Field K]

namespace Scene
open JFlat.PL.Cuts

theorem Foam.cellular {a : Scene} (h : Foam a) :
    ∃ C : CWComplex a.body, letI := C
    Regular a.body ∧ Part a.body a.seam 1 ∧ Part a.body {x | x ∈ a.dots} 0 := by
  have f : {x | x ∈ a.dots}.Finite := a.dots.finite_toSet
  obtain ⟨A,i⟩ := cut_pages h.flat
  obtain ⟨B,j⟩ := cut_wires h.wires
  obtain ⟨D,k⟩ := cut_points f
  let H := A ∪ B ∪ D
  have d : Layout H a.body :=
    ⟨(PL.Cone.uniform h.flat 0).1,i.finer (by intro r b; simp [H,b])⟩
  refine ⟨d.complex,d.regular,
    d.part h.internal (PL.Cone.uniform h.wires.poly 0).1.isClosed (j.finer ?_),
    d.part (fun x m => (a.valid x m).1.1) f.isClosed (k.finer ?_)⟩
  · intro r b; simp [H,b]
  · intro r b; simp [H,b]

/-- Only boundaries for which the straight cylinder has the required
local models are admitted. -/
def Obj := {F : WebEnd // Foam (cylinder F)}

variable {D E F G : Obj}

def Arrow (D E : Obj) := {f : Hom D.val E.val // ∃ a, Foam a ∧
    EdgeAt false a D.val ∧ EdgeAt true a E.val ∧ Quot.mk Related a = f.val}

def arrow (D E : Obj) (a : Scene) (u : Foam a)
    (p : EdgeAt false a D.val) (q : EdgeAt true a E.val) : Arrow D E :=
  ⟨⟨_,a,p,q,rfl⟩,a,u,p,q,rfl⟩

def identity (D : Obj) : Arrow D D :=
  ⟨ident D.val,cylinder D.val,D.property,tube _ _,tube _ _,rfl⟩

def comp (f : Arrow D E) (g : Arrow E F) : Arrow D F :=
  ⟨thenMap f.val g.val,by
    obtain ⟨a,h,p,q,i⟩ := f.property
    obtain ⟨c,k,u,v,j⟩ := g.property
    refine ⟨_,h.stack k q u E.property,p.bottom c,v.top a,?_⟩
    change Quot.mk Related (a.stack c) = compose f.val.val g.val.val
    rw [← i,← j,compose_mk]⟩

theorem identity_comp (f : Arrow D E) : comp (identity D) f = f :=
  Subtype.ext (left_id f.val)

theorem comp_identity (f : Arrow D E) : comp f (identity E) = f :=
  Subtype.ext (right_id f.val)

theorem comp_assoc (f : Arrow D E) (g : Arrow E F) (h : Arrow F G) :
    comp (comp f g) h = comp f (comp g h) :=
  Subtype.ext (then_assoc f.val g.val h.val)

theorem arrow_eq (a c : Scene) (u : Foam a) (v : Foam c)
    (p : EdgeAt false a D.val) (q : EdgeAt true a E.val)
    (r : EdgeAt false c D.val) (s : EdgeAt true c E.val) :
    arrow D E a u p q = arrow D E c v r s ↔ Related a c := by
  constructor
  · intro e
    exact (exact_iff (a:=a) (b:=c)).mp (congrArg (fun f : Arrow D E => f.val.val) e)
  · intro e
    exact Subtype.ext (Subtype.ext (Quot.sound e))

end Scene

def source : Scene.Obj := ⟨emptyEnd,Scene.empty⟩

def target (p : Prescribed.Plan P) (g : W.Finite) (A : Representative P W) : Scene.Obj :=
  ⟨webEnd P W,Scene.boundary A p g⟩

def embed (p : Prescribed.Plan P) (g : W.Finite) (A : Representative P W) :
    FullClass P W ↪ Scene.Arrow source (target p g A) where
  toFun X := ⟨asArrow X,by
    induction X using Quot.inductionOn with
    | _ B => exact ⟨_,Scene.actual B,(collared B).1,(collared B).2,rfl⟩⟩
  inj' := fun _ _ h => asArrow.injective (congrArg Subtype.val h)

theorem embed_eq (p : Prescribed.Plan P) (g : W.Finite) (A B : Representative P W) :
    embed p g A (Quot.mk full A) = embed p g A (Quot.mk full B) ↔ full A B :=
  Scene.arrow_eq (D:=source) (E:=target p g A) _ _ (Scene.actual A) (Scene.actual B)
    (collared A).1 (collared A).2 (collared B).1 (collared B).2

theorem well_defined (t : HomeoEuler) (p : Prescribed.Plan P) (g : W.Finite)
    (A B : Representative P W)
    (e : embed p g A (Quot.mk full A) = embed p g A (Quot.mk full B))
    (w : Web) (c : Paint) (s : Specialization K) :
    A.value w c s = B.value w c s :=
  full_invariant t ((embed_eq p g A B).mp e) w c s

end
end JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab
