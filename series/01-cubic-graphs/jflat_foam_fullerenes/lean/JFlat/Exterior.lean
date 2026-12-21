/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.EulerCover
import JFlat.Polyhedra

/-! The exterior in a layer of a foam. A finite drawing may have
subdivision vertices. Closed strips meet precisely over common
endpoints. The height interval can collapse to a horizontal cut. -/
namespace JFlat.PL.Exterior
noncomputable section
open Set Topology JFlat.Disk.Spherical.Fixed.Ordinary.Cellular
open scoped Classical

abbrev Edge := Plane × Plane
abbrev Drawing := Finset Edge

def ends (e : Edge) : Finset Plane := {e.1,e.2}
def along (e : Edge) := line e.1 (e.2 - e.1)
def span (e : Edge) := along e '' Icc (0:ℝ) 1
def middle (e : Edge) := along e '' Ioo (0:ℝ) 1
def trace (E : Drawing) : Set Plane := {p | ∃ e ∈ E, p ∈ span e}
def vertices (E : Drawing) := E.biUnion ends

structure Embedded (E : Drawing) : Prop where
  nondeg : ∀ e ∈ E, e.1 ≠ e.2
  meet : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → ∀ p ∈ span e ∩ span f, p ∈ ends e

def tube (U : Set Plane) (a b : ℝ) : Set Space :=
  {x | xy x ∈ U ∧ up x ∈ Icc a b}

def param (e : Edge) (q : Plane) := atLevel (along e q.1) q.2

variable {E F : Drawing} {e f : Edge} {p : Plane} {a b : ℝ} {U V : Set Plane}

theorem Embedded.restrict (h : Embedded E) (s : F ⊆ E) : Embedded F :=
  ⟨fun e he => h.nondeg e (s he),fun e he f hf => h.meet e (s he) f (s hf)⟩

@[simp] theorem start (e : Edge) : along e 0 = e.1 := by
  simp [along,line]

@[simp] theorem finish (e : Edge) : along e 1 = e.2 := by
  simp [along,line]

theorem along_inj (n : e.1 ≠ e.2) : Function.Injective (along e) := by
  intro u v h
  simp only [along,line,Prod.mk.injEq,add_right_inj,Prod.fst_sub,Prod.snd_sub] at h
  by_contra d
  apply n
  apply Prod.ext
  · by_contra r
    exact d (mul_right_cancel₀ (sub_ne_zero.mpr (Ne.symm r)) h.1)
  · by_contra r
    exact d (mul_right_cancel₀ (sub_ne_zero.mpr (Ne.symm r)) h.2)

theorem endpoint (m : p ∈ ends e) : p ∈ span e := by
  simp only [ends,Finset.mem_insert,Finset.mem_singleton] at m
  rcases m with rfl|rfl
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,start e⟩
  · exact ⟨1,⟨zero_le_one,le_rfl⟩,finish e⟩

theorem middle_eq (n : e.1 ≠ e.2) : middle e = span e \ ↑(ends e) := by
  ext p
  constructor
  · rintro ⟨t,⟨l,h⟩,rfl⟩
    refine ⟨⟨_,⟨l.le,h.le⟩,rfl⟩,?_⟩
    simp only [Finset.mem_coe,ends,Finset.mem_insert,Finset.mem_singleton]
    rintro (a|a)
    · exact l.ne' (along_inj n (a.trans (start e).symm))
    · exact h.ne (along_inj n (a.trans (finish e).symm))
  · rintro ⟨⟨t,⟨l,h⟩,rfl⟩,d⟩
    refine ⟨t,⟨l.lt_of_ne ?_,h.lt_of_ne ?_⟩,rfl⟩ <;>
      intro k <;> subst t <;> exact d (by simp [ends])

theorem vertex_mem : p ∈ vertices E ↔ ∃ e ∈ E, p ∈ ends e := Finset.mem_biUnion

theorem trace_insert (e : Edge) (E : Drawing) :
    trace (insert e E) = span e ∪ trace E := by
  ext x
  simp [trace,or_and_right,exists_or]

theorem trace_empty : trace ∅ = ∅ := by ext; simp [trace]

theorem trace_polygonal (E : Drawing) : Polygonal (trace E) := by
  induction E using Finset.induction_on with
  | empty => rw [trace_empty]; exact .empty
  | @insert e E _ ih =>
    rw [trace_insert]
    exact .join (.segment e.1 (e.2-e.1)) ih

theorem trace_compact (E : Drawing) : IsCompact (trace E) := by
  induction E using Finset.induction_on with
  | empty => rw [trace_empty]; exact isCompact_empty
  | @insert e E _ ih =>
    rw [trace_insert]
    exact (isCompact_Icc.image (show Continuous (along e) by unfold along line; fun_prop)).union ih

theorem at_level (p : Plane) (z : ℝ) :
    atLevel p z ∈ tube U a b ↔ p ∈ U ∧ z ∈ Icc a b := Iff.rfl

theorem fiber {z : ℝ} (h : z ∈ Icc a b) (U : Set Plane) :
    {p | atLevel p z ∈ tube U a b} = U := by
  ext p
  exact and_iff_left h

theorem cut (U : Set Plane) (z : ℝ) : tube U z z = (fun p => atLevel p z) '' U := by
  ext x
  constructor
  · rintro ⟨m,lo,hi⟩
    exact ⟨_,m,by rw [le_antisymm lo hi]; rfl⟩
  · rintro ⟨u,m,rfl⟩
    exact ⟨m,le_rfl,le_rfl⟩

theorem tube_union (U V : Set Plane) (a b : ℝ) :
    tube (U ∪ V) a b = tube U a b ∪ tube V a b := by
  ext x
  simp only [tube,mem_ofPred_eq,mem_union,or_and_right]

theorem tube_inter (U V : Set Plane) (a b : ℝ) :
    tube U a b ∩ tube V a b = tube (U ∩ V) a b := by
  ext x
  simp only [tube,mem_ofPred_eq,mem_inter_iff]
  tauto

theorem tube_empty (a b : ℝ) : tube ∅ a b = ∅ := by ext; simp [tube]

theorem strips (E : Drawing) (a b : ℝ) :
    tube (trace E) a b = ⋃ e ∈ E, tube (span e) a b := by
  ext x
  rw [mem_iUnion₂]
  constructor
  · rintro ⟨⟨e,he,p⟩,t⟩
    exact ⟨e,he,p,t⟩
  · rintro ⟨e,he,p,t⟩
    exact ⟨⟨e,he,p⟩,t⟩

theorem Embedded.contact (h : Embedded E) (he : e ∈ E) (hf : f ∈ E) (d : e ≠ f)
    (a b : ℝ) :
    tube (span e) a b ∩ tube (span f) a b = tube ↑(ends e ∩ ends f) a b := by
  rw [tube_inter]
  congr 1
  ext x
  rw [Finset.mem_coe,Finset.mem_inter]
  exact ⟨fun m => ⟨h.meet _ he _ hf d x m,h.meet _ hf _ he d.symm x ⟨m.2,m.1⟩⟩,
    fun m => ⟨endpoint m.1,endpoint m.2⟩⟩

theorem tube_polyhedral (g : Polygonal U) (h : a ≤ b) : Polyhedral (tube U a b) := by
  have eq : tube U a b = axis a (b-a) '' liftSet atLevel U := by
    ext x
    constructor
    · rintro ⟨p,l,r⟩
      obtain ⟨t,m,q⟩ : ∃ t, unit t ∧ a + (b-a) * t = up x := by
        rcases h.eq_or_lt with e|d
        · exact ⟨0,⟨le_rfl,zero_le_one⟩,by rw [mul_zero,add_zero]; exact le_antisymm l (r.trans_eq e.symm)⟩
        have z := sub_pos.mpr d
        exact ⟨(up x-a)/(b-a),⟨div_nonneg (sub_nonneg.mpr l) z.le,
          (div_le_one z).mpr (sub_le_sub_right r a)⟩,by rw [mul_div_cancel₀ _ z.ne']; ring⟩
      exact ⟨_,⟨_,p,_,m,rfl⟩,congrArg (atLevel (xy x)) q⟩
    · rintro ⟨_,⟨u,p,t,m,rfl⟩,rfl⟩
      refine ⟨p,show a ≤ a + (b-a)*t from le_add_of_nonneg_right
        (mul_nonneg (sub_nonneg.mpr h) m.1),?_⟩
      change a + (b-a)*t ≤ b
      linarith only [mul_le_of_le_one_right (sub_nonneg.mpr h) m.2]
  rw [eq]
  exact (prism g).axis_image _ _

theorem param_cont (e : Edge) : Continuous (param e) := by
  unfold param atLevel along line
  fun_prop

theorem param_inj (n : e.1 ≠ e.2) : Function.Injective (param e) := by
  intro u v eq
  exact Prod.ext (along_inj n (congrArg xy eq)) (congrArg up eq)

theorem param_image (e : Edge) (I : Set ℝ) (a b : ℝ) :
    param e '' (I ×ˢ Icc a b) = tube (along e '' I) a b := by
  ext x
  constructor
  · rintro ⟨⟨u,z⟩,⟨i,h⟩,rfl⟩
    exact ⟨⟨_,i,rfl⟩,h⟩
  · rintro ⟨⟨u,i,m⟩,h⟩
    exact ⟨(u,up x),⟨i,h⟩,congrArg (fun p => atLevel p (up x)) m⟩

theorem connected_middle (e : Edge) (h : a ≤ b) :
    IsConnected (tube (middle e) a b) := by
  rw [middle,← param_image]
  exact ((isConnected_Ioo zero_lt_one).prod (isConnected_Icc h)).image _ (param_cont e).continuousOn

theorem connected_open (e : Edge) (h : a < b) :
    IsConnected (param e '' (Ioo (0:ℝ) 1 ×ˢ Ioo a b)) :=
  ((isConnected_Ioo zero_lt_one).prod (isConnected_Ioo h)).image _ (param_cont e).continuousOn

theorem surface_range (E : Drawing) (a b : ℝ) :
    range (fun q : trace E × Icc a b => atLevel q.1.val q.2.val) = tube (trace E) a b := by
  ext x
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨q.1.property,q.2.property⟩
  · rintro ⟨p,h⟩
    exact ⟨(⟨_,p⟩,⟨_,h⟩),rfl⟩

def surface (E : Drawing) (a b : ℝ) : Surface :=
  letI : CompactSpace (trace E) := isCompact_iff_compactSpace.mp (trace_compact E)
  { Dom := trace E × Icc a b
    pt q := atLevel q.1.val q.2.val
    cont := by unfold atLevel; fun_prop
    inj := fun _ _ h => Prod.ext (Subtype.ext (congrArg xy h)) (Subtype.ext (congrArg up h)) }

theorem surface_spec (E : Drawing) (h : a ≤ b) :
    IsClosedEmbedding (surface E a b).pt ∧
    range (surface E a b).pt = tube (trace E) a b ∧
    Polyhedral (range (surface E a b).pt) ∧
    ∀ z ∈ Icc a b, (surface E a b).slice z = trace E := by
  have t : range (surface E a b).pt = tube (trace E) a b := surface_range E a b
  refine ⟨(surface E a b).embedded,t,t.symm ▸ tube_polyhedral (trace_polygonal E) h,?_⟩
  intro z m
  change {p | atLevel p z ∈ range (surface E a b).pt} = _
  rw [t,fiber m]

def band (E : Drawing) (h : 0 < b) : Band (trace E) (trace E) b where
  toSurface := surface E 0 b
  positive := h
  level x := x.2.property
  bottom := (surface_spec E h.le).2.2.2 _ ⟨le_rfl,h.le⟩
  roof := (surface_spec E h.le).2.2.2 _ ⟨h.le,le_rfl⟩

theorem strip_block (e : Edge) (a b : ℝ) : Sweep.Block (tube (span e) a b) := by
  rw [span,← param_image]
  refine ⟨(isCompact_Icc.prod isCompact_Icc).image (param_cont e),?_⟩
  rintro _ ⟨x,⟨s,l⟩,rfl⟩ _ ⟨y,⟨t,r⟩,rfl⟩ u ⟨p,q⟩
  have rect {v w j k : ℝ} (m : v ∈ Icc j k) (n : w ∈ Icc j k) :
      (1-u)*v + u*w ∈ Icc j k := by
    have o := sub_nonneg.mpr q
    constructor
    · linarith only [mul_le_mul_of_nonneg_left m.1 o,mul_le_mul_of_nonneg_left n.1 p]
    · linarith only [mul_le_mul_of_nonneg_left m.2 o,mul_le_mul_of_nonneg_left n.2 p]
  refine ⟨((1-u)*x.1 + u*y.1,(1-u)*x.2 + u*y.2),⟨rect s t,rect l r⟩,?_⟩
  ext <;> simp [param,atLevel,along,line,Cone.ray] <;> ring

theorem strip_one (e : Edge) (h : a ≤ b) :
    Sweep.Measure 3 (Sweep.char (tube (span e) a b)) 1 := by
  have p := strip_block e a b
  exact Sweep.solid p.1 p.2 ⟨atLevel e.1 a,endpoint (by simp [ends,xy,atLevel]),le_rfl,h⟩

theorem strip_closure (e : Edge) (a b : ℝ) :
    closure (tube (middle e) a b) = tube (span e) a b := by
  apply Subset.antisymm
  · exact closure_minimal (fun _ m => ⟨image_mono Ioo_subset_Icc_self m.1,m.2⟩)
      (strip_block e a b).1.isClosed
  · rw [middle,span,← param_image,← param_image]
    have t := image_closure_subset_closure_image
      (s := Ioo (0:ℝ) 1 ×ˢ Icc a b) (param_cont e)
    rwa [closure_prod_eq,closure_Ioo zero_ne_one,isClosed_Icc.closure_eq] at t

theorem covered (E : Drawing) (a b : ℝ) : Sweep.Covered (tube (trace E) a b) := by
  induction E using Finset.induction_on with
  | empty => rw [trace_empty,tube_empty]; exact .nil
  | @insert e E _ ih =>
    rw [trace_insert,tube_union]
    exact .cons (strip_block _ _ _) ih

theorem column_one (p : Plane) (h : a ≤ b) :
    Sweep.Measure 3 (Sweep.char (tube {p} a b)) 1 := by
  have eq : span (p,p) = {p} := by
    ext q
    constructor
    · rintro ⟨u,_,rfl⟩
      simp [along,line]
    · rintro rfl
      exact ⟨0,⟨le_rfl,zero_le_one⟩,start _⟩
  rw [← eq]
  exact strip_one _ h

theorem columns (T : Finset Plane) (h : a ≤ b) :
    Sweep.Measure 3 (Sweep.char (tube ↑T a b)) T.card := by
  induction T using Finset.induction_on with
  | empty => rw [Finset.coe_empty,tube_empty]; simpa using Sweep.blank 3
  | @insert p T n ih =>
    have z : tube {p} a b ∩ tube ↑T a b = ∅ := by
      rw [tube_inter,singleton_inter_eq_empty.mpr n,tube_empty]
    have m := (column_one p h).union ih (z.symm ▸ Sweep.blank 3)
    rw [Finset.coe_insert,← singleton_union,tube_union,Finset.card_insert_of_notMem n]
    convert m using 1
    omega

theorem Embedded.cut_old (h : Embedded (insert e E)) (d : e ∉ E) :
    span e ∩ trace E = ↑(ends e ∩ vertices E) := by
  ext x
  rw [Finset.mem_coe,Finset.mem_inter,vertex_mem]
  constructor
  · rintro ⟨p,f,hf,q⟩
    have ne : e ≠ f := fun eq => d (eq.symm ▸ hf)
    have u := Finset.mem_insert_self e E
    have v : f ∈ insert e E := Finset.mem_insert_of_mem hf
    exact ⟨h.meet _ u _ v ne x ⟨p,q⟩,f,hf,h.meet _ v _ u ne.symm x ⟨q,p⟩⟩
  · rintro ⟨p,f,hf,q⟩
    exact ⟨endpoint p,f,hf,endpoint q⟩

/-- Euler characteristic of every closed product, including a
single horizontal cross section. Subdivision vertices are counted. -/
theorem Embedded.measure (h : Embedded E) (l : a ≤ b) :
    Sweep.Measure 3 (Sweep.char (tube (trace E) a b)) ((vertices E).card - (E.card : ℤ)) := by
  induction E using Finset.induction_on with
  | empty =>
    rw [trace_empty,tube_empty]
    simpa [vertices] using Sweep.blank 3
  | @insert e E d ih =>
    have sub : E ⊆ insert e E := Finset.subset_insert _ _
    have old := ih (h.restrict sub)
    have cut : Sweep.Measure 3 (Sweep.char (tube (span e) a b ∩ tube (trace E) a b))
        (ends e ∩ vertices E).card := by
      rw [tube_inter,h.cut_old d]
      exact columns _ l
    have eq : vertices (insert e E) = ends e ∪ vertices E := Finset.biUnion_insert
    have two : (ends e).card = 2 :=
      Finset.card_pair_eq_two_iff.mpr (h.nondeg _ (Finset.mem_insert_self _ _))
    have card := Finset.card_union_add_card_inter (ends e) (vertices E)
    rw [trace_insert,tube_union,eq,Finset.card_insert_of_notMem d]
    convert (strip_one e l).union old cut using 1
    omega


/-! Incidence counting uses the actual endpoints of the segments.
The three types of vertex are ports, subdivisions and trivalent
junctions. The colors at subdivision vertices must agree. -/

def incident (E : Drawing) (p : Plane) : Drawing := E.filter fun e => p ∈ ends e
def keep (E : Drawing) (c : Edge → ℕ) (k : ℕ) : Drawing := E.filter fun e => c e ≠ k
def ports (E : Drawing) : Finset Plane := (vertices E).filter fun p => (incident E p).card = 1
def tips (E : Drawing) (c : Edge → ℕ) (k : ℕ) :=
  (vertices (keep E c k)).filter fun p => (incident E p).card = 1

inductive Fan (c : Edge → ℕ) : Drawing → Prop
  | port (e : Edge) : Fan c {e}
  | subdivision (e f : Edge) (d : e ≠ f) (same : c e = c f) : Fan c {e,f}
  | triple (e f g : Edge) (x : c e = 0) (y : c f = 1) (z : c g = 2) : Fan c {e,f,g}

structure Tait (E : Drawing) (c : Edge → ℕ) : Prop where
  range : ∀ e ∈ E, c e < 3
  vertex : ∀ p ∈ vertices E, Fan c (incident E p)

variable {c : Edge → ℕ} {k : ℕ}

theorem vertices_mono (s : F ⊆ E) : vertices F ⊆ vertices E := by
  intro x hx
  obtain ⟨e,he,m⟩ := vertex_mem.mp hx
  exact vertex_mem.mpr ⟨e,s he,m⟩

theorem incident_nonempty (h : p ∈ vertices E) : (incident E p).Nonempty := by
  obtain ⟨e,m,l⟩ := vertex_mem.mp h
  exact ⟨e,Finset.mem_filter.mpr ⟨m,l⟩⟩

theorem Embedded.valences (h : Embedded E) :
    ∑ p ∈ vertices E, (incident E p).card = 2 * E.card := by
  simp only [incident,Finset.card_filter]
  rw [Finset.sum_comm]
  have s (e : Edge) (m : e ∈ E) : ends e ⊆ vertices E :=
    fun _ u => vertex_mem.mpr ⟨e,m,u⟩
  calc
    _ = ∑ _e ∈ E, 2 := by
      apply Finset.sum_congr rfl
      intro e he
      rw [← Finset.card_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (s e he)]
      exact Finset.card_pair (h.nondeg e he)
    _ = _ := by simp [mul_comm]

theorem Embedded.circles (h : Embedded E) (deg : ∀ p ∈ vertices E, (incident E p).card = 2)
    (l : a ≤ b) : Sweep.Measure 3 (Sweep.char (tube (trace E) a b)) 0 := by
  have eq : ∑ p ∈ vertices E, (incident E p).card = ∑ _p ∈ vertices E, 2 :=
    Finset.sum_congr rfl deg
  rw [h.valences,Finset.sum_const,smul_eq_mul] at eq
  convert h.measure l using 1
  omega

theorem keep_incident (E : Drawing) (c : Edge → ℕ) (k : ℕ) (p : Plane) :
    incident (keep E c k) p = keep (incident E p) c k := by
  ext
  simp [incident,keep,and_assoc,and_comm]

theorem Fan.count {L : Drawing} (h : Fan c L) (t : k < 3) (m : (keep L c k).Nonempty) :
    (keep L c k).card + (if L.card = 1 then 1 else 0) = 2 := by
  cases h with
  | port e =>
    by_cases n : c e = k
    · simp [keep,Finset.filter_singleton,n] at m
    · simp [keep,Finset.filter_singleton,n]
  | subdivision e f d same =>
    by_cases n : c f = k
    · simp [keep,Finset.filter_insert,Finset.filter_singleton,same,n] at m
    · simp [keep,Finset.filter_insert,Finset.filter_singleton,same,n,Finset.card_pair d]
  | triple e f g x y z =>
    have d : e ≠ f := fun q => by rw [q,y] at x; contradiction
    have r : e ≠ g := fun q => by rw [q,z] at x; contradiction
    have s : f ≠ g := fun q => by rw [q,z] at y; contradiction
    have j : ({e,f,g} : Drawing).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [d,r]),Finset.card_pair s]
    rw [j]
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl|rfl|rfl <;>
      simp [keep,Finset.filter_insert,Finset.filter_singleton,x,y,z,
        Finset.card_pair d,Finset.card_pair r,Finset.card_pair s]

theorem Tait.count (t : Tait E c) (l : k < 3) (m : p ∈ vertices (keep E c k)) :
    (incident (keep E c k) p).card + (if (incident E p).card = 1 then 1 else 0) = 2 := by
  have j := incident_nonempty m
  rw [keep_incident] at j ⊢
  exact (t.vertex p (vertices_mono (Finset.filter_subset _ E) m)).count l j

theorem Embedded.kept (h : Embedded E) (c : Edge → ℕ) (k : ℕ) : Embedded (keep E c k) :=
  h.restrict (Finset.filter_subset _ _)

theorem Embedded.tip_count (h : Embedded E) (t : Tait E c) (l : k < 3) :
    2 * (keep E c k).card + (tips E c k).card = 2 * (vertices (keep E c k)).card := by
  rw [← (h.kept c k).valences,tips,Finset.card_filter,← Finset.sum_add_distrib]
  calc
    _ = ∑ _p ∈ vertices (keep E c k), 2 := Finset.sum_congr rfl fun _ m => t.count l m
    _ = _ := by simp [mul_comm]

/-- A clipped two-color section contributes half its surviving ports.
Closed cycles contribute zero, also in a cut of zero thickness. -/
theorem Embedded.clipped (h : Embedded E) (t : Tait E c) (l : k < 3) (z : a ≤ b) :
    Sweep.Covered (tube (trace (keep E c k)) a b) ∧
    Sweep.Measure 3 (Sweep.char (tube (trace (keep E c k)) a b))
      ((tips E c k).card / 2 : ℤ) := by
  refine ⟨covered _ _ _,?_⟩
  have eq := h.tip_count t l
  convert (h.kept c k).measure z using 1
  omega

theorem Embedded.closed_colors (h : Embedded E) (t : Tait E c) (l : k < 3)
    (n : ports E = ∅) (z : a ≤ b) :
    Sweep.Measure 3 (Sweep.char (tube (trace (keep E c k)) a b)) 0 := by
  have s : tips E c k ⊆ ports E := by
    intro p hp
    obtain ⟨v,m⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨vertices_mono (Finset.filter_subset _ E) v,m⟩
  have d : tips E c k = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
    fun p u => (Finset.eq_empty_iff_forall_notMem.mp n) p (s u)
  simpa [d] using (h.clipped t l z).2


/-! Remove the vertical lines over trivalent vertices, leaving the
subdivision vertices in the regular locus. Page colors on the drawing
then descend to actual connected components. -/

open JFlat.Disk.Spherical.Fixed (Components atom)

def regular (E : Drawing) (a b : ℝ) : Set Space :=
  {x ∈ tube (trace E) a b | (incident E (xy x)).card < 3}

def page (E : Drawing) (e : Edge) (a b : ℝ) :=
  tube (span e) a b ∩ regular E a b

def Reads (E : Drawing) (a b : ℝ) (c : Edge → ℕ) (g : Components (regular E a b) → ℕ) :=
  ∀ e ∈ E, ∀ x ∈ tube (span e) a b, ∀ m : x ∈ regular E a b, g (atom m) = c e

variable {x y : Space}

theorem tube_closed (E : Drawing) (a b : ℝ) : IsClosed (tube (trace E) a b) := by
  rw [strips]
  exact E.finite_toSet.isClosed_biUnion fun _ _ => (strip_block _ _ _).1.isClosed

theorem Embedded.no_vertex (h : Embedded E) (he : e ∈ E) (m : p ∈ middle e) :
    incident E p = ∅ := by
  rw [middle_eq (h.nondeg e he)] at m
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro g n
  obtain ⟨hg,r⟩ := Finset.mem_filter.mp n
  by_cases d : e = g
  · subst g
    exact m.2 r
  · exact m.2 (h.meet _ he _ hg d p ⟨m.1,endpoint r⟩)

theorem Embedded.middle_page (h : Embedded E) (he : e ∈ E) (a b : ℝ) :
    tube (middle e) a b ⊆ page E e a b := by
  rintro x ⟨p,m⟩
  have q := h.no_vertex he p
  have l : xy x ∈ span e := image_mono Ioo_subset_Icc_self p
  exact ⟨⟨l,m⟩,⟨⟨e,he,l⟩,m⟩,by simp [q]⟩

theorem Embedded.connected_page (h : Embedded E) (he : e ∈ E) (l : a ≤ b) :
    IsConnected (page E e a b) := by
  apply (connected_middle e l).subset_closure (h.middle_page he _ _)
  rw [strip_closure]
  exact inter_subset_left

theorem Embedded.page_closure (h : Embedded E) (he : e ∈ E) (a b : ℝ) :
    closure (page E e a b) = tube (span e) a b := by
  apply Subset.antisymm (closure_minimal inter_subset_left (strip_block e a b).1.isClosed)
  exact (strip_closure e a b).symm.subset.trans (closure_mono (h.middle_page he _ _))

theorem Embedded.same_page (h : Embedded E) (he : e ∈ E) (l : a ≤ b)
    (u : x ∈ tube (span e) a b) (v : y ∈ tube (span e) a b)
    (r : x ∈ regular E a b) (s : y ∈ regular E a b) : atom r = atom s :=
  Subtype.ext (connectedComponentIn_eq
    ((h.connected_page he l).isPreconnected.subset_connectedComponentIn
      ⟨u,r⟩ inter_subset_right ⟨v,s⟩))

/-- Join edge labels through the surviving endpoint columns. -/
def joint (E : Drawing) (i j : ↥E) :=
  ∃ p ∈ ends i.val, p ∈ ends j.val ∧ (incident E p).card < 3

abbrev Facets (E : Drawing) := Quot (joint E)
def name (i : ↥E) : Facets E := Quot.mk _ i

theorem Embedded.same_name (h : Embedded E) (r : x ∈ regular E a b)
    (i j : ↥E) (u : x ∈ tube (span i.val) a b) (v : x ∈ tube (span j.val) a b) :
    name i = name j := by
  by_cases d : i.val = j.val
  · rw [Subtype.ext d]
  exact Quot.sound (r := joint E) (a := i) (b := j)
    ⟨_,h.meet _ i.property _ j.property d _ ⟨u.1,v.1⟩,
      h.meet _ j.property _ i.property (Ne.symm d) _ ⟨v.1,u.1⟩,r.2⟩

def region (a b : ℝ) (P : Facets E → Prop) :=
  ⋃ i : {i : ↥E // P (name i)}, tube (span i.val.val) a b

theorem region_closed (P : Facets E → Prop) (a b : ℝ) : IsClosed (region a b P) :=
  isClosed_iUnion_of_finite fun _ => (strip_block _ _ _).1.isClosed

theorem Embedded.in_region (h : Embedded E) (r : x ∈ regular E a b)
    (i : ↥E) (p : x ∈ tube (span i.val) a b) (P : Facets E → Prop) :
    x ∈ region a b P ↔ P (name i) := by
  constructor
  · intro m
    obtain ⟨⟨j,n⟩,q⟩ := mem_iUnion.mp m
    rw [h.same_name r i j p q]
    exact n
  · exact fun m => mem_iUnion.mpr ⟨⟨i,m⟩,p⟩

/-- Finite closed unions separate distinct classes, including in
drawings where several components have the same color. -/
theorem Embedded.same_class (h : Embedded E) (r : x ∈ regular E a b)
    (s : y ∈ regular E a b) (eq : atom r = atom s) (i j : ↥E)
    (u : x ∈ tube (span i.val) a b) (v : y ∈ tube (span j.val) a b) :
    name i = name j := by
  let D := connectedComponentIn (regular E a b) x
  have sub : D ⊆ regular E a b := connectedComponentIn_subset _ _
  let P := fun q => q = name i
  let Q := fun q => q ≠ name i
  have cv : D ⊆ region a b P ∪ region a b Q := by
    intro z hz
    obtain ⟨e,m,g⟩ := (sub hz).1.1
    have l := h.in_region (sub hz) ⟨e,m⟩ ⟨g,(sub hz).1.2⟩
    rw [mem_union,l _,l _]
    exact em _
  have hy : y ∈ D := by
    change y ∈ (atom r).val
    rw [eq]
    exact mem_connectedComponentIn s
  by_contra ne
  obtain ⟨z,hz,l,m⟩ := isPreconnected_closed_iff.mp isPreconnected_connectedComponentIn
    _ _ (region_closed P a b) (region_closed Q a b) cv
    ⟨x,mem_connectedComponentIn r,(h.in_region r i u P).mpr rfl⟩
    ⟨y,hy,(h.in_region s j v Q).mpr (Ne.symm ne)⟩
  obtain ⟨e,n,g⟩ := (sub hz).1.1
  have k := h.in_region (sub hz) ⟨e,n⟩ ⟨g,(sub hz).1.2⟩
  exact (k Q).mp m ((k P).mp l)

def Embedded.node (h : Embedded E) (l : a ≤ b) (i : ↥E) : Components (regular E a b) :=
  atom (h.connected_page i.property l).nonempty.choose_spec.2

theorem Embedded.node_at (h : Embedded E) (l : a ≤ b) (i : ↥E)
    (m : x ∈ tube (span i.val) a b) (r : x ∈ regular E a b) : h.node l i = atom r :=
  h.same_page i.property l (h.connected_page i.property l).nonempty.choose_spec.1 m _ r

theorem Embedded.joint_nodes (h : Embedded E) (l : a ≤ b) (i j : ↥E) (m : joint E i j) :
    h.node l i = h.node l j := by
  obtain ⟨p,u,v,q⟩ := m
  have r : atLevel p a ∈ regular E a b :=
    ⟨⟨⟨_,i.property,endpoint u⟩,le_rfl,l⟩,q⟩
  exact (h.node_at l i (x := atLevel p a) ⟨endpoint u,le_rfl,l⟩ r).trans
    (h.node_at l j (x := atLevel p a) ⟨endpoint v,le_rfl,l⟩ r).symm

def Embedded.components (h : Embedded E) (l : a ≤ b) :
    Facets E ≃ Components (regular E a b) := by
  refine Equiv.ofBijective (Quot.lift (h.node l) (h.joint_nodes l)) ⟨?_,?_⟩
  · intro u v
    induction u using Quot.inductionOn with
    | _ i =>
      induction v using Quot.inductionOn with
      | _ j =>
        intro m
        have p := (h.connected_page i.property l).nonempty.choose_spec
        have q := (h.connected_page j.property l).nonempty.choose_spec
        exact h.same_class p.2 q.2 m i j p.1 q.1
  · rintro ⟨_,x,hx,rfl⟩
    obtain ⟨e,he,p⟩ := hx.1.1
    exact ⟨name ⟨e,he⟩,h.node_at l ⟨e,he⟩ ⟨p,hx.1.2⟩ hx⟩

theorem Embedded.components_at (h : Embedded E) (l : a ≤ b) (i : ↥E)
    (m : x ∈ tube (span i.val) a b) (r : x ∈ regular E a b) :
    h.components l (name i) = atom r := h.node_at l i m r

theorem Embedded.finite (h : Embedded E) (l : a ≤ b) :
    Finite (Components (regular E a b)) := by
  apply Finite.of_surjective (h.node l)
  rintro ⟨_,x,hx,rfl⟩
  obtain ⟨e,he,p⟩ := hx.1.1
  exact ⟨⟨e,he⟩,h.node_at l ⟨e,he⟩ ⟨p,hx.1.2⟩ hx⟩

theorem Embedded.crosses (h : Embedded E) (C : Components (regular E a b))
    (z : ℝ) (l : z ∈ Icc a b) : ∃ u, atLevel u z ∈ C.val := by
  obtain ⟨_,x,hx,rfl⟩ := C
  obtain ⟨e,he,m⟩ := hx.1.1
  have t : atLevel (xy x) z ∈ regular E a b := ⟨⟨hx.1.1,l⟩,hx.2⟩
  exact ⟨xy x,(h.connected_page he (l.1.trans l.2)).isPreconnected.subset_connectedComponentIn
    ⟨⟨m,hx.1.2⟩,hx⟩ inter_subset_right ⟨⟨m,l⟩,t⟩⟩

theorem Fan.same {L : Drawing} (t : Fan c L) (n : L.card < 3)
    (i : e ∈ L) (j : f ∈ L) : c e = c f := by
  cases t with
  | port d => simp only [Finset.mem_singleton] at i j; rw [i,j]
  | subdivision d r _ v =>
    simp only [Finset.mem_insert,Finset.mem_singleton] at i j
    rcases i with rfl|rfl <;> rcases j with rfl|rfl <;> simp_all
  | triple u v w l m k =>
    have d : u ≠ v := fun eq => by rw [eq,m] at l; contradiction
    have r : u ≠ w := fun eq => by rw [eq,k] at l; contradiction
    have s : v ≠ w := fun eq => by rw [eq,k] at m; contradiction
    exact (n.ne (by rw [Finset.card_insert_of_notMem (by simp [d,r]),Finset.card_pair s])).elim

def Tait.tint (t : Tait E c) : Facets E → ℕ :=
  Quot.lift (fun i => c i.val) (by
    rintro i j ⟨p,u,v,m⟩
    exact (t.vertex _ (vertex_mem.mpr ⟨_,i.property,u⟩)).same m
      (Finset.mem_filter.mpr ⟨i.property,u⟩) (Finset.mem_filter.mpr ⟨j.property,v⟩))

def colored (E : Drawing) (c : Edge → ℕ) (P : ℕ → Prop) :=
  E.filter fun e => P (c e)

theorem mem_colored {P : ℕ → Prop} : e ∈ colored E c P ↔ e ∈ E ∧ P (c e) :=
  Finset.mem_filter

theorem colored_keep (E : Drawing) (c : Edge → ℕ) (k : ℕ) :
    colored E c (· ≠ k) = keep E c k := by
  ext e
  rw [mem_colored,keep,Finset.mem_filter]

theorem Embedded.same_color (h : Embedded E) (t : Tait E c)
    (r : x ∈ regular E a b) (s : y ∈ regular E a b) (eq : atom r = atom s)
    (he : e ∈ E) (u : x ∈ tube (span e) a b) (hf : f ∈ E) (v : y ∈ tube (span f) a b) :
    c e = c f :=
  congrArg t.tint (h.same_class r s eq ⟨e,he⟩ ⟨f,hf⟩ u v)

theorem Embedded.coloring (h : Embedded E) (t : Tait E c) (a b : ℝ) :
    ∃! g, Reads E a b c g := by
  have rep (C : Components (regular E a b)) :
      ∃ e ∈ E, ∃ x ∈ tube (span e) a b, ∃ r : x ∈ regular E a b, atom r = C := by
    obtain ⟨_,x,hx,rfl⟩ := C
    obtain ⟨e,he,p⟩ := hx.1.1
    exact ⟨e,he,x,⟨p,hx.1.2⟩,hx,rfl⟩
  choose edge edge_mem witness using rep
  refine ⟨fun C => c (edge C),?_,?_⟩
  · intro e he x m r
    obtain ⟨y,n,s,q⟩ := witness (atom r)
    exact h.same_color t s r q (edge_mem _) n he m
  · intro g hg
    funext C
    obtain ⟨x,m,r,q⟩ := witness C
    exact (congrArg g q.symm).trans (hg _ (edge_mem C) _ m r)


variable {g : Components (regular E a b) → ℕ}

theorem Reads.range (t : Tait E c) (r : Reads E a b c g) :
    ∀ C, g C < 3 := by
  rintro ⟨_,x,hx,rfl⟩
  obtain ⟨e,he,m⟩ := hx.1.1
  change g (atom hx) < 3
  rw [r _ he x ⟨m,hx.1.2⟩ hx]
  exact t.range _ he

/-- The closure of a selection of colors agrees with the product
on the selected edges, even at the ends of the closed layer. -/
theorem Embedded.closure_colors (h : Embedded E) (r : Reads E a b c g) (P : ℕ → Prop) :
    closure {x | ∃ m : x ∈ regular E a b, P (g (atom m))} =
      tube (trace (colored E c P)) a b := by
  apply Subset.antisymm
  · refine closure_minimal ?_ (tube_closed _ _ _)
    rintro x ⟨m,v⟩
    obtain ⟨e,he,y⟩ := m.1.1
    rw [r e he x ⟨y,m.1.2⟩ m] at v
    exact ⟨⟨e,Finset.mem_filter.mpr ⟨he,v⟩,y⟩,m.1.2⟩
  · rintro x ⟨⟨e,u,p⟩,m⟩
    obtain ⟨he,v⟩ := Finset.mem_filter.mp u
    have z : x ∈ closure (page E e a b) := by rw [h.page_closure he]; exact ⟨p,m⟩
    refine closure_mono ?_ z
    rintro y ⟨s,t⟩
    exact ⟨t,by rwa [r _ he _ s t]⟩

theorem Embedded.component_union (h : Embedded E) (r : Reads E a b c g) (P : ℕ → Prop) :
    JFlat.Disk.Spherical.Fixed.band g P = tube (trace (colored E c P)) a b := by
  apply Subset.antisymm
  · apply iUnion_subset
    rintro ⟨⟨_,x,hx,rfl⟩,n⟩
    refine closure_minimal ?_ (tube_closed _ _ _)
    intro y m
    have hy : y ∈ regular E a b := connectedComponentIn_subset _ _ m
    have eq : atom hx = atom hy := Subtype.ext (connectedComponentIn_eq m)
    obtain ⟨e,he,q⟩ := hy.1.1
    change P (g (atom hx)) at n
    rw [eq,r _ he _ ⟨q,hy.1.2⟩ hy] at n
    exact ⟨⟨_,Finset.mem_filter.mpr ⟨he,n⟩,q⟩,hy.1.2⟩
  · rintro x ⟨⟨e,u,p⟩,m⟩
    obtain ⟨he,v⟩ := Finset.mem_filter.mp u
    have t := h.connected_page he (m.1.trans m.2)
    obtain ⟨y,hy⟩ := t.nonempty
    have z : x ∈ closure (page E e a b) := by rw [h.page_closure he]; exact ⟨p,m⟩
    exact mem_iUnion.mpr ⟨⟨atom hy.2,by rwa [r _ he _ hy.1 hy.2]⟩,
      closure_mono (t.isPreconnected.subset_connectedComponentIn hy inter_subset_right) z⟩

theorem Fan.surjective {L : Drawing} (t : Fan c L) (n : 3 ≤ L.card) (z : k < 3) :
    ∃ e ∈ L, c e = k := by
  cases t with
  | port e => simp at n
  | subdivision e f d _ => rw [Finset.card_pair d] at n; omega
  | triple u v w l m r =>
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl|rfl|rfl
    · exact ⟨u,by simp,l⟩
    · exact ⟨v,by simp,m⟩
    · exact ⟨w,by simp,r⟩

theorem Embedded.singular_colors (h : Embedded E) (t : Tait E c) (r : Reads E a b c g)
    (s : x ∈ tube (trace E) a b \ regular E a b) (z : k < 3) :
    x ∈ closure {y | ∃ m : y ∈ regular E a b, g (atom m) = k} := by
  have n : 3 ≤ (incident E (xy x)).card := le_of_not_gt fun d => s.2 ⟨s.1,d⟩
  obtain ⟨e,w⟩ := Finset.card_pos.mp (show 0 < (incident E (xy x)).card by omega)
  have p : xy x ∈ vertices E := vertex_mem.mpr ⟨e,Finset.mem_filter.mp w⟩
  obtain ⟨i,u,v⟩ := (t.vertex _ p).surjective n z
  obtain ⟨hi,m⟩ := Finset.mem_filter.mp u
  rw [h.closure_colors r (· = k)]
  exact ⟨⟨_,mem_colored.mpr ⟨hi,v⟩,endpoint m⟩,s.1.2⟩

theorem Embedded.retained (h : Embedded E) (t : Tait E c) (r : Reads E a b c g)
    (z : k < 3) (l : a ≤ b) :
    let R := JFlat.Disk.Spherical.Fixed.band g (· ≠ k)
    R = tube (trace (keep E c k)) a b ∧ Polyhedral R ∧ Sweep.Covered R ∧
    Sweep.Measure 3 (Sweep.char R) ((tips E c k).card / 2 : ℤ) := by
  dsimp only
  rw [h.component_union r,colored_keep]
  exact ⟨rfl,tube_polyhedral (trace_polygonal _) l,h.clipped t z l⟩


/-- The geometric color rule uses limits in three-space. -/
def Proper (E : Drawing) (a b : ℝ) (g : Components (regular E a b) → ℕ) :=
  (∀ C, g C < 3) ∧ ∀ x ∈ tube (trace E) a b \ regular E a b, ∀ k < 3,
    x ∈ closure {y | ∃ m : y ∈ regular E a b, g (atom m) = k}

def Trivalent (E : Drawing) := ∀ p ∈ vertices E, (incident E p).card ≤ 3

theorem Embedded.at_vertex (h : Embedded E) (he : e ∈ E) (m : p ∈ vertices E)
    (u : p ∈ span e) : p ∈ ends e := by
  obtain ⟨f,hf,v⟩ := vertex_mem.mp m
  by_cases d : e = f
  · exact d.symm ▸ v
  exact h.meet _ he _ hf d _ ⟨u,endpoint v⟩

theorem Embedded.tait_iff (h : Embedded E) (d : Trivalent E) (l : a ≤ b)
    (r : Reads E a b c g) : Tait E c ↔ Proper E a b g := by
  constructor
  · exact fun t => ⟨Reads.range t r,fun _ m _ z => h.singular_colors t r m z⟩
  intro ok
  constructor
  · intro e he
    obtain ⟨x,u,v⟩ := (h.connected_page he l).nonempty
    exact (r e he x u v) ▸ ok.1 (atom v)
  · intro p m
    have hi := d p m
    have lo := (incident_nonempty m).card_pos
    have supported : atLevel p a ∈ tube (trace E) a b := by
      obtain ⟨i,u,v⟩ := vertex_mem.mp m
      exact ⟨⟨_,u,endpoint v⟩,le_rfl,l⟩
    rcases (show (incident E p).card = 1 ∨ (incident E p).card = 2 ∨
        (incident E p).card = 3 by omega) with one|two|three
    · obtain ⟨i,q⟩ := Finset.card_eq_one.mp one
      rw [q]
      exact .port _
    · obtain ⟨i,j,n,q⟩ := Finset.card_eq_two.mp two
      have regular_at : atLevel p a ∈ regular E a b :=
        ⟨supported,show (incident E p).card < 3 by omega⟩
      have same (e : Edge) (he : e ∈ incident E p) : g (atom regular_at) = c e := by
        obtain ⟨u,v⟩ := Finset.mem_filter.mp he
        exact r e u (atLevel p a) ⟨endpoint v,le_rfl,l⟩ regular_at
      rw [q]
      exact .subdivision _ _ n ((same i (by simp [q])).symm.trans (same j (by simp [q])))
    · have singular : atLevel p a ∈ tube (trace E) a b \ regular E a b :=
        ⟨supported,fun q => (show (incident E p).card < 3 from q.2).ne three⟩
      have hit (k : ℕ) (hk : k < 3) : ∃ e ∈ incident E p, c e = k := by
        have v := ok.2 _ singular k hk
        rw [h.closure_colors r (· = k)] at v
        obtain ⟨e,u,z⟩ := v.1
        obtain ⟨he,s⟩ := mem_colored.mp u
        exact ⟨e,Finset.mem_filter.mpr ⟨he,h.at_vertex he m z⟩,s⟩
      obtain ⟨i,u,x⟩ := hit 0 (by decide)
      obtain ⟨j,v,y⟩ := hit 1 (by decide)
      obtain ⟨w,z,k⟩ := hit 2 (by decide)
      have card : ({i,j,w} : Drawing).card = 3 := Finset.card_eq_three.mpr
        ⟨i,j,w,fun eq => by rw [eq,y] at x; contradiction,
          fun eq => by rw [eq,k] at x; contradiction,fun eq => by rw [eq,k] at y; contradiction,rfl⟩
      have eq : ({i,j,w} : Drawing) = incident E p := by
        apply Finset.eq_of_subset_of_card_le _ (three.trans card.symm).le
        intro e he
        simp only [Finset.mem_insert,Finset.mem_singleton] at he
        rcases he with rfl|rfl|rfl <;> assumption
      rw [← eq]
      exact .triple i j w x y k

def Embedded.read (h : Embedded E) (l : a ≤ b) (g : Components (regular E a b) → ℕ)
    (e : Edge) : ℕ :=
  if m : e ∈ E then g (h.node l ⟨e,m⟩) else 0

theorem Embedded.reads (h : Embedded E) (l : a ≤ b) (g : Components (regular E a b) → ℕ) :
    Reads E a b (h.read l g) g := by
  intro e he x u v
  rw [read,dite_eq_left he,h.node_at l ⟨e,he⟩ u v]

/-- Values outside the finite drawing are set to zero to avoid
counting multiple representatives of the same edge assignment. -/
def Assignments (E : Drawing) :=
  {c : Edge → ℕ // Tait E c ∧ ∀ e ∉ E, c e = 0}

theorem Reads.unique {g' : Components (regular E a b) → ℕ}
    (r : Reads E a b c g) (r' : Reads E a b c g') : g = g' := by
  funext C
  obtain ⟨_,x,u,rfl⟩ := C
  obtain ⟨e,he,m⟩ := u.1.1
  exact (r e he x ⟨m,u.1.2⟩ u).trans (r' e he x ⟨m,u.1.2⟩ u).symm

/-- A reversible change of index between geometric component colors
and assignments to the finite family of segments. -/
def Embedded.assignments (h : Embedded E) (d : Trivalent E) (l : a ≤ b) :
    {g // Proper E a b g} ≃ Assignments E := by
  let F : {g // Proper E a b g} → Assignments E := fun f =>
    ⟨h.read l f.val,(h.tait_iff d l (h.reads l f.val)).mpr f.property,
      fun e n => by rw [read,dite_eq_right n]⟩
  refine Equiv.ofBijective F ⟨?_,?_⟩
  · intro f g eq
    have e : h.read l f.val = h.read l g.val := congrArg Subtype.val eq
    have u := h.reads l f.val
    rw [e] at u
    exact Subtype.ext (u.unique (h.reads l g.val))
  · rintro ⟨c,t,w⟩
    obtain ⟨g,r,_⟩ := h.coloring t a b
    refine ⟨⟨g,(h.tait_iff d l r).mp t⟩,Subtype.ext ?_⟩
    change h.read l g = c
    funext e
    by_cases n : e ∈ E
    · obtain ⟨x,p,q⟩ := (h.connected_page n l).nonempty
      exact ((h.reads l g) e n x p q).symm.trans (r e n x p q)
    · rw [read,dite_eq_right n,w e n]


/-! Attach a retained core. The uncolored planar intersection is
specified once. Its retained part is determined by the coloring. -/

theorem Embedded.port_cut (h : Embedded E) (m : U ∩ trace E = ↑(ports E))
    (c : Edge → ℕ) (k : ℕ) :
    U ∩ trace (keep E c k) = ↑(tips E c k) := by
  ext p
  constructor
  · rintro ⟨v,e,he,q⟩
    have i := (Finset.mem_filter.mp he).1
    have n : p ∈ ports E := m.subset ⟨v,e,i,q⟩
    obtain ⟨j,r⟩ := Finset.mem_filter.mp n
    exact Finset.mem_filter.mpr ⟨vertex_mem.mpr ⟨_,he,h.at_vertex i j q⟩,r⟩
  · intro u
    obtain ⟨j,r⟩ := Finset.mem_filter.mp u
    have n : p ∈ ports E :=
      Finset.mem_filter.mpr ⟨vertices_mono (Finset.filter_subset _ E) j,r⟩
    obtain ⟨e,he,q⟩ := vertex_mem.mp j
    exact ⟨(m.symm.subset n).1,e,he,endpoint q⟩

variable {S : Set Space} {n : ℤ}

theorem Embedded.core_contact (h : Embedded E) (r : Reads E a b c g)
    (m : U ∩ trace E = ↑(ports E)) (inside : ∀ x ∈ S, xy x ∈ U)
    (strands : ∀ p ∈ tips E c k, ∀ z ∈ Icc a b, atLevel p z ∈ S) :
    S ∩ JFlat.Disk.Spherical.Fixed.band g (· ≠ k) = tube ↑(tips E c k) a b := by
  rw [h.component_union r,colored_keep]
  have q := h.port_cut m c k
  ext x
  constructor
  · rintro ⟨u,v,t⟩
    exact ⟨q.subset ⟨inside _ u,v⟩,t⟩
  · rintro ⟨p,z⟩
    exact ⟨strands _ p _ z,(q.symm.subset p).2,z⟩

/-- Sewing the retained strips adds half the surviving port count
and subtracts the full port count for their intersection with the core. -/
theorem Embedded.attach (h : Embedded E) (t : Tait E c) (r : Reads E a b c g)
    (z : k < 3) (l : a ≤ b) (m : U ∩ trace E = ↑(ports E))
    (inside : ∀ x ∈ S, xy x ∈ U)
    (strands : ∀ p ∈ tips E c k, ∀ z ∈ Icc a b, atLevel p z ∈ S)
    (j : Sweep.Covered S) (q : Sweep.Measure 3 (Sweep.char S) n) :
    let R := JFlat.Disk.Spherical.Fixed.band g (· ≠ k)
    (Polyhedral S → Polyhedral (S ∪ R)) ∧ Sweep.Covered (S ∪ R) ∧
    Sweep.Measure 3 (Sweep.char (S ∪ R)) (n - (tips E c k).card / 2) := by
  obtain ⟨_,poly,cov,w⟩ := h.retained t r z l
  refine ⟨fun y => .join y poly,j.join cov,?_⟩
  have count : Sweep.Measure 3
      (Sweep.char (S ∩ JFlat.Disk.Spherical.Fixed.band g (· ≠ k))) (tips E c k).card := by
    rw [h.core_contact r m inside strands]
    exact columns _ l
  have even := h.tip_count t z
  convert q.union w count using 1
  omega


end
end JFlat.PL.Exterior
