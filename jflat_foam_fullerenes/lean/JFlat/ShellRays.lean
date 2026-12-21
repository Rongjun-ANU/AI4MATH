/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellPanels

/-! Local coordinates of the original drawing. A lifted polygonal
arc has one direction at each end and two elsewhere. Distinct rays
are separated by homogeneous functions on the ambient space. -/

namespace JFlat.Disk.Unbounded.Shell.Joint.Splice.Directions
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space Plane)
open PL.Cone (ray)
open Exhaust Cells Prescribed
open scoped Classical
variable {x y z u v r : Space} {S T V : Set Space} {s t : ℝ}
  {w : Web} {R : Sketch} {P : Prescribed.Diagram} {W : Set Plane} {k : ℝ}
  {a b c : Plane} {A B : Set Plane} {i j : ℕ}

def beam (u : Space) := {x | ∃ t : ℝ, 0 ≤ t ∧ x = t • u}

def weight (u v x : Space) := ‖x - ‖x‖ • v‖ / ‖u-v‖

theorem homo (u v x : Space) (h : 0 ≤ t) : weight u v (t • x) = t * weight u v x := by
  unfold weight
  rw [norm_smul,Real.norm_of_nonneg h,mul_smul,← smul_sub,norm_smul,Real.norm_of_nonneg h,
    mul_div_assoc]

theorem hit (h : ‖u‖ = 1) (d : u ≠ v) : weight u v u = 1 := by
  rw [weight,h,one_smul,div_self (norm_ne_zero_iff.mpr (sub_ne_zero.mpr d))]

theorem miss (u : Space) (h : ‖v‖ = 1) : weight u v v = 0 := by
  simp [weight,h]

def axes (u v r x : Space) : Space :=
  (min (weight u v x) (weight u r x),min (weight v u x) (weight v r x),
    min (weight r u x) (weight r v x))

def undo (u v r x : Space) := x.1 • u + x.2.1 • v + x.2.2 • r

theorem scales (u v r x : Space) (h : 0 ≤ t) :
    axes u v r (t • x) = t • axes u v r x := by
  simp only [axes,homo _ _ _ h,← mul_min_of_nonneg _ _ h]
  rfl

theorem decode (q : ‖u‖ = 1) (p : ‖v‖ = 1) (i : u ≠ v) (j : u ≠ r) (k : v ≠ r) :
    axes u v r u = spoke 0 ∧ axes u v r v = spoke 1 ∧
      (‖r‖ = 1 → axes u v r r = spoke 2) := by
  have nn (a b x) : 0 ≤ weight a b x := div_nonneg (norm_nonneg _) (norm_nonneg _)
  constructor
  · simp [axes,hit q i,hit q j,miss _ q,spoke,min_eq_left (nn _ _ _)]
  constructor
  · simp [axes,hit p i.symm,hit p k,miss _ p,spoke,min_eq_left (nn _ _ _),min_eq_right (nn _ _ _)]
  intro h
  simp [axes,hit h j.symm,hit h k.symm,miss _ h,spoke,min_eq_right (nn _ _ _)]

theorem single {a : Space} (m : axes u v r a = spoke i) :
    axes u v r '' beam a = legs [i] := by
  ext y
  constructor
  · rintro ⟨_,⟨t,h,rfl⟩,rfl⟩
    exact ⟨i,by simp,t,h,by rw [scales _ _ _ _ h,m]⟩
  · rintro ⟨j,b,t,h,rfl⟩
    cases List.mem_singleton.mp b
    exact ⟨_,⟨t,h,rfl⟩,by rw [scales _ _ _ _ h,m]⟩

theorem back {a : Space} (m : axes u v r a = spoke i) (n : undo u v r (spoke i) = a)
    (b : x ∈ beam a) : undo u v r (axes u v r x) = x := by
  obtain ⟨t,h,rfl⟩ := b
  rw [scales _ _ _ _ h,m,← n]
  simp only [undo,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_smul,smul_add]

theorem rows (u v r : Space) {s : Site}
    (a : s.star.lower = s.star.upper) (b : s.star.sectors = [])
    (e : axes u v r '' coneAt S x = legs s.star.lower)
    (f : ∀ y ∈ coneAt S x, undo u v r (axes u v r y) = y) :
    Nonempty (Rows x ⟨S,S,∅⟩ s) := by
  refine ⟨⟨axes u v r,undo u v r,by unfold axes weight; fun_prop,
    by unfold undo; fun_prop,fun y _ h => scales _ _ _ _ h,?_,e,?_,by rw [← a]; exact e⟩⟩
  · simpa [localRows,no_cone] using f
  · simp [no_cone,b,angles]

theorem two (e : coneAt S x = beam u ∪ beam v)
    (a : ‖u‖ = 1) (b : ‖v‖ = 1) (i : u ≠ v) :
    Nonempty (Rows x ⟨S,S,∅⟩ .edge) := by
  obtain ⟨d,g,_⟩ := decode a b i (show u ≠ 0 by intro t; simp [t] at a)
    (show v ≠ 0 by intro t; simp [t] at b)
  apply rows u v 0 rfl rfl
  · rw [e,image_union,single d,single g,← legs_append]; rfl
  rw [e]
  rintro y (l|l)
  · exact back d (by simp [undo,spoke]) l
  · exact back g (by simp [undo,spoke]) l

theorem three (e : coneAt S x = beam u ∪ beam v ∪ beam r)
    (a : ‖u‖ = 1) (b : ‖v‖ = 1) (c : ‖r‖ = 1) (i : u ≠ v) (j : u ≠ r) (k : v ≠ r) :
    Nonempty (Rows x ⟨S,S,∅⟩ .vertex) := by
  obtain ⟨d,g,l⟩ := decode a b i j k
  apply rows u v r rfl rfl
  · rw [e,image_union,image_union,single d,single g,single (l c),← legs_append,← legs_append]
    rfl
  rw [e]
  rintro y ((h|h)|h)
  · exact back d (by simp [undo,spoke]) h
  · exact back g (by simp [undo,spoke]) h
  · exact back (l c) (by simp [undo,spoke]) h


def Single (S : Set Space) (x : Space) :=
  ∃ u : Space, ‖u‖ = 1 ∧ coneAt S x = beam u

def Pair (S : Set Space) (x : Space) :=
  ∃ u v : Space, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ u ≠ v ∧ coneAt S x = beam u ∪ beam v

structure Profile (x y : Space) (S : Set Space) : Prop where
  poly : PL.Polyhedral S
  neq : x ≠ y
  first : Single S x
  last : Single S y
  mid : ∀ z ∈ S, z ≠ x → z ≠ y → Pair S z

theorem unit_beam (h : x ≠ 0) : ∃ u : Space, ‖u‖ = 1 ∧ beam x = beam u ∧ beam (-x) = beam (-u) := by
  have p := norm_pos_iff.mpr h
  have e (y : Space) : beam y = beam (‖x‖⁻¹ • y) := by
    ext z
    constructor
    · rintro ⟨t,m,rfl⟩
      exact ⟨t * ‖x‖,mul_nonneg m p.le,by rw [smul_smul,mul_inv_cancel_right₀ p.ne']⟩
    · rintro ⟨t,m,rfl⟩
      exact ⟨t * ‖x‖⁻¹,mul_nonneg m (inv_nonneg.mpr p.le),by rw [smul_smul]⟩
  refine ⟨_,?_,e x,by rw [e (-x),smul_neg]⟩
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr p.le),inv_mul_cancel₀ p.ne']

theorem ray_add (x y : Space) (s t : ℝ) :
    ray x y s + t • (y-x) = ray x y (s+t) := by
  ext <;> simp [ray] <;> ring

theorem ray_cone (x y : Space) (_m : s ∈ Icc (0:ℝ) 1) (u : Space)
    (p : u ∈ coneAt (Between x y) (ray x y s)) :
    (s < 1 ∧ u ∈ beam (y-x)) ∨ (0 < s ∧ u ∈ beam (-(y-x))) ∨ u = 0 := by
  obtain ⟨t,h,g⟩ := test.mp p
  obtain ⟨b,k,e⟩ := g t ⟨h,le_rfl⟩
  have q : u = ((b-s)/t) • (y-x) := by
    have f := ray_add x y s (b-s)
    rw [add_sub_cancel, e,add_right_inj] at f
    rw [div_eq_inv_mul,mul_smul,f,inv_smul_smul₀ h.ne']
  rcases lt_trichotomy s b with l|l|l
  · exact .inl ⟨l.trans_le k.2,_,(div_pos (sub_pos.mpr l) h).le,q⟩
  · exact .inr (.inr (by rw [q,l,sub_self,zero_div,zero_smul]))
  exact .inr (.inl ⟨k.1.trans_lt l,-((b-s)/t),neg_nonneg.mpr
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr l.le) h.le),by rw [neg_smul,smul_neg,neg_neg,q]⟩)

theorem forward (x y : Space) (m : s ∈ Icc (0:ℝ) 1) (h : s < 1) :
    beam (y-x) ⊆ coneAt (Between x y) (ray x y s) := by
  rintro _ ⟨t,p,rfl⟩
  rcases p.eq_or_lt with rfl|p
  · exact test.mpr ⟨1,zero_lt_one,fun _ _ => by
      rw [zero_smul,smul_zero,add_zero]; exact ⟨_,m,rfl⟩⟩
  refine test.mpr ⟨(1-s)/t,div_pos (sub_pos.mpr h) p,?_⟩
  intro a b
  rw [smul_smul,ray_add]
  exact ⟨_,⟨add_nonneg m.1 (mul_nonneg b.1.le p.le),by linarith [(le_div_iff₀ p).mp b.2]⟩,rfl⟩

theorem backward (x y : Space) (m : s ∈ Icc (0:ℝ) 1) (h : 0 < s) :
    beam (-(y-x)) ⊆ coneAt (Between x y) (ray x y s) := by
  rintro _ ⟨t,p,rfl⟩
  rcases p.eq_or_lt with rfl|p
  · exact test.mpr ⟨1,zero_lt_one,fun _ _ => by
      rw [zero_smul,smul_zero,add_zero]; exact ⟨_,m,rfl⟩⟩
  refine test.mpr ⟨s/t,div_pos h p,?_⟩
  intro a b
  rw [smul_smul,smul_neg,← neg_smul,ray_add]
  exact ⟨_,⟨by linarith [(le_div_iff₀ p).mp b.2],by linarith [m.2,mul_nonneg b.1.le p.le]⟩,rfl⟩

theorem segment (h : x ≠ y) : Profile x y (Between x y) := by
  obtain ⟨u,p,r,l⟩ := unit_beam (sub_ne_zero.mpr h.symm)
  have zero (z : Space) : 0 ∈ beam z := ⟨0,le_rfl,(zero_smul _ _).symm⟩
  have z : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have b : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  refine ⟨between_poly _ _,h,⟨u,p,?_⟩,⟨-u,by rw [norm_neg,p],?_⟩,?_⟩
  · rw [← r]
    have e := forward x y z zero_lt_one
    have f := ray_cone x y z
    rw [show ray x y 0 = x by simp [ray]] at e f
    refine Subset.antisymm (fun v m => ?_) e
    rcases f _ m with t|t|rfl
    · exact t.2
    · exact (lt_irrefl _ t.1).elim
    · exact zero _
  · rw [← l]
    have e := backward x y b zero_lt_one
    have f := ray_cone x y b
    rw [show ray x y 1 = y by simp [ray]] at e f
    refine Subset.antisymm (fun v m => ?_) e
    rcases f _ m with t|t|rfl
    · exact (lt_irrefl _ t.1).elim
    · exact t.2
    · exact zero _
  rintro _ ⟨s,m,rfl⟩ i j
  have a : 0 < s := m.1.lt_of_ne (fun e => i (by rw [← e]; simp [ray]))
  have d : s < 1 := m.2.lt_of_ne (fun e => j (by rw [e]; simp [ray]))
  refine ⟨u,-u,p,by rw [norm_neg,p],?_,?_⟩
  · intro eq
    have t : u = 0 := neg_eq_self.mp eq.symm
    simp [t] at p
  rw [← r,← l]
  refine Subset.antisymm (fun v n => ?_) (union_subset (forward x y m d) (backward x y m a))
  rcases ray_cone x y m _ n with t|t|rfl
  · exact .inl t.2
  · exact .inr t.2
  · exact .inl (zero _)

theorem distinct (f : V.Finite) (m : S ∩ T ⊆ V)
    (a : ‖u‖ = 1) (e : coneAt S x = beam u) (g : coneAt T x = beam v) : u ≠ v := by
  rintro rfl
  have i : u ∈ beam u := ⟨1,zero_le_one,(one_smul _ _).symm⟩
  obtain ⟨b,h,p⟩ := test.mp (e.symm ▸ i : u ∈ coneAt S x)
  obtain ⟨c,k,q⟩ := test.mp (g.symm ▸ i : u ∈ coneAt T x)
  have l : Filter.Tendsto (fun t : ℝ => x + t • u) (𝓝 0) (𝓝 x) := by
    simpa using (show Continuous (fun t : ℝ => x + t • u) by fun_prop).tendsto 0
  obtain ⟨t,j,w⟩ := short (l.eventually ((f.sdiff (t:={x})).isClosed.isOpen_compl.mem_nhds
    (show x ∉ V \ {x} by simp)))
  let d := min b (min c t)
  have n : 0 < d := lt_min h (lt_min k j)
  have r : d ≤ c ∧ d ≤ t := le_min_iff.mp (min_le_right _ _)
  apply w d ⟨n,r.2⟩
  refine ⟨m ⟨p d ⟨n,min_le_left _ _⟩,q d ⟨n,r.1⟩⟩,?_⟩
  simp [n.ne',show u ≠ 0 by intro h; simp [h] at a]

theorem Profile.glue (q : Profile x y S) (r : Profile y z T)
    (m : ∀ v ∈ S, v ∈ T → v = y) (b : x ∈ S) (c : z ∈ T) :
    Profile x z (S ∪ T) := by
  have l : x ∉ T := fun h => q.neq (m _ b h)
  have k : z ∉ S := fun h => r.neq (m _ h c).symm
  refine ⟨.join q.poly r.poly,fun e => l (e ▸ c),?_,?_,?_⟩
  · unfold Single
    rw [cone_union q.poly r.poly,absent r.poly l,union_empty]
    exact q.first
  · unfold Single
    rw [cone_union q.poly r.poly,absent q.poly k,empty_union]
    exact r.last
  intro v h j i
  by_cases t : v = y
  · subst v
    obtain ⟨u,a,e⟩ := q.last
    obtain ⟨p,o,g⟩ := r.first
    exact ⟨_,_,a,o,distinct (finite_singleton y) (fun v w => m _ w.1 w.2) a e g,by
      rw [cone_union q.poly r.poly,e,g]⟩
  unfold Pair
  rw [cone_union q.poly r.poly]
  rcases h with h|h
  · rw [absent r.poly (show v ∉ T from fun d => t (m _ h d)),union_empty]
    exact q.mid v h j t
  rw [absent q.poly (show v ∉ S from fun d => t (m _ d h)),empty_union]
  exact r.mid v h t i

theorem lift_profile (i : Arc a b A) (p : 0 < k) (d : FitsBox k A) :
    Profile (put k a) (put k b) (put k '' A) := by
  induction i with
  | line ne =>
    have t := (Arc.line ne).ends
    rw [put_segment d]
    exact segment (fun e => ne (d.inj p t.1 t.2 e))
  | @join a b c A B h j m i u =>
    rw [image_union]
    refine (i (fun _ w => d _ (.inl w))).glue (u (fun _ w => d _ (.inr w))) ?_
      (mem_image_of_mem _ h.ends.1) (mem_image_of_mem _ j.ends.2)
    rintro _ ⟨v,g,rfl⟩ ⟨w,l,t⟩
    have e := d.inj p (.inr l) (.inl g) t
    exact congrArg _ (m _ g (e ▸ l))

theorem split_edge (d : PlaneDrawing P w W) (m : Positioned k P R)
    (n : x ∈ edge R i) :
    (x ∈ put k '' W → Single (edge R i) x) ∧ (x ∉ put k '' W → Pair (edge R i) x) := by
  have e : edge R i = put k '' traceEdge P i := m.matching _
  rw [e] at n ⊢
  obtain ⟨y,l,rfl⟩ := n
  obtain ⟨a,h,b,j,r,t⟩ := d.arcs i (d.active i l)
  have f := lift_profile r m.pos (m.box (· = i))
  constructor
  · rintro ⟨v,g,w⟩
    have q := m.fits.inj m.pos (d.subset g) (trace_sub _ _ l) w
    rcases t y l (q ▸ g) with rfl|rfl
    · exact f.first
    · exact f.last
  intro p
  exact f.mid _ (mem_image_of_mem _ l) (fun e => p ⟨_,h,e.symm⟩) (fun e => p ⟨_,j,e.symm⟩)

/-- Wall charts follow from the embedded arcs and the three distinct labels.
No cyclic order or Jordan disk theorem is used. -/
theorem wall_charts (d : PlaneDrawing P w W) (m : Positioned k P R)
    (h : Unlooped w) (n : Drawing w R (put k '' W)) :
    Upright (showAt all R) (put k '' W) := by
  intro x a
  by_cases j : x ∈ put k '' W
  · obtain ⟨⟨i,b,c⟩,p,t⟩ := n.vertices x j
    have l := h _ p
    simp [labels] at l t
    have y := (t i).mpr (.inl rfl)
    have z := (t b).mpr (.inr (.inl rfl))
    have q := (t c).mpr (.inr (.inr rfl))
    obtain ⟨u,s,e⟩ := (split_edge d m y).1 j
    obtain ⟨v,g,f⟩ := (split_edge d m z).1 j
    obtain ⟨r,o,k⟩ := (split_edge d m q).1 j
    have ab : i ≠ b := by grind
    have ac : i ≠ c := by grind
    have bc : b ≠ c := by grind
    refine ⟨.vertex,three ?_ s g o (distinct n.finite (n.simple _ _ ab) s e f)
      (distinct n.finite (n.simple _ _ ac) s e k)
      (distinct n.finite (n.simple _ _ bc) g f k),by simp [Site.kind,j]⟩
    rw [← e,← f,← k]
    ext u
    rw [trace_cone n]
    constructor
    · rintro ⟨a,_,b,h⟩
      rcases (t a).mp b with rfl|rfl|rfl
      · exact .inl (.inl h)
      · exact .inl (.inr h)
      · exact .inr h
    rintro ((l|l)|l)
    · exact ⟨_,trivial,y,l⟩
    · exact ⟨_,trivial,z,l⟩
    · exact ⟨_,trivial,q,l⟩
  obtain ⟨i,_,v⟩ := seen_iff.mp a
  obtain ⟨u,t,b,g,l,e⟩ := (split_edge d m v).2 j
  refine ⟨.edge,two ?_ b g l,by simp [Site.kind,j]⟩
  rw [← e]
  apply eq_cones n
  intro a b
  have q : a = i := Classical.byContradiction fun ne => j (n.simple _ _ ne ⟨b,v⟩)
  exact iff_of_true trivial q

end
end JFlat.Disk.Unbounded.Shell.Joint.Splice.Directions
