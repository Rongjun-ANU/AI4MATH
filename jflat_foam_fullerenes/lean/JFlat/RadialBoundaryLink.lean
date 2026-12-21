/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.RadialBoundaryDouble

/-! Direction links of the chart. Near every point each short radial
segment maps onto a radial segment, including on the branch planes.
Normalize these segments using the octahedral sphere. -/
namespace JFlat.Disk.Unbounded.Shell.Boundary
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space Plane xy up atLevel)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {x y : Space} {r : ℝ}

open Filter
open PL.Cone (tangent)
open Spherical.Fixed.Tri
open Spherical.Fixed.Solid (size_pos size_scale)

private theorem edge_page (x y : Space) : page x y y = Between x y :=
  Spherical.Fixed.Tri.edge x y

private theorem both {f g : Space → ℝ} (a : Continuous f) (b : Continuous g) (x : Space) :
    ∀ᶠ y in 𝓝 x, (g x ≤ f x ∧ g y ≤ f y) ∨ (f x ≤ g x ∧ f y ≤ g y) := by
  rcases lt_trichotomy (f x) (g x) with h|h|h
  · filter_upwards [(isOpen_lt a b).mem_nhds h] with y k
    exact .inr ⟨h.le,le_of_lt k⟩
  · exact Eventually.of_forall fun y =>
      (le_total (g y) (f y)).elim (fun k => .inl ⟨h.ge,k⟩) (fun k => .inr ⟨h.le,k⟩)
  · filter_upwards [(isOpen_lt b a).mem_nhds h] with y k
    exact .inl ⟨h.le,le_of_lt k⟩

private theorem segment_le {f g a b : Space → ℝ} (h : g x ≤ f x) (k : g y ≤ f y)
    (l : Linear a) (m : Linear b)
    (p : EqOn f a (Between x y)) (q : EqOn g b (Between x y)) :
    EqOn (fun z => max (f z) (g z)) a (Between x y) := by
  rw [← edge_page] at p q ⊢
  rw [p left,q left] at h
  rw [p mid,q mid] at k
  intro z hz
  have u := sub_nonneg.mp (constant_sign (linear_sub l m) (sub_nonneg.mpr h)
    (sub_nonneg.mpr k) (sub_nonneg.mpr k) z hz)
  exact (congrArg₂ max (p hz) (q hz)).trans (max_eq_left u)

theorem Branch.cont {f : Space → ℝ} (b : Branch f) : Continuous f := by
  induction b with
  | lin h => exact affine_cont h
  | sub _ _ i j => exact i.sub j
  | high _ _ i j => exact i.max j

theorem Branch.radial {f : Space → ℝ} (b : Branch f) (x : Space) :
    ∀ᶠ y in 𝓝 x, ∃ g, Linear g ∧ EqOn f g (Between x y) := by
  induction b with
  | lin h => exact Eventually.of_forall (fun _ => ⟨_,h,fun _ _ => rfl⟩)
  | sub _ _ i j =>
    filter_upwards [i,j] with y ⟨a,l,p⟩ ⟨b,m,q⟩
    exact ⟨_,linear_sub l m,fun _ h => congrArg₂ (· - ·) (p h) (q h)⟩
  | high u v i j =>
    filter_upwards [i,j,both u.cont v.cont x] with y ⟨a,l,p⟩ ⟨b,m,q⟩ w
    rcases w with ⟨h,k⟩ | ⟨h,k⟩
    · exact ⟨a,l,segment_le h k l m p q⟩
    · refine ⟨b,m,fun z hz => ?_⟩
      exact (max_comm _ _).trans (segment_le h k m l q p hz)

theorem Camera.radial (C : Camera r) (x : Space) :
    ∀ᶠ y in 𝓝 x, Between x y ⊆ solid r →
      C.map '' Between x y = Between (C.map x) (C.map y) := by
  filter_upwards [C.branches.1.radial x,C.branches.2.radial x] with y ⟨d,l,e⟩ ⟨f,m,z⟩
  intro s
  have g : Linear (fun w => 3 * d w) := by
    intro a b c u v t k
    dsimp
    rw [l a b c u v t k]
    ring
  have pos : ∀ u ∈ Between x y, 0 < d u := fun u h => e h ▸ C.positive (s h)
  have eq : EqOn C.map (frac C.u C.v (fun w => 3*d w - f w) d) (Between x y) := by
    intro w hw
    have den := C.positive (s hw)
    simp only [map,frac,← e hw,← z hw,sub_div,mul_div_cancel_right₀ _ den.ne']
  rw [← edge_page] at eq pos ⊢
  rw [eq.image_eq,Spherical.Fixed.Tri.triangle C.horizontal.1 C.horizontal.2
    (linear_sub g m) l pos,← eq left,← eq mid,edge_page]

def directions (S : Set Space) (x : Space) := {v : Space | size v = 1 ∧ x + v ∈ tangent S x}

theorem compact_directions (p : PL.Polyhedral S) (x : Space) : IsCompact (directions S x) := by
  have k := (PL.Cone.closed p x).preimage (show Continuous (fun v => x+v) by fun_prop)
  exact (compact_solid 1).of_isClosed_subset
    ((isClosed_eq (show Continuous size by unfold size; fun_prop) continuous_const).inter k)
    (fun _ m => m.1.le)

private theorem uniform {P : Space → Prop} (p : ∀ᶠ y in 𝓝 x, P y) :
    ∃ t : ℝ, 0 < t ∧ ∀ v, size v = 1 → P (x + t • v) := by
  obtain ⟨U,u,k,c⟩ := mem_nhds_iff.mp p
  let f := fun z : ℝ × Space => x + z.1 • z.2
  have s : ({0} : Set ℝ) ×ˢ solid 1 ⊆ f ⁻¹' U := by
    rintro ⟨t,v⟩ ⟨rfl : t = 0,_⟩
    simpa [f] using c
  obtain ⟨O,W,a,_,m,n,d⟩ := generalized_tube_lemma isCompact_singleton (compact_solid 1)
    (k.preimage (show Continuous f by unfold f; fun_prop)) s
  obtain ⟨r,l,e⟩ := (Eventually.and
    (show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin)
    (show ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ O from
      mem_nhdsWithin_of_mem_nhds (a.mem_nhds (m (mem_singleton _))))).exists
  exact ⟨r,l,fun v hv => u (d (show (r,v) ∈ O ×ˢ W from ⟨e,n hv.le⟩))⟩

private theorem along (x v : Space) (r : ℝ) : ray x (x+v) r = x + r • v := by
  rw [ray,smul_add,← add_assoc,← add_smul,sub_add_cancel,one_smul]

private theorem sample (C : Camera r) (p : PL.Polyhedral S) (s : S ⊆ solid r) (hx : x ∈ S) :
    ∃ t : ℝ, 0 < t ∧ ∀ v ∈ directions S x, let y := x+t • v
      Between x y ⊆ S ∧ C.map '' Between x y = Between (C.map x) (C.map y) := by
  obtain ⟨t,l,u⟩ := uniform ((PL.Cone.conical p x).and ((PL.Cone.stable p x).and (C.radial x)))
  refine ⟨t,l,?_⟩
  rintro v ⟨h,m⟩
  obtain ⟨a,b,c⟩ := u v h
  have g : x + t • v ∈ tangent S x := by
    rw [← along]
    exact PL.Cone.forward l m
  have ss : Between x (x+t • v) ⊆ S := by
    rintro _ ⟨z,⟨i,j⟩,rfl⟩
    rcases i.eq_or_lt with e|e
    · simpa [← e,ray] using hx
    exact (b z ⟨e,j⟩).mpr (a.mpr g)
  exact ⟨ss,c (ss.trans s)⟩

namespace Link

def normal (x y : Space) := (size (y-x))⁻¹ • (y-x)

theorem nonzero (hx : y ≠ x) : 0 < size (y-x) := size_pos (sub_ne_zero.mpr hx)

theorem recover (hx : y ≠ x) : x + size (y-x) • normal x y = y := by
  rw [normal,smul_smul,mul_inv_cancel₀ (nonzero hx).ne',one_smul,add_sub_cancel]

theorem unit (hx : y ≠ x) : size (normal x y) = 1 := by
  rw [normal,size_scale _ (inv_pos.mpr (nonzero hx)).le,inv_mul_cancel₀ (nonzero hx).ne']

theorem member (hx : y ≠ x) (m : y ∈ tangent S x) : normal x y ∈ directions S x := by
  refine ⟨unit hx,?_⟩
  rw [← PL.Cone.scaling _ _ _ (nonzero hx),along,recover hx]
  exact m

variable {v z : Space} {t : ℝ}

theorem length (u : size v = 1) (l : 0 < t) : size (x + t • v - x) = t := by
  rw [add_sub_cancel_left,size_scale _ l.le,u,mul_one]

theorem distinct (u : size v = 1) (l : 0 < t) : x + t • v ≠ x := by
  intro e
  have h := length (x := x) u l
  rw [e,sub_self] at h
  have j : size 0 = 0 := by simp [size]
  exact l.ne (j.symm.trans h)

theorem normal_dir (u : size v = 1) (l : 0 < t) : normal x (x + t • v) = v := by
  rw [normal,length u l,add_sub_cancel_left,smul_smul,inv_mul_cancel₀ l.ne',one_smul]

theorem point_end (x y : Space) : y ∈ Between x y :=
  ⟨1,⟨zero_le_one,le_rfl⟩,by simp [ray]⟩

theorem on_segment (hx : y ≠ x) (q : y ∈ Between x z) : normal x y = normal x z := by
  obtain ⟨s,⟨a,_⟩,rfl⟩ := q
  rcases a.eq_or_lt with e|e
  · exact (hx (by simp [← e,ray])).elim
  have g : ray x z s - x = s • (z-x) := by
    rw [ray,sub_smul,one_smul,smul_sub]
    abel
  rw [normal,normal,g,size_scale _ e.le,smul_smul,mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ e.ne',mul_one]

theorem shorter (hx : y ≠ x) (hz : z ≠ x) (h : normal x y = normal x z)
    (l : size (y-x) ≤ size (z-x)) : y ∈ Between x z := by
  have a := nonzero hx
  have b := nonzero hz
  refine ⟨size (y-x) / size (z-x),⟨(div_pos a b).le,(div_le_one b).mpr l⟩,?_⟩
  calc
    _ = ray x (x + size (z-x) • normal x z) (size (y-x) / size (z-x)) := by rw [recover hz]
    _ = y := by rw [along,smul_smul,div_mul_cancel₀ _ b.ne',← h,recover hx]

theorem connected {C : Camera r} (s : S ⊆ solid r) (m : Between x y ⊆ S)
    (e : C.map '' Between x y = Between (C.map x) (C.map y)) (hx : y ≠ x) :
    normal (C.map x) (C.map y) ∈ directions (C.map '' S) (C.map x) := by
  have g : x ∈ Between x y := ⟨0,⟨le_rfl,zero_le_one⟩,by simp [ray]⟩
  apply member (fun h => hx (C.inj (s (m (point_end _ _))) (s (m g)) h))
  refine ⟨1,zero_lt_one,fun t ht => ?_⟩
  apply image_mono m
  rw [e]
  exact ⟨_,⟨ht.1.le,ht.2⟩,rfl⟩

theorem shorter_preimage {C : Camera r} (s : S ⊆ solid r) (hx : x ∈ S)
    (hy : y ∈ S) (hz : z ∈ S) (d : y ≠ x) (k : z ≠ x)
    (m : Between x z ⊆ S)
    (e : C.map '' Between x z = Between (C.map x) (C.map z))
    (h : normal (C.map x) (C.map y) = normal (C.map x) (C.map z))
    (l : size (C.map y - C.map x) ≤ size (C.map z - C.map x)) : normal x y = normal x z := by
  have v := shorter (fun w => d (C.inj (s hy) (s hx) w))
    (fun w => k (C.inj (s hz) (s hx) w)) h l
  rw [← e] at v
  obtain ⟨u,a,j⟩ := v
  exact on_segment d (C.inj (s (m a)) (s hy) j ▸ a)

theorem near {C : Camera r} (p : PL.Polyhedral S) (s : S ⊆ solid r) (hx : x ∈ S)
    (l : 0 < t) : ∀ᶠ z in 𝓝 (C.map x), ∀ y ∈ S, C.map y = z →
      y ∈ tangent S x ∧ size (y - x) < t := by
  have small : ∀ᶠ y in 𝓝 x, size (y - x) < t := by
    apply (isOpen_lt (show Continuous (fun y => size (y-x)) by unfold size; fun_prop)
      continuous_const).mem_nhds
    simpa [size] using l
  obtain ⟨V,v,a,b⟩ := mem_nhds_iff.mp ((PL.Cone.conical p x).and small)
  have k := (PL.Cone.uniform p x).1.inter_right a.isClosed_compl
  have g := (k.image_of_continuousOn (C.cont.mono (inter_subset_left.trans s))).isClosed
  have u : C.map x ∈ (C.map '' (S ∩ Vᶜ))ᶜ := by
    rintro ⟨y,⟨m,n⟩,e⟩
    exact n ((C.inj (s m) (s hx) e).symm ▸ b)
  filter_upwards [g.isOpen_compl.mem_nhds u] with z h
  intro y m e
  have w : y ∈ V := by
    by_contra d
    exact h ⟨y,⟨m,d⟩,e⟩
  exact ⟨(v w).1.mp m,(v w).2⟩

private theorem step {P : Space → Prop} (m : v ∈ directions S x) (l : 0 < t)
    (p : ∀ᶠ y in 𝓝 x, P y) :
    ∃ u ∈ Ioc (0:ℝ) t, x + u • v ∈ S ∧ P (x + u • v) := by
  obtain ⟨a,h,b⟩ := m.2
  have k : ∀ᶠ u in 𝓝 (0:ℝ), P (x + u • v) :=
    (show Continuous (fun u : ℝ => x + u • v) by fun_prop).continuousAt
      (x := 0) (by simp; exact p)
  obtain ⟨u,⟨i,j⟩,e⟩ := (Eventually.and
    (eventually_mem_set.mpr (Ioc_mem_nhdsGT (lt_min l h)))
    (k.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨u,⟨i,j.trans (min_le_left _ _)⟩,?_,e⟩
  rw [← along]
  exact b _ ⟨i,j.trans (min_le_right _ _)⟩

private theorem advance {C : Camera r} (s : S ⊆ solid r) (hx : x ∈ S)
    (mv : v ∈ directions S x) (l : 0 < t)
    (e : C.map '' Between x (x+t • v) = Between (C.map x) (C.map (x+t • v))) :
    normal (C.map x) (C.map (x+t • v)) ∈ directions (C.map '' S) (C.map x) := by
  obtain ⟨ε,p,h⟩ := mv.2
  obtain ⟨j,⟨c,d⟩,_,w⟩ := step mv (lt_min l p) (C.radial x)
  have m : Between x (x+j • v) ⊆ S := by
    rintro _ ⟨r,⟨i,k⟩,rfl⟩
    rcases i.eq_or_lt with z|z
    · simpa [← z,ray] using hx
    rw [← along,PL.Cone.ray_ray]
    exact h _ ⟨mul_pos z c,(mul_le_of_le_one_left c.le k).trans (d.trans (min_le_right _ _))⟩
  have n := distinct (x := x) mv.1 c
  have u' : x+j • v ∈ Between x (x+t • v) :=
    shorter n (distinct mv.1 l) (by rw [normal_dir mv.1 c,normal_dir mv.1 l])
      (by rw [length mv.1 c,length mv.1 l]; exact d.trans (min_le_left _ _))
  have k := mem_image_of_mem C.map u'
  rw [e] at k
  rw [← on_segment (fun a => n (C.inj (s (m (point_end _ _))) (s hx) a)) k]
  exact connected s m (w (m.trans s)) n

private theorem reverse {C : Camera r} (p : PL.Polyhedral S) (s : S ⊆ solid r) (hx : x ∈ S)
    (mv : v ∈ directions (C.map '' S) (C.map x)) (l : 0 < t)
    (e : ∀ w ∈ directions S x, C.map '' Between x (x+t • w) =
      Between (C.map x) (C.map (x+t • w))) :
    ∃ w ∈ directions S x, normal (C.map x) (C.map (x+t • w)) = v := by
  obtain ⟨u,⟨i,_⟩,⟨y,k,d⟩,m⟩ := step mv zero_lt_one (near (C := C) p s hx l)
  obtain ⟨a,b⟩ := m y k d
  have n : y ≠ x := by
    intro h
    exact distinct mv.1 i (d.symm.trans (congrArg C.map h))
  have q := member n a
  refine ⟨_,q,?_⟩
  have g : y ∈ Between x (x+t • normal x y) :=
    shorter n (distinct q.1 l) (by rw [normal_dir q.1 l]) (by rw [length q.1 l]; exact b.le)
  have f := mem_image_of_mem C.map g
  rw [e _ q,d] at f
  rw [← on_segment (distinct mv.1 i) f,normal_dir mv.1 i]


end Link

open Link

/-- The same link homeomorphism identifies all incident subpolyhedra.
This includes the links of seams and of any retained pair of colors. -/
theorem Camera.links (C : Camera r) (p : PL.Polyhedral S) (s : S ⊆ solid r) (hx : x ∈ S) :
    ∃ F : directions S x ≃ₜ directions (C.map '' S) (C.map x),
      ∀ T ⊆ S, PL.Polyhedral T → x ∈ T → ∀ v : directions S x,
        v.val ∈ directions T x ↔ (F v).val ∈ directions (C.map '' T) (C.map x) := by
  obtain ⟨t,l,a⟩ := sample C p s hx
  let y := fun v : directions S x => x + t • v.val
  have q (v : directions S x) : y v ∈ S := (a _ v.2).1 (point_end _ _)
  have n (v : directions S x) : y v ≠ x := distinct v.2.1 l
  let f : directions S x → directions (C.map '' S) (C.map x) := fun v =>
    ⟨normal (C.map x) (C.map (y v)),connected s (a _ v.2).1 (a _ v.2).2 (n v)⟩
  have e (v : directions S x) : normal x (y v) = v.val := normal_dir v.2.1 l
  have inj : Function.Injective f := by
    intro v w k
    have z : normal (C.map x) (C.map (y v)) = normal (C.map x) (C.map (y w)) :=
      congrArg Subtype.val k
    apply Subtype.ext
    rw [← e v,← e w]
    rcases le_total (size (C.map (y v)-C.map x)) (size (C.map (y w)-C.map x)) with i|i
    · exact shorter_preimage s hx (q v) (q w) (n v) (n w) (a _ w.2).1 (a _ w.2).2 z i
    · exact (shorter_preimage s hx (q w) (q v) (n w) (n v) (a _ v.2).1 (a _ v.2).2 z.symm i).symm
  have onto : Function.Surjective f := by
    intro z
    obtain ⟨v,m,k⟩ := Link.reverse p s hx z.2 l (fun v h => (a v h).2)
    exact ⟨⟨v,m⟩,Subtype.ext k⟩
  have cont : Continuous f := by
    have u : Continuous y := by unfold y; fun_prop
    have w := C.cont.comp_continuous u (fun v => s (q v))
    have d := w.sub (continuous_const (y := C.map x))
    have c := (show Continuous size by unfold size; fun_prop).comp d
    apply Continuous.subtype_mk
    exact (c.inv₀ (fun v => (nonzero (fun b => n v (C.inj (s (q v)) (s hx) b))).ne')).smul d
  let _ : CompactSpace (directions S x) := isCompact_iff_compactSpace.mp (compact_directions p x)
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨inj,onto⟩) cont,?_⟩
  intro T u h m v
  change v.val ∈ directions T x ↔ (f v).val ∈ _
  have inside : directions T x ⊆ directions S x := by
    rintro j ⟨i,w,z,b⟩
    exact ⟨i,w,z,fun k l => u (b k l)⟩
  constructor
  · intro i
    exact Link.advance (u.trans s) m i l (a _ v.2).2
  · intro i
    obtain ⟨w,j,k⟩ := Link.reverse h (u.trans s) m i l (fun w j => (a w (inside j)).2)
    have z : (⟨w,inside j⟩ : directions S x) = v := inj (Subtype.ext k)
    exact (congrArg Subtype.val z) ▸ j

theorem chart_links {R : Sketch} {p : Path} {A : Tape} {C : Camera (radius p)}
    (H : C.Fits (region A all) (rim R p all)) (m : x ∈ region A all) :
    Nonempty (directions (region A all) x ≃ₜ
      directions (C.map '' region A all) (C.map x)) := by
  obtain ⟨F,_⟩ := C.links H.flat H.inside m
  exact ⟨F⟩

private theorem local_sub (e : ∀ᶠ y in 𝓝 x, y ∈ S → y ∈ T) :
    directions S x ⊆ directions T x := by
  rintro v ⟨m,t,l,a⟩
  have h : Continuous (ray x (x+v)) := by unfold ray; fun_prop
  have n : ∀ᶠ u in 𝓝 (0:ℝ), ray x (x+v) u ∈ S → ray x (x+v) u ∈ T :=
    h.continuousAt (x := 0) (by simp [ray]; exact e)
  obtain ⟨i,j,⟨b,c⟩,g⟩ := mem_nhds_iff_exists_Ioo_subset.mp n
  refine ⟨m,min t (j/2),lt_min l (by linarith),?_⟩
  rintro u ⟨p,q⟩
  exact g (show u ∈ Ioo i j from ⟨b.trans p,by linarith [q.trans (min_le_right _ _)]⟩)
    (a _ ⟨p,q.trans (min_le_left _ _)⟩)

theorem local_eq (e : ∀ᶠ y in 𝓝 x, y ∈ S ↔ y ∈ T) :
    directions S x = directions T x :=
  Subset.antisymm (local_sub (e.mono fun _ h => h.mp)) (local_sub (e.mono fun _ h => h.mpr))

theorem Camera.below_links (C : Camera r) (S : Set Space) (l : PL.up x < 3) :
    directions (C.collared S) x = directions (C.map '' S) x := by
  apply local_eq
  filter_upwards [(isOpen_lt (show Continuous PL.up by unfold PL.up; fun_prop)
    continuous_const).mem_nhds l] with y h
  change PL.up y < 3 at h
  change (PL.up y ≤ 3+1 ∧ Extension.flatten 3 y ∈ C.map '' S) ↔ _
  rw [Extension.fixed h.le,and_iff_right (by linarith)]

theorem Camera.Fits.inside_links {C : Camera r} (H : C.Fits S T) (m : x ∈ S) (n : x ∉ T) :
    Nonempty (directions S x ≃ₜ directions (C.collared S) (C.map x)) := by
  have h := lt_of_le_of_ne (C.bounds (H.inside m)).2 (fun e => n (H.iff_top.mpr ⟨m,e⟩))
  rw [C.below_links _ h]
  obtain ⟨f,_⟩ := C.links H.flat H.inside m
  exact ⟨f⟩

/-- At the attachment plane the new directions are those of the
projected carrier together with the upward product over its rim. -/
theorem Camera.Fits.sewn_links {C : Camera r} (H : C.Fits S T) (m : x ∈ T) :
    directions (C.collared S) (C.map x) =
      directions (C.map '' S ∪ {y | 3 ≤ PL.up y ∧ xy y ∈ C.diagram T}) (C.map x) := by
  have a : PL.up (C.map x) < 3+1 := by linarith [(H.iff_top.mp m).2]
  apply local_eq
  filter_upwards [(isOpen_lt (show Continuous PL.up by unfold PL.up; fun_prop)
    continuous_const).mem_nhds a] with y h
  change PL.up y < 3+1 at h
  rw [C.collar_points H.inside,mem_union,mem_union]
  apply or_congr Iff.rfl
  change (3 ≤ PL.up y ∧ PL.up y ≤ 3+1 ∧ atLevel (xy y) 3 ∈ C.map '' S) ↔ _
  rw [H.roof,and_iff_right h.le]
  rfl

theorem Camera.Fits.collar_links {C : Camera r} (H : C.Fits S T)
    (a : 3 < PL.up x) (b : PL.up x < 4) :
    directions (C.collared S) x = directions (xy ⁻¹' C.diagram T) x := by
  apply local_eq
  have k : Continuous PL.up := by unfold PL.up; fun_prop
  filter_upwards [(isOpen_lt (continuous_const (y := 3)) k).mem_nhds a,
    (isOpen_lt k (continuous_const (y := 4))).mem_nhds b] with y l u
  exact H.product (u := xy y) (t := PL.up y) (le_of_lt l) (le_of_lt u)

theorem Joined.middle_links {V : Set Plane} (H : Joined S T V)
    (a : 3 < PL.up x) (b : PL.up x < 5) :
    directions (joint S T) x = directions (xy ⁻¹' V) x := by
  obtain ⟨B,_,_,g,m⟩ := H.band
  rw [← g]
  apply local_eq
  have k : Continuous PL.up := by unfold PL.up; fun_prop
  filter_upwards [(isOpen_lt (continuous_const (y := 3)) k).mem_nhds a,
    (isOpen_lt k (continuous_const (y := 5))).mem_nhds b] with y l u
  change xy y ∈ B.toSurface.slice (PL.up y) ↔ xy y ∈ V
  rw [m _ ⟨le_of_lt l,le_of_lt u⟩]

end
end JFlat.Disk.Unbounded.Shell.Boundary
