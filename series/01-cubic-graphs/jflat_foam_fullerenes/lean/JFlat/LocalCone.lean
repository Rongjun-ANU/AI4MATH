/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Mesh

namespace JFlat.PL.Cone
noncomputable section
open Set Filter Topology
open scoped Classical

/-! In a neighborhood of any point, every incident planar face
contains the whole segment from the point to twice its displacement.
Compactness handles all parameter values over the same point,
including folded or collapsed affine faces. -/

def ray (x y : Space) (t : ℝ) : Space := (1-t) • x + t • y

def domain (b : Bool) : Set Plane :=
  ((Icc (0:ℝ) 1) ×ˢ (Icc (0:ℝ) 1)) ∩ {q | b = true → q.2 ≤ q.1}

theorem compact (b : Bool) : IsCompact (domain b) := by
  apply (isCompact_Icc.prod isCompact_Icc).inter_right
  cases b
  · simp
  · simpa using (isClosed_le (continuous_snd : Continuous (fun x : Plane => x.2))
      continuous_fst)

def atParam (p v w : Space) (q : Plane) := affinePoint p v w q.1 q.2

theorem cont (p v w : Space) : Continuous (atParam p v w) := by
  unfold atParam affinePoint
  fun_prop

theorem image (p v w : Space) (b : Bool) :
    face p v w b = atParam p v w '' domain b := by
  ext y
  constructor
  · rintro ⟨s,t,u,v,h,rfl⟩
    exact ⟨(s,t),⟨⟨u,v⟩,h⟩,rfl⟩
  · rintro ⟨⟨s,t⟩,⟨⟨u,v⟩,h⟩,rfl⟩
    exact ⟨s,t,u,v,h,rfl⟩

theorem push {K : Set Plane} (c : IsCompact K) {f : Plane → Space} (hf : Continuous f)
    (x : Space) (P : Space → Prop)
    (localP : ∀ q ∈ K, f q = x → ∀ᶠ r in 𝓝 q, r ∈ K → P (f r)) :
    ∀ᶠ y in 𝓝 x, y ∈ f '' K → P y := by
  let bad := {q | q ∈ K ∧ ¬ P (f q)}
  have h := (c.inter_right (isClosed_closure (s:=bad))).image hf
  have m : x ∉ f '' (K ∩ closure bad) := by
    rintro ⟨q,⟨k,z⟩,a⟩
    obtain ⟨r,p,u,l⟩ := mem_closure_iff_nhds.mp z _ (localP q k a)
    exact l (p u)
  filter_upwards [h.isClosed.isOpen_compl.mem_nhds m] with y n
  rintro ⟨r,k,rfl⟩
  exact of_not_not fun l => n ⟨r,⟨k,subset_closure (show r ∈ bad from ⟨k,l⟩)⟩,rfl⟩

theorem one_side {f : Plane → ℝ} (h : Continuous f) (a : Plane) :
    ∀ᶠ r in 𝓝 a, 0 ≤ f r → 0 ≤ 2 * f r - f a := by
  by_cases e : 0 < f a
  · have k := h.continuousAt (x:=a) |>.eventually
      (eventually_gt_nhds (show f a / 2 < f a by linarith))
    filter_upwards [k] with r m
    intro
    linarith
  · exact Filter.Eventually.of_forall fun r d => by linarith

def twice (a r : Plane) : Plane := (2*r.1-a.1,2*r.2-a.2)

theorem near (b : Bool) (a : Plane) :
    ∀ᶠ r in 𝓝 a, r ∈ domain b → twice a r ∈ domain b := by
  filter_upwards [one_side continuous_fst a,one_side continuous_snd a,
    one_side (f:=fun x => 1-x.1) (by fun_prop) a,one_side (f:=fun x => 1-x.2) (by fun_prop) a,
    one_side (f:=fun x => x.1-x.2) (by fun_prop) a] with r p q m n l
  rintro ⟨⟨⟨g,h⟩,⟨j,k⟩⟩,u⟩
  refine ⟨⟨⟨p g,?_⟩,⟨q j,?_⟩⟩,?_⟩
  · simp only [twice]
    linarith [m (sub_nonneg.mpr h)]
  · simp only [twice]
    linarith [n (sub_nonneg.mpr k)]
  · intro e
    simp only [twice]
    linarith [l (sub_nonneg.mpr (u e))]

def mix (a r : Plane) (t : ℝ) : Plane :=
  ((1-t/2)*a.1 + t/2*r.1,(1-t/2)*a.2 + t/2*r.2)

theorem convex {b : Bool} {a r : Plane} (ha : a ∈ domain b) (hr : r ∈ domain b)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 2) : mix a r t ∈ domain b := by
  have p : 0 ≤ 1 - t/2 := by linarith [ht.2]
  have q : 0 ≤ t/2 := by linarith [ht.1]
  have u {x y : ℝ} (j : x ∈ Icc (0:ℝ) 1) (k : y ∈ Icc (0:ℝ) 1) :
      (1-t/2)*x + t/2*y ∈ Icc (0:ℝ) 1 :=
    ⟨add_nonneg (mul_nonneg p j.1) (mul_nonneg q k.1),
      by linarith [mul_le_mul_of_nonneg_left j.2 p,mul_le_mul_of_nonneg_left k.2 q]⟩
  exact ⟨⟨u ha.1.1 hr.1.1,u ha.1.2 hr.1.2⟩,fun h =>
    add_le_add (mul_le_mul_of_nonneg_left (ha.2 h) p) (mul_le_mul_of_nonneg_left (hr.2 h) q)⟩

def Extends (S : Set Space) (x : Space) :=
  ∀ᶠ y in 𝓝 x, y ∈ S → ∀ t ∈ Icc (0:ℝ) 2, ray x y t ∈ S

theorem stretch (p v w : Space) (b : Bool) (x : Space) : Extends (face p v w b) x := by
  rw [image]
  apply push (compact b) (cont _ _ _)
  rintro q h rfl
  filter_upwards [near b q] with r d
  intro m t ht
  refine ⟨_,convex h (d m) ht,?_⟩
  apply Prod.ext
  · simp [atParam,affinePoint,mix,twice,ray]; ring
  apply Prod.ext <;> simp [atParam,affinePoint,mix,twice,ray] <;> ring

theorem uniform {S : Set Space} (m : Polyhedral S) (x : Space) : IsCompact S ∧ Extends S x := by
  induction m with
  | empty => exact ⟨isCompact_empty,Filter.Eventually.of_forall fun _ a => a.elim⟩
  | page p v w b => exact ⟨by rw [image]; exact (compact _).image (cont _ _ _),stretch _ _ _ _ _⟩
  | join _ _ a b =>
    refine ⟨a.1.union b.1,?_⟩
    filter_upwards [a.2,b.2] with y l r
    rintro (h|h) t u
    · exact Or.inl (l h t u)
    · exact Or.inr (r h t u)

/-! All assembled supports are locally actual cones. Use one
neighborhood simultaneously for every shrinking factor on [0,1]. -/

variable {S : Set Space} {x y : Space}

theorem ray_ray (x y : Space) (s t : ℝ) :
    ray x (ray x y s) t = ray x y (t*s) := by
  apply Prod.ext
  · simp [ray]; ring
  apply Prod.ext <;> simp [ray] <;> ring

theorem ray_fst (x : Space) : Continuous (fun p : Space × ℝ => ray x p.1 p.2) := by
  unfold ray
  fun_prop

theorem tube (h : Extends S x) :
    ∀ᶠ y in 𝓝 x, ∀ t ∈ Icc (0:ℝ) 1, ray x y t ∈ S →
      ∀ s ∈ Icc (0:ℝ) 2, ray x y (s*t) ∈ S := by
  obtain ⟨U,u,k,c⟩ := mem_nhds_iff.mp h
  have f : ({x} : Set Space) ×ˢ Icc (0:ℝ) 1 ⊆ (fun p : Space × ℝ => ray x p.1 p.2) ⁻¹' U := by
    rintro ⟨y,t⟩ ⟨rfl : y = x,_⟩
    simpa [ray,← add_smul] using c
  obtain ⟨O,W,a,_,m,n,b⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc
    (k.preimage (ray_fst x)) f
  filter_upwards [a.mem_nhds (m (mem_singleton x))] with y hy
  intro t ht l s hs
  rw [← ray_ray]
  exact u (b (show (y,t) ∈ O ×ˢ W from ⟨hy,n ht⟩)) l s hs

theorem stable (p : Polyhedral S) (x : Space) :
    ∀ᶠ y in 𝓝 x, ∀ t ∈ Ioc (0:ℝ) 1, ray x y t ∈ S ↔ y ∈ S := by
  obtain ⟨c,h⟩ := uniform p x
  filter_upwards [h,tube h] with y a b
  intro t ht
  constructor
  · intro m
    let R := Icc (0:ℝ) 1 ∩ (ray x y ⁻¹' S)
    have e : Continuous (ray x y) := (ray_fst x).comp (continuous_const.prodMk continuous_id)
    have k : IsCompact R := isCompact_Icc.inter_right (c.isClosed.preimage e)
    obtain ⟨r,⟨hr,q⟩,g⟩ := k.exists_isMaxOn ⟨t,⟨ht.1.le,ht.2⟩,m⟩ continuousOn_id
    have tr : t ≤ r := g (show t ∈ R from ⟨⟨ht.1.le,ht.2⟩,m⟩)
    have pr := ht.1.trans_le tr
    have z : r = 1 := by
      by_contra d
      have l : r < 1 := lt_of_le_of_ne hr.2 d
      let s := min 2 (1/r)
      have ps : 1 < s := lt_min (by norm_num) ((lt_div_iff₀ pr).mpr (by simpa using l))
      have sr : s*r ≤ 1 := (le_div_iff₀ pr).mp (min_le_right _ _)
      have sr' : r < s*r := by simpa using mul_lt_mul_of_pos_right ps pr
      exact sr'.not_ge (g (show s*r ∈ R from ⟨⟨pr.le.trans sr'.le,sr⟩,
        b r hr q s ⟨by linarith,min_le_left _ _⟩⟩))
    change ray x y r ∈ S at q
    simpa [z,ray] using q
  · exact fun m => a m t ⟨ht.1.le,by linarith [ht.2]⟩

def tangent (S : Set Space) (x : Space) : Set Space :=
  {y | ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioc (0:ℝ) ε, ray x y t ∈ S}

theorem conical (p : Polyhedral S) (x : Space) :
    ∀ᶠ y in 𝓝 x, y ∈ S ↔ y ∈ tangent S x := by
  filter_upwards [stable p x] with y q
  refine ⟨fun h => ⟨1,zero_lt_one,fun t k => (q t k).mpr h⟩,?_⟩
  rintro ⟨u,h,a⟩
  have m := lt_min h zero_lt_one
  exact (q _ ⟨m,min_le_right _ _⟩).mp (a _ ⟨m,min_le_left _ _⟩)

theorem forward {r : ℝ} (a : 0 < r) (m : y ∈ tangent S x) : ray x y r ∈ tangent S x := by
  obtain ⟨u,h,k⟩ := m
  refine ⟨u/r,div_pos h a,fun t b => ?_⟩
  rw [ray_ray]
  exact k _ ⟨mul_pos b.1 a,(le_div_iff₀ a).mp b.2⟩

theorem scaling (S : Set Space) (x y : Space) {r : ℝ} (a : 0 < r) :
    ray x y r ∈ tangent S x ↔ y ∈ tangent S x := by
  refine ⟨fun h => ?_,forward a⟩
  have g := forward (inv_pos.mpr a) h
  rw [ray_ray,inv_mul_cancel₀ a.ne'] at g
  simpa [ray] using g

def box : Set Space :=
  Icc ((-1,-1,-1) : Space) (1,1,1)

theorem small_box (p : Polyhedral S) (x : Space) :
    ∃ r : ℝ, 0 < r ∧ ∀ v ∈ box, x + r • v ∈ S ↔ x + v ∈ tangent S x := by
  obtain ⟨U,u,k,c⟩ := mem_nhds_iff.mp (conical p x)
  have f : ({0} : Set ℝ) ×ˢ box ⊆ (fun z : ℝ × Space => x + z.1 • z.2) ⁻¹' U := by
    rintro ⟨t,v⟩ ⟨rfl : t = 0,_⟩
    simpa using c
  obtain ⟨O,W,a,_,m,n,b⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc
    (k.preimage (by fun_prop)) f
  obtain ⟨r,rp,ro⟩ := (Filter.Eventually.and
    (show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin)
    (show ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ O from
      mem_nhdsWithin_of_mem_nhds (a.mem_nhds (m (mem_singleton _))))).exists
  refine ⟨r,rp,fun v hv => ?_⟩
  have d : x + r • v ∈ U := b (show (r,v) ∈ O ×ˢ W from ⟨ro,n hv⟩)
  have l : ray x (x+v) r = x + r • v := by
    rw [ray,smul_add,← add_assoc,← add_smul,sub_add_cancel,one_smul]
  exact (show x + r • v ∈ S ↔ x + r • v ∈ tangent S x from u d).trans
    (l ▸ scaling S x (x+v) rp)

theorem radial {S : Set Space} (p : Polyhedral S) (x y : Space) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ z in 𝓝 y, ray x z r ∈ S ↔ z ∈ tangent S x := by
  obtain ⟨U,u,k,c⟩ := mem_nhds_iff.mp (conical p x)
  have a : Continuous (ray x y) := (ray_fst x).comp (continuous_const.prodMk continuous_id)
  have q : ∀ᶠ r in 𝓝 (0:ℝ), ray x y r ∈ U :=
    a.continuousAt (x:=0) (k.mem_nhds (by simpa [ray] using c))
  obtain ⟨r,m,n⟩ := (Filter.Eventually.and
    (show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin)
    (show ∀ᶠ r in 𝓝[>] (0:ℝ), ray x y r ∈ U from mem_nhdsWithin_of_mem_nhds q)).exists
  refine ⟨r,m,?_⟩
  have e : Continuous (fun z => ray x z r) := (ray_fst x).comp (continuous_id.prodMk continuous_const)
  filter_upwards [e.continuousAt (x:=y) (k.mem_nhds n)] with z h
  exact Iff.trans (u h) (scaling _ _ _ m)

theorem closed {S : Set Space} (p : Polyhedral S) (x : Space) : IsClosed (tangent S x) := by
  rw [isClosed_iff_frequently]
  intro y h
  obtain ⟨r,_,a⟩ := radial p x y
  have e : Continuous (fun z => ray x z r) := (ray_fst x).comp (continuous_id.prodMk continuous_const)
  apply a.self_of_nhds.mp
  have b : IsClosed ((fun z => ray x z r) ⁻¹' S) := (uniform p x).1.isClosed.preimage e
  apply isClosed_iff_frequently.mp b
  exact (h.and_eventually a).mono fun _ m => m.2.mpr m.1

theorem expand {S : Set Space} (x y : Space) {s : ℝ} (p : 0 < s)
    (m : ray x y s ∈ closure S) :
    y ∈ closure {z | ∃ r : ℝ, 0 < r ∧ ray x z r ∈ S} := by
  let g := fun z => ray x z s⁻¹
  have e : Continuous g := (ray_fst x).comp (continuous_id.prodMk continuous_const)
  have v : g '' S ⊆ {z | ∃ r : ℝ, 0 < r ∧ ray x z r ∈ S} := by
    rintro _ ⟨z,k,rfl⟩
    exact ⟨s,p,by unfold g; rw [ray_ray,mul_inv_cancel₀ p.ne']; simpa [ray] using k⟩
  have a := closure_mono v (image_closure_subset_closure_image e (mem_image_of_mem g m))
  have h : g (ray x y s) = y := by
    unfold g
    rw [ray_ray,inv_mul_cancel₀ p.ne']
    simp [ray]
  exact h ▸ a

end
end JFlat.PL.Cone
