/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.EulerMesh
import JFlat.LocalCone

/-! A third slice allows convex pieces of any dimension. A nonempty
compact convex set contributes one. This also works for intersections
of pieces from unrelated presentations, including degenerate ones. -/

namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep
noncomputable section
open Set Filter Topology Rays
open scoped Classical

variable {n : ℕ} {f g : XYZ → ℤ} {z w : ℤ} {S T : Piece}

theorem Measure.sub (a : Measure n f z) (b : Measure n g w) :
    Measure n (fun x => f x - g x) (z-w) := by
  induction n generalizing f g z w with
  | zero =>
    rw [Measure]
    rw [Measure] at a b
    filter_upwards [a,b] with s h k
    rw [Finset.sum_sub_distrib,h,k]
  | succ n ih =>
    rw [Measure] at a b ⊢
    filter_upwards [a,b] with t h k
    obtain ⟨u,⟨d,j,p⟩,l⟩ := h
    obtain ⟨v,⟨e,r,q⟩,m⟩ := k
    refine ⟨fun y => u y - v y,⟨fun x => d x - e x,?_,?_⟩,fun y => ?_⟩
    · filter_upwards [j,r] with s h k
      rw [Finset.sum_sub_distrib,h,k]
    · intro x
      filter_upwards [p x,q x] with y s t
      omega
    · convert ih (l y) (m y) using 1
      ext x
      unfold level
      split <;> simp

theorem Measure.union {a b c : ℤ} (p : Measure 3 (char S) a)
    (q : Measure 3 (char T) b) (r : Measure 3 (char (S ∩ T)) c) :
    Measure 3 (char (S ∪ T)) (a+b-c) := by
  convert (p.add q).sub r using 1
  ext x
  by_cases h : x ∈ S <;> by_cases k : x ∈ T <;> simp [char,h,k]

def Straight (S : Piece) :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ u ∈ Icc (0:ℝ) 1, PL.Cone.ray x y u ∈ S

theorem Straight.inter (p : Straight S) (q : Straight T) : Straight (S ∩ T) :=
  fun x hx y hy u hu => ⟨p x hx.1 y hy.1 u hu,q x hx.2 y hy.2 u hu⟩

theorem blank (n : ℕ) : Measure n (char ∅) 0 := by
  convert zero n using 1
  ext x
  simp [char]

theorem Jump.closed {a b : ℝ} (h : a ≤ b) :
    Jump (fun x => if a ≤ x ∧ x ≤ b then 1 else 0) 1 := by
  refine ⟨_,singleton b 1,fun x => ?_⟩
  rcases lt_trichotomy x b with l|rfl|l
  · by_cases d : a ≤ x
    · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (eventually_lt_nhds l)]
        with y (p : x < y) q
      simp [d,d.trans p.le,l.le,q.le,l.ne]
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (eventually_lt_nhds (lt_of_not_ge d))]
        with y q
      simp [d,q.not_ge,l.ne]
  · filter_upwards [self_mem_nhdsWithin] with y (p : x < y)
    simp [h,p.not_ge]
  · filter_upwards [self_mem_nhdsWithin] with y (p : x < y)
    simp [l.ne',l.not_ge,(l.trans p).not_ge]

theorem compact_slice (p : IsCompact S) (q : Straight S) (r : S.Nonempty)
    (d : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y, (fiber S t y).Nonempty →
      IsCompact (fiber S t y) → Straight (fiber S t y) →
      Measure n (char (fiber S t y)) 1) :
    Measure (n+1) (char S) 1 := by
  rw [Measure]
  filter_upwards [d] with t h
  have a : Continuous (height t) := by simp [height]; fun_prop
  obtain ⟨x,hx,m⟩ := p.exists_isMinOn r a.continuousOn
  obtain ⟨y,hy,l⟩ := p.exists_isMaxOn r a.continuousOn
  refine ⟨_,Jump.closed (m hy),fun v => ?_⟩
  rw [cut]
  split
  · rename_i hv
    apply h
    · have c : Continuous (fun u => height t (PL.Cone.ray x y u)) :=
        a.comp (by unfold PL.Cone.ray; fun_prop)
      obtain ⟨u,hu,g⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num)
        c.continuousOn (show v ∈ Icc _ _ by simpa [PL.Cone.ray] using hv)
      exact ⟨_,q _ hx _ hy u hu,g⟩
    · exact p.inter_right (isClosed_eq a continuous_const)
    · rintro b ⟨hb,e⟩ c ⟨hc,f⟩ u hu
      exact ⟨q b hb c hc u hu,by simp only [PL.Cone.ray,map_add,map_smul,smul_eq_mul,e,f]; ring⟩
  · rename_i hv
    have e : fiber S t v = ∅ := not_nonempty_iff_eq_empty.mp (by
      rintro ⟨x,hh,rfl⟩
      exact hv ⟨m hh,l hh⟩)
    rw [e]
    exact blank _

theorem three {a b c : ℝ} (ab : b < a) (bc : c < b) {x y : XYZ}
    (u : height a x = height a y) (v : height b x = height b y)
    (w : height c x = height c y) : x = y := by
  simp only [height,LinearMap.coe_mk,AddHom.coe_mk] at u v w
  have e : x.2.1-y.2.1 + (a+b)*(x.2.2-y.2.2) = 0 :=
    (mul_eq_zero.mp (show (a-b)*(x.2.1-y.2.1+(a+b)*(x.2.2-y.2.2)) = 0 by
      linarith only [u,v])).resolve_left (sub_pos.mpr ab).ne'
  have d : x.2.1-y.2.1 + (b+c)*(x.2.2-y.2.2) = 0 :=
    (mul_eq_zero.mp (show (b-c)*(x.2.1-y.2.1+(b+c)*(x.2.2-y.2.2)) = 0 by
      linarith only [v,w])).resolve_left (sub_pos.mpr bc).ne'
  have g : x.2.2 = y.2.2 := sub_eq_zero.mp ((mul_eq_zero.mp
    (show (a-c)*(x.2.2-y.2.2) = 0 by linarith only [d,e])).resolve_left
      (sub_pos.mpr (bc.trans ab)).ne')
  rw [g,sub_self,mul_zero,add_zero] at e
  have k := sub_eq_zero.mp e
  rw [g,k] at u
  exact Prod.ext (add_right_cancel u) (Prod.ext k g)

theorem solid (p : IsCompact S) (q : Straight S) (r : S.Nonempty) :
    Measure 3 (char S) 1 := by
  apply compact_slice p q r
  filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
  intro i hi pi qi
  apply compact_slice pi qi hi
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (eventually_lt_nhds ha)]
    with b (hb : 0 < b) ba
  intro j hj pj qj
  apply compact_slice pj qj hj
  filter_upwards [mem_nhdsWithin_of_mem_nhds (eventually_lt_nhds hb)] with c cb
  rintro k ⟨x,hx⟩ _ _
  have u : fiber (fiber (fiber S a i) b j) c k = {x} := by
    ext y
    exact ⟨fun h => three ba cb (h.1.1.2.trans hx.1.1.2.symm)
      (h.1.2.trans hx.1.2.symm) (h.2.trans hx.2.symm),fun e => (show y = x from e).symm ▸ hx⟩
  rw [u]
  exact vertex _ _

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep
