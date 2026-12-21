/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellEvaluation

/-! A piecewise projective chart of the entire solid octahedron. A small
patch on its positive face is depressed so the rest of the boundary
flattens at height three. -/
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

abbrev solid (r : ℝ) := {x : Space | size x ≤ r}

theorem compact_solid (r : ℝ) : IsCompact (solid r) := by
  have h : IsCompact (Icc (-r) r ×ˢ Icc (-r) r ×ˢ Icc (-r) r) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  apply h.of_isClosed_subset (isClosed_le (by unfold size; fun_prop) continuous_const)
  intro p eq
  change |p.1| + |p.2.1| + |p.2.2| ≤ r at eq
  exact ⟨abs_le.mp (by linarith [abs_nonneg p.2.1,abs_nonneg p.2.2]),
    abs_le.mp (by linarith [abs_nonneg p.1,abs_nonneg p.2.2]),
    abs_le.mp (by linarith [abs_nonneg p.1,abs_nonneg p.2.1])⟩

structure Camera (r : ℝ) where
  a : ℝ
  b : ℝ
  δ : ℝ
  ha : 0 < a
  hb : 0 < b
  pos : 0 < δ
  gap : δ ≤ r - a - b

namespace Camera
variable (C : Camera r)

def u (x : Space) := x.1 - C.a
def v (x : Space) := x.2.1 - C.b
def d (x : Space) := |C.u x| + |C.v x|
def cap (x : Space) := max (2*C.δ - C.d x) 0
def D (x : Space) := r - x.1 - x.2.1 - x.2.2 + C.d x + C.cap x - C.δ
def F (x : Space) := r - size x + C.cap x
def map (x : Space) : Space := (C.u x / C.D x, C.v x / C.D x, 3 - C.F x / C.D x)

theorem bound (h : x ∈ solid r) :
    C.δ ≤ C.D x ∧ 0 ≤ C.F x ∧ C.F x ≤ 2 * C.D x := by
  change size x ≤ r at h
  have s : x.1 + x.2.1 + x.2.2 ≤ size x :=
    add_le_add (add_le_add (le_abs_self _) (le_abs_self _)) (le_abs_self _)
  have t : 2*C.δ - C.d x ≤ C.cap x := le_max_left _ _
  have n : 0 ≤ C.cap x := le_max_right _ _
  have e : 0 ≤ C.d x := add_nonneg (abs_nonneg _) (abs_nonneg _)
  unfold D F
  refine ⟨by linarith, by linarith, ?_⟩
  linarith

theorem positive (h : x ∈ solid r) : 0 < C.D x := C.pos.trans_le (C.bound h).1

theorem bounds (h : x ∈ solid r) : 1 ≤ up (C.map x) ∧ up (C.map x) ≤ 3 := by
  have a := C.positive h
  obtain ⟨_,b,c⟩ := C.bound h
  change 1 ≤ 3 - C.F x / C.D x ∧ 3 - C.F x / C.D x ≤ 3
  constructor
  · linarith [(div_le_iff₀ a).mpr c]
  · exact sub_le_self _ (div_nonneg b a.le)

theorem top (h : x ∈ solid r) :
    up (C.map x) = 3 ↔ size x = r ∧ 2*C.δ ≤ C.d x := by
  change 3 - C.F x / C.D x = 3 ↔ _
  have n : 0 ≤ C.cap x := le_max_right _ _
  have t : 2*C.δ - C.d x ≤ C.cap x := le_max_left _ _
  rw [sub_eq_self, div_eq_zero_iff, or_iff_left (C.positive h).ne', F]
  change size x ≤ r at h
  constructor
  · intro k
    constructor <;> linarith
  · rintro ⟨e,b⟩
    rw [cap,max_eq_right (sub_nonpos.mpr b), e, sub_self, add_zero]

theorem cont : ContinuousOn C.map (solid r) := by
  have den : Continuous C.D := by unfold D cap d u v; fun_prop
  have num : Continuous C.F := by unfold F cap d u v size; fun_prop
  have ne : ∀ x ∈ solid r, C.D x ≠ 0 := fun _ h => (C.positive h).ne'
  exact ((show Continuous C.u by unfold u; fun_prop).continuousOn.div den.continuousOn ne).prodMk
    (((show Continuous C.v by unfold v; fun_prop).continuousOn.div den.continuousOn ne).prodMk
      (continuousOn_const.sub (num.continuousOn.div den.continuousOn ne)))

private theorem direction {x y a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (e : x / a = y / b) : x = a / b * y := by
  rw [div_mul_eq_mul_div, eq_div_iff hb.ne', mul_comm a]
  exact (div_eq_div_iff ha.ne' hb.ne').mp e

private theorem estimate {x y t a : ℝ} (e : x = t*y + a) (p : 0 < t) (ha : 0 ≤ a) :
    |x| ≤ t*|y| + a := by
  rw [e]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos p,abs_of_nonneg ha]

private theorem strict {t : ℝ} (p : 0 < t) (l : t < 1)
    (u' : C.u x = t*C.u y) (v' : C.v x = t*C.v y)
    (den : C.D x = t*C.D y) : t*C.F y < C.F x := by
  have dd : C.d x = t*C.d y := by
    rw [d,d,u',v',abs_mul,abs_mul,abs_of_pos p,mul_add]
  have cc : t*C.cap y ≤ C.cap x := by
    rw [cap,cap,dd, mul_max_of_nonneg _ _ p.le,mul_zero]
    apply max_le_max _ le_rfl
    linarith only [mul_le_of_le_one_left C.pos.le l.le]
  have q := sub_pos.mpr l
  let h := (1-t)*(r-C.a-C.b-C.δ) + (C.cap x - t*C.cap y)
  have nn : 0 ≤ h :=
    add_nonneg (mul_nonneg q.le (sub_nonneg.mpr C.gap)) (sub_nonneg.mpr cc)
  unfold u at u'
  unfold v at v'
  have A : x.1 = t*y.1 + (1-t)*C.a := by linarith only [u']
  have B : x.2.1 = t*y.2.1 + (1-t)*C.b := by linarith only [v']
  have H : x.2.2 = t*y.2.2 + h := by
    unfold D at den
    unfold h
    linarith only [den,A,B,dd]
  have z := estimate H p nn
  unfold h at z
  unfold F size
  linarith only [estimate A p (mul_nonneg q.le C.ha.le),
    estimate B p (mul_nonneg q.le C.hb.le), z, mul_pos q C.pos]

private theorem den_le (hx : x ∈ solid r) (hy : y ∈ solid r) (e : C.map x = C.map y) :
    C.D y ≤ C.D x := by
  have a := C.positive hx
  have b := C.positive hy
  by_contra! lt
  have h := C.strict (div_pos a b) ((div_lt_one b).mpr lt)
    (direction a b (congrArg Prod.fst e)) (direction a b (congrArg (fun z => z.2.1) e))
    (div_mul_cancel₀ _ b.ne').symm
  have g : 3 - C.F x / C.D x = 3 - C.F y / C.D y := congrArg PL.up e
  exact h.ne (direction a b (sub_right_inj.mp g)).symm

theorem inj : InjOn C.map (solid r) := by
  intro x hx y hy e
  have d₀ := le_antisymm (C.den_le hy hx e.symm) (C.den_le hx hy e)
  have a := C.positive hx
  have b := C.positive hy
  have f := direction a b (show C.u x / C.D x = C.u y / C.D y from congrArg Prod.fst e)
  have g := direction a b (show C.v x / C.D x = C.v y / C.D y from congrArg (fun z => z.2.1) e)
  rw [d₀,div_self b.ne',one_mul] at f g
  have d₁ : C.d x = C.d y := by rw [d,d,f,g]
  have c₁ : C.cap x = C.cap y := by rw [cap,cap,d₁]
  unfold u at f
  unfold v at g
  unfold D at d₀
  ext <;> linarith only [d₀,d₁,c₁,f,g]

theorem embedding : IsClosedEmbedding (fun x : solid r => C.map x.val) := by
  let _ : CompactSpace (solid r) := isCompact_iff_compactSpace.mp (compact_solid r)
  exact C.cont.domRestrict.isClosedEmbedding (fun x y e => Subtype.ext (C.inj x.2 y.2 e))

end Camera
private def ordinates (S : Set Space) (a : ℝ) : Set ℝ :=
  {b | ∃ x ∈ S, x.1 = a ∧ x.2.1 = b}

private theorem section_finite {a : ℝ} (h : a ≠ x.1) :
    (ordinates (Between x y) a).Finite := by
  apply Set.Subsingleton.finite
  rintro b ⟨_,⟨s,_,rfl⟩,e,rfl⟩ c ⟨_,⟨t,_,rfl⟩,f,rfl⟩
  change (1-s)*x.1 + s*y.1 = a at e
  change (1-t)*x.1 + t*y.1 = a at f
  have d : y.1 ≠ x.1 := by
    intro k
    rw [k] at e
    exact h (by linarith)
  have eq := (mul_eq_zero.mp (show (s-t)*(y.1-x.1) = 0 by linarith)).resolve_right
    (sub_ne_zero.mpr d)
  rw [sub_eq_zero.mp eq]

private theorem sparse (w : Wires S) :
    ∃ B : Set ℝ, B.Finite ∧ ∀ a ∉ B, (ordinates S a).Finite := by
  induction w with
  | nil =>
    refine ⟨∅,finite_empty,fun a _ => ?_⟩
    simp [ordinates]
  | @cons A B h _ ih =>
    obtain ⟨x,y,rfl⟩ := h
    obtain ⟨s,hs,t⟩ := ih
    refine ⟨insert x.1 s,hs.insert _,fun a g => ?_⟩
    rw [mem_insert_iff, not_or] at g
    apply ((section_finite (y := y) g.1).union (t a g.2)).subset
    rintro b ⟨q,m,e,f⟩
    exact m.elim (fun n => Or.inl ⟨q,n,e,f⟩) (fun n => Or.inr ⟨q,n,e,f⟩)

/-- The center of the exceptional patch and its clearance come from
the actual boundary. No bounds on its number of edges are needed. -/
theorem avoid (hr : 0 < r) (w : Wires S) :
    ∃ C : Camera r, ∀ x ∈ S, 2 * C.δ ≤ C.d x := by
  obtain ⟨s,hs,t⟩ := sparse w
  have inf := Ioo_infinite (show (0:ℝ) < r/3 by linarith)
  obtain ⟨a,⟨ha,ha'⟩,ka⟩ := inf.exists_notMem_finite hs
  obtain ⟨b,⟨hb,hb'⟩,kb⟩ := inf.exists_notMem_finite (t a ka)
  have p : 0 < r - a - b := by linarith
  rcases S.eq_empty_or_nonempty with e|ne
  · exact ⟨⟨a,b,_,ha,hb,p,le_rfl⟩,by simp [e]⟩
  let f := fun x : Space => |x.1 - a| + |x.2.1 - b|
  obtain ⟨x,hx,m⟩ := (PL.Cone.uniform w.poly 0).1.exists_isMinOn ne
    (show ContinuousOn f S by unfold f; fun_prop)
  have k : 0 < f x := by
    by_contra! h
    unfold f at h
    apply kb
    refine ⟨x,hx,sub_eq_zero.mp (abs_eq_zero.mp ?_),sub_eq_zero.mp (abs_eq_zero.mp ?_)⟩ <;>
      linarith [abs_nonneg (x.1-a),abs_nonneg (x.2.1-b)]
  refine ⟨⟨a,b,min (f x/2) (r-a-b),ha,hb,lt_min (by linarith) p,min_le_right _ _⟩, ?_⟩
  intro y hy
  change 2 * min (f x/2) (r-a-b) ≤ f y
  exact le_trans (by linarith [min_le_left (f x/2) (r-a-b)]) (m hy)

theorem scale_wires (w : Wires S) (r : ℝ) : Wires (level S r) := by
  induction w with
  | nil => rw [level,image_empty]; exact .nil
  | cons h _ ih =>
    obtain ⟨x,y,rfl⟩ := h
    rw [level,image_union]
    refine .cons ⟨r • x, r • y, ?_⟩ ih
    rw [Between,Between,image_image]
    congr 1
    funext t
    simp only [ray,smul_add,smul_comm r]

end
end JFlat.Disk.Unbounded.Shell.Boundary
