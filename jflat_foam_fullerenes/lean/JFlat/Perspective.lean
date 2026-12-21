/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.ProjectionCheck
import JFlat.Surround

/-! A common planar trace by perspective projection. The third
coordinate measures signed height relative to the rear faces.
Dividing all three coordinates by the same positive affine function
keeps the map one-to-one, even behind the chosen exterior face. -/
namespace JFlat.Disk.Spherical.Fixed
noncomputable section
open Set Topology Rays

structure View (w : Web) where
  v : Rays.Vec
  front : Plane
  mem : front ∈ planes w
  beyond : sees v front = true
  side : ∀ e ∈ edges w, ∃ p ∈ (planes w).filter (behind v),
    rests (endpoints w e) p = true

namespace View
variable {w : Web} (V : View w)

theorem of_test {v : Rays.Vec} (h : sight w (planes w) v = true) :
    Nonempty (View w) := by
  simp only [sight,Bool.and_eq_true,List.any_eq_true,List.all_eq_true] at h
  obtain ⟨⟨p,hp,u⟩,s⟩ := h
  exact ⟨⟨v,p,hp,u,s⟩⟩

theorem marked_view {b : Bool} (h : (w,b) ∈ marked) : Nonempty (View w) :=
  of_test (v:=eye w) (List.all_eq_true.mp views_replay (w,b) h)

def rear := (planes w).filter (behind V.v)
def apex : XYZ := (64:ℝ) • point V.v
def gap (x : XYZ) := proj V.front.v V.apex - proj V.front.v x
def floor (x : XYZ) := envelope V.rear x
def project (x : XYZ) : XYZ :=
  ((x.1 - V.apex.1) / V.gap x,(x.2.1 - V.apex.2.1) / V.gap x,
    (V.floor x - 64) / V.gap x)

theorem cast_dot (u v : Rays.Vec) : proj u (point v) = (Rays.dot u v : ℝ) := by
  simp [proj,point,Rays.dot]

theorem lin (n : Rays.Vec) (t : ℝ) (x : XYZ) :
    proj n (t • x) = t * proj n x := by simp [proj]; ring

theorem mix_proj (n : Rays.Vec) (x y : XYZ) (t : ℝ) :
    proj n (mix x y t) = (1-t) * proj n x + t * proj n y := by simp [proj,mix]; ring

theorem positive {x : XYZ} {r : ℝ} (h : Level (planes w) r x) (u : r ≤ 64) :
    0 < V.gap x := by
  have a := V.beyond
  simp only [sees,Bool.and_eq_true,decide_eq_true_eq] at a
  have k : 0 < (V.front.k : ℝ) := by exact_mod_cast a.1.1
  have e : (V.front.k : ℝ) < (Rays.dot V.front.v V.v : ℝ) := by exact_mod_cast a.2
  rw [gap,apex,lin,cast_dot]
  exact sub_pos.mpr ((h.bound _ V.mem).trans_lt
    ((mul_le_mul_of_nonneg_right u k.le).trans_lt (by linarith)))

theorem low {x : XYZ} {r : ℝ} (h : Level (planes w) r x) (z : 0 ≤ r) :
    V.floor x ≤ r := by
  apply envelope_le z
  intro p hp
  rw [← h.value z]
  exact score_le (List.mem_filter.mp hp).1 x

theorem web {x : XYZ} (h : x ∈ drawing w) :
    64 ≤ V.floor ((64:ℝ) • x) := by
  obtain ⟨e,he,t,_,rfl⟩ := h
  obtain ⟨p,hp,f⟩ := V.side e he
  have a := (List.mem_filter.mp hp).2
  simp only [behind,Bool.and_eq_true,decide_eq_true_eq] at a
  simp only [rests,Bool.and_eq_true,beq_iff_eq] at f
  have k : 0 < (p.k : ℝ) := by exact_mod_cast a.1
  apply le_trans _ (score_le hp _)
  rw [score,ite_eq_left a.1,lin,mix_proj,cast_dot,cast_dot,f.1,f.2]
  exact (le_div_iff₀ k).mpr (by linarith)

theorem below (p : Plane) (hp : p ∈ V.rear) : score p V.apex < 64 := by
  have a := (List.mem_filter.mp hp).2
  simp only [behind,Bool.and_eq_true,decide_eq_true_eq] at a
  rw [score,ite_eq_left a.1,apex,lin,cast_dot]
  have k : 0 < (p.k : ℝ) := by exact_mod_cast a.1
  exact (div_lt_iff₀ k).mpr (mul_lt_mul_of_pos_left (by exact_mod_cast a.2) (by norm_num))

theorem envelope_lt {l : List Plane} {x : XYZ} {r : ℝ} (hr : 0 < r)
    (h : ∀ p ∈ l, score p x < r) : envelope l x < r := by
  induction l with
  | nil => exact hr
  | cons p l ih =>
    exact max_lt (h p List.mem_cons_self) (ih fun q u => h q (List.mem_cons_of_mem _ u))

theorem score_mix (p : Plane) (x y : XYZ) (t : ℝ) :
    score p (mix x y t) = (1-t) * score p x + t * score p y := by
  unfold score
  split
  · rw [mix_proj]; ring
  · ring

theorem strict (y : XYZ) {t : ℝ} (z : 0 ≤ t) (u : t < 1) :
    V.floor (mix V.apex y t) < (1-t)*64 + t*V.floor y := by
  have b : 0 ≤ V.floor y := by
    unfold floor
    induction V.rear with
    | nil => exact le_rfl
    | cons _ _ ih => exact ih.trans (le_max_right _ _)
  apply envelope_lt (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr u) (by norm_num))
    (mul_nonneg z b))
  intro p hp
  rw [score_mix]
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (V.below p hp) (sub_pos.mpr u))
    (mul_le_mul_of_nonneg_left (score_le hp y) z)

theorem ray_eq {x y : XYZ} (px : 0 < V.gap x) (py : 0 < V.gap y)
    (e : V.project x = V.project y) :
    x = mix V.apex y (V.gap x / V.gap y) ∧
    V.floor x - 64 = (V.gap x / V.gap y) * (V.floor y - 64) := by
  let t := V.gap x / V.gap y
  have scale {a b : ℝ} (u : a / V.gap x = b / V.gap y) : a = t * b := by
    rw [div_eq_div_iff px.ne' py.ne'] at u
    rw [show t = V.gap x / V.gap y from rfl,div_mul_eq_mul_div,eq_div_iff py.ne']
    rw [u,mul_comm b]
  simp only [project,Prod.mk.injEq] at e
  refine ⟨?_,scale e.2.2⟩
  have line : proj V.front.v x = proj V.front.v (mix V.apex y t) := by
    have ht : t * V.gap y = V.gap x := div_mul_cancel₀ _ py.ne'
    unfold gap at ht
    rw [mix_proj]
    linarith
  have nx : x.1 = (mix V.apex y t).1 := by
    have a := scale e.1
    simp only [mix,Prod.fst_add,Prod.smul_fst,smul_eq_mul]
    linarith
  have ny : x.2.1 = (mix V.apex y t).2.1 := by
    have a := scale e.2.1
    simp only [mix,Prod.snd_add,Prod.fst_add,Prod.smul_snd,Prod.smul_fst,smul_eq_mul]
    linarith
  have a := V.beyond
  simp only [sees,Bool.and_eq_true,bne_iff_ne] at a
  have n : (V.front.v.2.2 : ℝ) ≠ 0 := by exact_mod_cast a.1.2
  unfold proj at line
  rw [nx,ny] at line
  exact Prod.ext nx (Prod.ext ny (mul_left_cancel₀ n (add_left_cancel line)))

theorem monotone {x y : XYZ} (px : 0 < V.gap x) (py : 0 < V.gap y)
    (e : V.project x = V.project y) : V.gap y ≤ V.gap x := by
  by_contra! k
  obtain ⟨a,b⟩ := V.ray_eq px py e
  have h := V.strict y (div_nonneg px.le py.le) ((div_lt_one py).mpr k)
  rw [← a] at h
  linarith

theorem faithful {x y : XYZ} (px : 0 < V.gap x) (py : 0 < V.gap y)
    (e : V.project x = V.project y) : x = y := by
  have u := (V.ray_eq px py e).1
  rw [le_antisymm (V.monotone py px e.symm) (V.monotone px py e),div_self py.ne'] at u
  simpa [mix] using u

theorem cont {X : Type} [TopologicalSpace X] {f : X → XYZ}
    (h : Continuous f) (pos : ∀ x, 0 < V.gap (f x)) : Continuous (V.project ∘ f) := by
  have k : Continuous (V.gap ∘ f) := by unfold gap proj; fun_prop
  have z : ∀ x, (V.gap ∘ f) x ≠ 0 := fun x => (pos x).ne'
  exact ((h.fst.sub continuous_const).div k z).prodMk
    (((h.snd.fst.sub continuous_const).div k z).prodMk
      ((((envelope_cont _).comp h).sub continuous_const).div k z))

end View
end
end JFlat.Disk.Spherical.Fixed
