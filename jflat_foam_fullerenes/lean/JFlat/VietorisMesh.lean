/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.VietorisRecursion
import Mathlib.Analysis.Normed.Module.Convex

/-! A subdivision by successive midpoints. Each output word stays in
every convex set containing its input. A uniform contraction factor
depends only on the upper bound for the word length. -/

namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris
noncomputable section
open Set Topology Rays
open scoped Classical

variable {x y z : XYZ} {r t δ ε R : ℝ} {S T : Piece} {v w q : Word} {L : List Piece}

def MeshBound (r : ℝ) (w : Word) := ∀ x ∈ w, ∀ y ∈ w, dist x y ≤ r

def Small (S : Piece) (r : ℝ) (w : Word) := InSet w S ∧ MeshBound r w

theorem MeshBound.sub (h : MeshBound r w) (i : v.Sublist w) : MeshBound r v :=
  fun _ a _ b => h _ (i.subset a) _ (i.subset b)

theorem Small.sub (h : Small S r w) (i : v.Sublist w) : Small S r v :=
  ⟨h.1.sub i,h.2.sub i⟩

theorem Small.mono (h : Small S r w) (i : r ≤ R) : Small S R w :=
  ⟨h.1,fun _ a _ b => (h.2 _ a _ b).trans i⟩

theorem ball (x : XYZ) (r : ℝ) : Straight (Metric.closedBall x r) := by
  intro y i z j u m
  exact convex_closedBall x r i j (sub_nonneg.mpr m.2) m.1 (by ring)

open PL.Cone (ray)

def center : Word → XYZ
  | [] => 0
  | [x] => x
  | x::y::w => ray x (center (y::w)) (1/2)

theorem center_mem (s : Straight S) (j : InSet w S) (n : w ≠ []) : center w ∈ S := by
  induction w with
  | nil => contradiction
  | cons x w ih =>
    have a := j x (by simp)
    cases w with
    | nil => exact a
    | cons y w =>
      rw [center]
      exact s x a _ (ih (j.sub (List.sublist_cons_self ..)) (by simp)) _ (by
        constructor <;> norm_num)

theorem half_dist (x y z : XYZ) : dist (ray x y (1/2)) z ≤ (dist x z + dist y z)/2 := by
  have h : ray x y (1/2) - z = (1/2:ℝ) • ((x-z)+(y-z)) := by
    unfold PL.Cone.ray
    ext <;> simp <;> ring
  rw [dist_eq_norm,h,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2),
    dist_eq_norm,dist_eq_norm]
  linarith [norm_add_le (x-z) (y-z)]

def rate (n : ℕ) := 1 - (1/2:ℝ)^n

theorem rate_mono {a b : ℕ} (l : a ≤ b) : rate a ≤ rate b :=
  sub_le_sub_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) l) _

theorem rate_nonneg (n : ℕ) : 0 ≤ rate n := by
  simpa [rate] using rate_mono (Nat.zero_le n)

theorem center_bound (r₀ : 0 ≤ r) (a : MeshBound r w) (e : z ∈ w) :
    dist (center w) z ≤ rate w.length * r := by
  induction w with
  | nil => simp at e
  | cons x w ih =>
    cases w with
    | nil =>
      rw [List.mem_singleton.mp e,center,dist_self]
      exact mul_nonneg (rate_nonneg _) r₀
    | cons y w =>
      have sub := List.sublist_cons_self x (y::w)
      have u := a.sub sub
      rw [center]
      apply (half_dist ..).trans
      rcases List.mem_cons.mp e with rfl|m
      · have t : InSet (y::w) (Metric.closedBall z r) :=
          fun _ h => a _ (sub.subset h) z (by simp)
        have k : dist (center (y::w)) z ≤ r := center_mem (ball _ _) t (by simp)
        have g := mul_le_mul_of_nonneg_right
          (rate_mono (show 1 ≤ (z::y::w).length by simp)) r₀
        apply le_trans _ g
        rw [dist_self]
        simp [rate]
        linarith
      have k := ih u m
      have g := a _ (List.mem_cons_self ..) _ (sub.subset m)
      change _ ≤ rate ((y::w).length + 1) * r
      unfold rate at k ⊢
      rw [pow_succ]
      linarith

def subdiv := fan center

theorem subdiv_inside (s : Straight S) (j : InSet w S) (h : subdiv (pt w) v ≠ 0) :
    InSet v S := fan_image (fun _ e => center_mem s (j.sub e)) h

theorem smaller (r₀ : 0 ≤ r) (a : MeshBound r w) (h : subdiv (pt w) v ≠ 0) :
    MeshBound (rate w.length * r) v := by
  suffices ∀ t : Word, MeshBound r t → ∀ u, subdiv (pt t) u ≠ 0 →
      MeshBound (rate t.length * r) u from this w a v h
  apply by_faces
  intro t ih m u g
  by_cases e : t = []
  · rw [e,subdiv,fan_nil] at g
    simp [atom g,MeshBound]
  obtain ⟨p,l,k,d,rfl⟩ := fan_face (p:=center) e g
  have i := (face k).1
  have b : InSet p (Metric.closedBall (center t) (rate t.length * r)) := by
    intro x j
    rw [Metric.mem_closedBall,dist_comm]
    exact center_bound r₀ m (i.subset j)
  have z := subdiv_inside (ball _ _) b d
  intro x o y f
  rcases List.mem_cons.mp o with rfl|o <;> rcases List.mem_cons.mp f with rfl|f
  · rw [dist_self]; exact mul_nonneg (rate_nonneg _) r₀
  · rw [dist_comm]; exact z _ f
  · exact z _ o
  exact (ih p k (m.sub i) l d _ o _ f).trans
    (mul_le_mul_of_nonneg_right (rate_mono i.length_le) r₀)

def refineMesh : ℕ → Op
  | 0 => LinearMap.id
  | n+1 => subdiv.comp (refineMesh n)

theorem refine_grade (n) : Graded (refineMesh n) := by
  induction n with
  | zero => exact fun _ _ k => congrArg List.length (atom k)
  | succ n ih => exact (fan_grade center).comp ih

theorem refine_map (n) : Commutes (refineMesh n) := by
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih => exact (fan_map center).comp ih

@[simp] theorem refine_nil (n) : refineMesh n (pt []) = pt [] := by
  induction n <;> simp_all [refineMesh,subdiv]

theorem refine_inside (n) (s : Straight S) (j : InSet w S) (h : refineMesh n (pt w) v ≠ 0) :
    InSet v S := by
  induction n generalizing v with
  | zero => rw [atom (show pt w v ≠ 0 from h)]; exact j
  | succ n ih =>
    obtain ⟨u,r,t⟩ := spread subdiv (c:=refineMesh n (pt w)) h
    exact subdiv_inside s (ih r) t

theorem refine_bound (n N : ℕ) (m : w.length ≤ N) (r₀ : 0 ≤ r) (a : MeshBound r w)
    (h : refineMesh n (pt w) v ≠ 0) : MeshBound (rate N ^ n * r) v := by
  induction n generalizing v with
  | zero => rw [atom (show pt w v ≠ 0 from h),pow_zero,one_mul]; exact a
  | succ n ih =>
    obtain ⟨u,l,k⟩ := spread subdiv (c:=refineMesh n (pt w)) h
    have p := mul_nonneg (pow_nonneg (rate_nonneg N) n) r₀
    have e := smaller p (ih l) k
    rw [pow_succ',mul_assoc]
    intro x i y j
    exact (e x i y j).trans (mul_le_mul_of_nonneg_right
      (rate_mono ((refine_grade n w u l).le.trans m)) p)

theorem fine (s : IsCompact S) (N : ℕ) (e : 0 < ε) :
    ∃ n, ∀ w : Word, InSet w S → w.length ≤ N →
      ∀ v, refineMesh n (pt w) v ≠ 0 → MeshBound ε v := by
  obtain ⟨r,b,m⟩ := (Metric.isBounded_iff_exists_ge (1:ℝ)).mp s.isBounded
  have j : 0 < r := lt_of_lt_of_le zero_lt_one b
  have k : rate N < 1 := sub_lt_self _ (pow_pos (by norm_num) _)
  obtain ⟨n,g⟩ := exists_pow_lt_of_lt_one (div_pos e j) k
  refine ⟨n,?_⟩
  intro w h l v d x i y a
  have u : MeshBound r w := fun _ i _ j => m (h _ i) (h _ j)
  exact (refine_bound n N l j.le u d x i y a).trans ((lt_div_iff₀ j).mp g).le


end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris
