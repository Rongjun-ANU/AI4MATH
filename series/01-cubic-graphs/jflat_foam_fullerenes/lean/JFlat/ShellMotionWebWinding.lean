/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellFoam

/-! An elementary winding obstruction for planar embeddings. Integer
crossing counts on a sufficiently fine square mesh are constant under
a homotopy of closed curves avoiding the origin. An odd loop has odd
crossing count. -/

namespace JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene
noncomputable section
open Set Topology Filter
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space Plane xy atLevel)
open scoped Classical

namespace Winding
variable {x y p q r s : Plane}

def sign (u v : ℝ) : ℤ := if 0 < u ∨ (u = 0 ∧ 0 < v) then 1 else 0

def side (x : Plane) := sign x.1 x.2

def high (x : Plane) := sign x.2 x.1

def cross (x y : Plane) := side x * (high y - high x)

theorem sign_neg {u v : ℝ} (n : u = 0 → v ≠ 0) : sign (-u) (-v) = 1 - sign u v := by
  unfold sign
  split_ifs <;> grind

theorem side_neg (h : x ≠ 0) : side (-x) = 1 - side x :=
  sign_neg (fun u v => h (Prod.ext u v))

theorem high_neg (h : x ≠ 0) : high (-x) = 1 - high x :=
  sign_neg (fun u v => h (Prod.ext v u))

theorem cross_neg (m : x ≠ 0) (n : y ≠ 0) :
    cross (-x) (-y) = cross x y - (high y - high x) := by
  rw [cross,cross,side_neg m,high_neg n,high_neg m]
  ring

theorem near_sign {u v : ℝ} (a b : ℝ) (k : |u-v| < |u|) : sign u a = sign v b := by
  unfold sign
  have j := abs_lt.mp k
  rcases le_total 0 u with h|h
  · rw [abs_of_nonneg h] at j
    have g : 0 < v := by linarith [j.1,j.2]
    have p : 0 < u := by linarith [j.1,j.2]
    simp [p,g]
  rw [abs_of_nonpos h] at j
  have g : v < 0 := by linarith [j.1,j.2]
  have p : u < 0 := by linarith [j.1,j.2]
  simp [not_lt.mpr p.le,not_lt.mpr g.le,p.ne,g.ne]

theorem cell (i : dist p q < ‖p‖) (j : dist p r < ‖p‖) (k : dist p s < ‖p‖) :
    cross p q - cross r s = cross p r - cross q s := by
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs] at i j k
  rcases le_total |p.2| |p.1| with h|h
  · rw [max_eq_left h] at i j k
    have g (x : Plane) (t : dist p x < |p.1|) : side p = side x := by
      rw [Prod.dist_eq,Real.dist_eq] at t
      exact near_sign _ _ (lt_of_le_of_lt (le_max_left _ _) t)
    unfold cross
    rw [← g _ i,← g _ j]
    ring
  rw [max_eq_right h] at i j k
  have g (x : Plane) (t : dist p x < |p.2|) : high p = high x := by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq] at t
    exact near_sign _ _ (lt_of_le_of_lt (le_max_right _ _) t)
  unfold cross
  rw [← g _ i,← g _ j,← g _ k]
  ring

def square : Set Plane := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1

theorem compact : IsCompact square := isCompact_Icc.prod isCompact_Icc

structure Clear (F : Plane → Plane) : Prop where
  cont : ContinuousOn F square
  nz : ∀ x ∈ square, F x ≠ 0

theorem control {F : Plane → Plane} (h : Clear F) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ square, ∀ y ∈ square, dist x y < δ → dist (F x) (F y) < ‖F x‖ := by
  obtain ⟨p,m,n⟩ := compact.exists_isMinOn (show square.Nonempty from
    ⟨(0,0),⟨le_rfl,zero_le_one⟩,⟨le_rfl,zero_le_one⟩⟩) h.cont.norm
  obtain ⟨δ,k,g⟩ := Metric.uniformContinuousOn_iff.mp
    (compact.uniformContinuousOn_of_continuous h.cont) ‖F p‖ (norm_pos_iff.mpr (h.nz p m))
  exact ⟨δ,k,fun x u y v t => (g _ u _ v t).trans_le (n u)⟩

def part (n i : ℕ) : ℝ := (i:ℝ)/n

theorem first (n : ℕ) : part n 0 = 0 := by simp [part]

theorem last {n : ℕ} (h : 0 < n) : part n n = 1 := by
  unfold part
  exact div_self (by positivity)

variable {n i j : ℕ}

theorem part_mem (k : i ≤ n) : part n i ∈ Icc (0:ℝ) 1 :=
  ⟨by unfold part; positivity,div_le_one_of_le₀ (by exact_mod_cast k) (by positivity)⟩

theorem step (n i : ℕ) : dist (part n i) (part n (i+1)) = 1/(n:ℝ) := by
  rw [Real.dist_eq,part,part,Nat.cast_add,Nat.cast_one,← sub_div,
    show (i:ℝ) - (i+1) = -1 by ring,neg_div,abs_neg,abs_of_nonneg (by positivity)]

def row (F : Plane → Plane) (n j : ℕ) :=
  ∑ i ∈ Finset.range n, cross (F (part n i,part n j)) (F (part n (i+1),part n j))

def edge (F : Plane → Plane) (n i j : ℕ) :=
  cross (F (part n i,part n j)) (F (part n i,part n (j+1)))

def Small (F : Plane → Plane) (n : ℕ) := ∀ x ∈ square, ∀ y ∈ square,
  dist x y ≤ 1/(n:ℝ) → dist (F x) (F y) < ‖F x‖

theorem common {F G : Plane → Plane} (m : Clear F) (k : Clear G) :
    ∃ n : ℕ, 0 < n ∧ Small F n ∧ Small G n := by
  obtain ⟨a,p,h⟩ := control m
  obtain ⟨b,q,g⟩ := control k
  obtain ⟨n,t⟩ := exists_nat_one_div_lt (lt_min p q)
  rw [← Nat.cast_succ] at t
  exact ⟨n+1,Nat.succ_pos _,fun _ i _ j l => h _ i _ j (l.trans_lt (lt_min_iff.mp t).1),
    fun _ i _ j l => g _ i _ j (l.trans_lt (lt_min_iff.mp t).2)⟩

theorem balance {F : Plane → Plane} (m : Small F n) (k : j < n) :
    row F n j - row F n (j+1) = edge F n 0 j - edge F n n j := by
  rw [row,row,← Finset.sum_sub_distrib,← Finset.sum_range_sub' (fun i => edge F n i j) n]
  refine Finset.sum_congr rfl ?_
  intro i l
  have p := Finset.mem_range.mp l
  have q := m (part n i,part n j) ⟨part_mem p.le,part_mem k.le⟩
  apply cell
  · apply q _ ⟨part_mem p,part_mem k.le⟩
    simp [Prod.dist_eq,step]
  · apply q _ ⟨part_mem p.le,part_mem k⟩
    simp [Prod.dist_eq,step]
  apply q _ ⟨part_mem p,part_mem k⟩
  simp [Prod.dist_eq,step]

theorem invariant {F G : Plane → Plane} (a : Small F n) (b : Small G n) (k : 0 < n)
    (l : ∀ t ∈ Icc (0:ℝ) 1, F (0,t) = G (1,t))
    (r : ∀ t ∈ Icc (0:ℝ) 1, F (1,t) = G (0,t)) :
    row F n 0 + row G n 0 = row F n n + row G n n := by
  suffices ∀ i ≤ n, row F n 0 + row G n 0 = row F n i + row G n i from this n le_rfl
  intro i h
  induction i with
  | zero => rfl
  | succ i ih =>
    have s := balance a h
    have t := balance b h
    unfold edge at s t
    rw [first,last k,l _ (part_mem (Nat.le_of_succ_le h)),l _ (part_mem h),
      r _ (part_mem (Nat.le_of_succ_le h)),r _ (part_mem h)] at s
    rw [first,last k] at t
    linarith [ih (Nat.le_of_succ_le h)]

theorem final_row {F : Plane → Plane} {z : Plane} (k : 0 < n)
    (u : ∀ t ∈ Icc (0:ℝ) 1, F (t,1) = z) : row F n n = 0 := by
  apply Finset.sum_eq_zero
  intro i h
  have p := Finset.mem_range.mp h
  rw [last k,u _ (part_mem p.le),u _ (part_mem p)]
  simp [cross]

theorem first_row {F G : Plane → Plane} (a : Clear F) (k : 0 < n)
    (w : ∀ t ∈ Icc (0:ℝ) 1, G (t,0) = -F (t,0)) :
    row G n 0 = row F n 0 - (high (F (1,0)) - high (F (0,0))) := by
  let f := fun i => high (F (part n i,0))
  have s := Finset.sum_range_sub f n
  change _ = high (F (part n n,0)) - high (F (part n 0,0)) at s
  rw [last k,first] at s
  rw [row,row,← s,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i h
  have p := Finset.mem_range.mp h
  rw [first,w _ (part_mem p.le),w _ (part_mem p)]
  exact cross_neg (a.nz _ ⟨part_mem p.le,le_rfl,zero_le_one⟩) (a.nz _ ⟨part_mem p,le_rfl,zero_le_one⟩)

/-- A homotopy cannot contract a loop whose second half is the
negative of the first, while avoiding the origin throughout. -/
theorem obstruction {F G : Plane → Plane} {z : Plane} (a : Clear F) (b : Clear G)
    (l : ∀ t ∈ Icc (0:ℝ) 1, F (0,t) = G (1,t))
    (r : ∀ t ∈ Icc (0:ℝ) 1, F (1,t) = G (0,t))
    (w : ∀ t ∈ Icc (0:ℝ) 1, G (t,0) = -F (t,0))
    (u : ∀ t ∈ Icc (0:ℝ) 1, F (t,1) = z)
    (v : ∀ t ∈ Icc (0:ℝ) 1, G (t,1) = z) : False := by
  obtain ⟨n,k,i,j⟩ := common a b
  have t := invariant i j k l r
  have o : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  rw [final_row k u,final_row k v, first_row a k w, r _ o,w _ o,high_neg (a.nz _ ⟨o,o⟩)] at t
  omega

def pin : Set Space := {x | PL.up x = 0 ∨ xy x = 0 ∧ 0 ≤ PL.up x}

/-- A local map uses only points of the domain in a neighborhood
of the distinguished point. Its values elsewhere are arbitrary. -/
def Planar {X : Type} [TopologicalSpace X] (A : Set X) (x : X) :=
  ∃ (f : X → Plane) (U : Set X), U ∈ 𝓝 x ∧ ContinuousOn f (U ∩ A) ∧ InjOn f (U ∩ A)

def loop (t : ℝ) : Plane := (2*t-1,t*(1-t))

theorem loop_ne (t : ℝ) : loop t ≠ 0 := by
  intro h
  have i := congrArg Prod.fst h
  have j := congrArg Prod.snd h
  simp [loop] at i j
  rcases j with l|l <;> linarith

def outer (r : ℝ) (v : Plane) (t : ℝ) := atLevel ((r*(1-t)) • v) 0
def inner (r : ℝ) (v : Plane) (t : ℝ) :=
  atLevel ((r*min (2*t-1) 0) • v) (r*max (2*t-1) 0)

theorem outer_mem (r : ℝ) (v : Plane) (t : ℝ) : outer r v t ∈ pin := .inl rfl

theorem inner_mem {r : ℝ} (h : 0 < r) (v : Plane) (t : ℝ) : inner r v t ∈ pin := by
  rcases le_total (2*t-1) 0 with e|e
  · exact .inl (by simp [inner,PL.up,atLevel,max_eq_right e])
  exact .inr ⟨by simp [inner,xy,atLevel,min_eq_right e],
    mul_nonneg h.le (le_max_right _ _)⟩

theorem apart {r : ℝ} (h : 0 < r) {v : Plane} (m : v ≠ 0) (t : ℝ) :
    outer r v t ≠ inner r v t := by
  intro k
  have a := congrArg PL.up k
  change (0:ℝ) = r * max (2*t-1) 0 at a
  have l : 2*t-1 ≤ 0 := by
    by_contra! e
    exact (mul_pos h (lt_max_of_lt_left e)).ne a
  have i := congrArg xy k
  change (r*(1-t)) • v = (r*min (2*t-1) 0) • v at i
  have j := mul_left_cancel₀ h.ne' (smul_left_injective ℝ m i)
  linarith [min_le_right (2*t-1) 0]

def pattern (f : Space → Plane) (r : ℝ) (v : ℝ → Plane) (p : Plane) :=
  f (outer r (v p.1) p.2) - f (inner r (v p.1) p.2)

theorem clear_small {U : Set Space} {f : Space → Plane} (m : U ∈ 𝓝 (0:Space))
    (p : ContinuousOn f (U ∩ pin)) (n : InjOn f (U ∩ pin)) {v : ℝ → Plane}
    (c : Continuous v) (a : ∀ t, v t ≠ 0) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, Clear (pattern f r v) := by
  let l := fun z : ℝ × Plane => outer z.1 (v z.2.1) z.2.2
  let k := fun z : ℝ × Plane => inner z.1 (v z.2.1) z.2.2
  have i : Continuous l := by unfold l outer atLevel; fun_prop
  have j : Continuous k := by unfold k inner atLevel; fun_prop
  have t : ∀ᶠ r : ℝ in 𝓝 0, ∀ x ∈ square, l (r,x) ∈ U ∧ k (r,x) ∈ U := by
    apply compact.eventually_forall_of_forall_eventually
    intro x _
    have d : l (0,x) = 0 := by simp [l,outer,atLevel]
    have g : k (0,x) = 0 := by simp [k,inner,atLevel]
    have a₁ : ∀ᶠ z in 𝓝 ((0:ℝ),x), l z ∈ U := i.continuousAt (d.symm ▸ m)
    have a₂ : ∀ᶠ z in 𝓝 ((0:ℝ),x), k z ∈ U := j.continuousAt (g.symm ▸ m)
    exact a₁.and a₂
  filter_upwards [t.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with r e h
  have a₁ : MapsTo (fun x => l (r,x)) square (U ∩ pin) :=
    fun x u => ⟨(e x u).1,outer_mem ..⟩
  have a₂ : MapsTo (fun x => k (r,x)) square (U ∩ pin) :=
    fun x u => ⟨(e x u).2,inner_mem h _ _⟩
  have o : Continuous (fun x : Plane => (r,x)) := continuous_const.prodMk continuous_id
  refine ⟨(p.comp (i.comp o).continuousOn a₁).sub (p.comp (j.comp o).continuousOn a₂),?_⟩
  exact fun x u => sub_ne_zero.mpr fun b => apart h (a _) _ (n (a₁ u) (a₂ u) b)

/-- A plane with even one extra interval leaving the origin has no
continuous local injection into the plane. -/
theorem nonplanar : ¬Planar pin 0 := by
  rintro ⟨f,U,m,p,n⟩
  have c : Continuous loop := by unfold loop; fun_prop
  obtain ⟨r,i,j⟩ := ((clear_small m p n c loop_ne).and (clear_small m p n c.neg
    (fun t => neg_ne_zero.mpr (loop_ne t)))).exists
  have e : loop 0 = -loop 1 := by ext <;> norm_num [loop]
  have l : loop 1 = -loop 0 := by rw [e,neg_neg]
  apply obstruction (z:=f 0 - f (atLevel 0 r)) i j
  · intro t _
    simp [pattern,e]
  · intro t _
    simp [pattern,l]
  · intro t _
    have d (v : Plane) : inner r v 0 = outer r (-v) 0 := by
      ext <;> norm_num [inner,outer,atLevel]
    simp [pattern,d]
  · intro t _
    norm_num [pattern,outer,inner,atLevel]
    rfl
  intro t _
  norm_num [pattern,outer,inner,atLevel]
  rfl

end Winding
end
end JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene
