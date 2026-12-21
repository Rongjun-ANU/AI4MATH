/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellDrawing

namespace JFlat.Disk.Unbounded.Shell
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {x y : Space}
open Exhaust Cells
variable {c : Paint} {k : ℕ} {z : Patch}
variable {a b c₀ d e f g h n : ℕ} {R : Sketch}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}
open Spherical.Fixed
variable {A : Tape} {j : ℕ}
variable {Z : Set Space}

open Roots
variable {B C V W M : Set Space} {r t : ℝ} {P G : Sketch} {J K : Ink}
variable {N : Tape} {l : List ℕ}
variable {D E F X Y H : Set Space}
variable {O : Set Space}
namespace Joint
open Filter
open PL.Cone (tangent conical scaling)
variable {r₀ r₁ α β : ℝ} {v₀ v₁ v₂ : Space}

def coneAt (S : Set Space) (x : Space) := {v | x + v ∈ tangent S x}

theorem test : v₀ ∈ coneAt S x ↔ ∃ ε : ℝ, 0 < ε ∧
    ∀ t ∈ Ioc (0:ℝ) ε, x + t • v₀ ∈ S := by
  have e (t : ℝ) : ray x (x+v₀) t = x + t • v₀ := by
    rw [ray,smul_add,← add_assoc,← add_smul,sub_add_cancel,one_smul]
  simp only [coneAt,mem_ofPred_eq,tangent,e]

theorem scale (a : 0 < α) : α • v₀ ∈ coneAt S x ↔ v₀ ∈ coneAt S x := by
  have e : ray x (x+v₀) α = x + α • v₀ := by
    rw [ray,smul_add,← add_assoc,← add_smul,sub_add_cancel,one_smul]
  rw [coneAt,mem_ofPred_eq,← e,scaling _ _ _ a]
  rfl

theorem short {p : ℝ → Prop} (q : ∀ᶠ t in 𝓝 (0:ℝ), p t) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioc (0:ℝ) ε, p t := by
  obtain ⟨l,u,⟨a,b⟩,d⟩ := mem_nhds_iff_exists_Ioo_subset.mp q
  obtain ⟨v,h,k⟩ := exists_between b
  exact ⟨v,h,fun _ j => d ⟨a.trans j.1,j.2.trans_lt k⟩⟩

theorem cone_union (p : PL.Polyhedral S) (q : PL.Polyhedral T) (x : Space) :
    coneAt (S ∪ T) x = coneAt S x ∪ coneAt T x := by
  ext v
  have m : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
    simpa using (show Continuous (fun t : ℝ => x + t • v) by fun_prop).tendsto 0
  obtain ⟨r,a,b⟩ := short (m.eventually ((conical (.join p q) x).and
    ((conical p x).and (conical q x))))
  have h := b r ⟨a,le_rfl⟩
  rw [mem_union,← scale a,← scale (S:=S) a,← scale (S:=T) a]
  exact h.1.symm.trans ((mem_union _ _ _).trans (or_congr h.2.1 h.2.2))

/-- Infinitesimal radial velocities allowed by a closed slab. -/
def Moves (r₀ r₁ r b : ℝ) :=
  (r = r₀ → 0 ≤ b) ∧ (r = r₁ → b ≤ 0)

theorem Moves.stays (k : r ∈ Icc r₀ r₁) (m : Moves r₀ r₁ r β) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioc (0:ℝ) ε, r+t*β ∈ Icc r₀ r₁ := by
  have c : Continuous (fun t : ℝ => r+t*β) := by fun_prop
  have l : ∀ᶠ t : ℝ in 𝓝 0, 0 < t → r₀ ≤ r+t*β := by
    rcases k.1.eq_or_lt with e|h
    · exact Eventually.of_forall fun t ht => e.le.trans (le_add_of_nonneg_right
        (mul_nonneg ht.le (m.1 e.symm)))
    · filter_upwards [(isOpen_lt continuous_const c).mem_nhds
        (show r₀ < r+0*β by simpa using h)] with t a _
      exact le_of_lt a
  have u : ∀ᶠ t : ℝ in 𝓝 0, 0 < t → r+t*β ≤ r₁ := by
    rcases k.2.eq_or_lt with e|h
    · exact Eventually.of_forall fun t ht => (add_le_of_nonpos_right
        (mul_nonpos_of_nonneg_of_nonpos ht.le (m.2 e))).trans e.le
    · filter_upwards [(isOpen_lt c continuous_const).mem_nhds
        (show r+0*β < r₁ by simpa using h)] with t a _
      exact le_of_lt a
  obtain ⟨ε,h,j⟩ := short (l.and u)
  exact ⟨ε,h,fun _ i => ⟨(j _ i).1 i.1,(j _ i).2 i.1⟩⟩

end Joint
end
end JFlat.Disk.Unbounded.Shell

namespace JFlat.Disk.Unbounded.Shell
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {x y : Space}
open Exhaust Cells
variable {c : Paint} {k : ℕ} {z : Patch}
variable {a b c₀ d e f g h n : ℕ} {R : Sketch}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}
open Spherical.Fixed
variable {A : Tape} {j : ℕ}
variable {Z : Set Space}

open Roots
variable {B C V W M : Set Space} {r t : ℝ} {P G : Sketch} {J K : Ink}
variable {N : Tape} {l : List ℕ}
variable {D E F X Y H : Set Space}
variable {O : Set Space}
namespace Joint
open Filter
open PL.Cone (tangent conical scaling)
variable {r₀ r₁ α β : ℝ} {v₀ v₁ v₂ : Space}

def radialLift (r₀ r₁ r : ℝ) (x : Space) (T : Set Space) :=
  {v | ∃ β : ℝ, Moves r₀ r₁ r β ∧ ∃ u ∈ T, v = β • x + u}

theorem project_line (r b t : ℝ) (x u : Space) (h : r + t*b ≠ 0) :
    (r+t*b) • (x + (t / (r+t*b)) • u) = r • x + t • (b • x + u) := by
  rw [smul_add,smul_smul,mul_div_cancel₀ _ h,add_smul,mul_smul,add_assoc,← smul_add]

theorem lift_in (a : 0 < r) (k : r ∈ Icc r₀ r₁) (x : Space) :
    radialLift r₀ r₁ r x (coneAt S x) ⊆ coneAt (sweep S r₀ r₁) (r • x) := by
  rintro _ ⟨β,m,u,y,rfl⟩
  obtain ⟨ε,he,hs⟩ := test.mp y
  obtain ⟨δ,hd,hj⟩ := m.stays k
  have c : ContinuousAt (fun t : ℝ => t / (r+t*β)) 0 :=
    continuousAt_id.div (g:=fun t => r+t*β) (by fun_prop) (by simpa using a.ne')
  have d : ∀ᶠ t : ℝ in 𝓝 0, 0 < r+t*β ∧ t/(r+t*β) < ε :=
    ((show Continuous (fun t : ℝ => r+t*β) by fun_prop).tendsto 0 |>.eventually
      (lt_mem_nhds (show 0 < r+(0:ℝ)*β by simpa using a))).and
      (c.eventually (gt_mem_nhds (show (0:ℝ)/(r+0*β) < ε by simpa using he)))
  obtain ⟨l,b,f⟩ := short d
  refine test.mpr ⟨min l δ,lt_min b hd,?_⟩
  rintro t ⟨p,q⟩
  have j := f t ⟨p,q.trans (min_le_left _ _)⟩
  exact ⟨_,hs _ ⟨div_pos p j.1,j.2.le⟩,_,hj t ⟨p,q.trans (min_le_right _ _)⟩,
    project_line r β t x u j.1.ne'⟩

theorem lift_out (p : PL.Polyhedral S) (g : OnSphere S) (h : 0 ≤ r₀)
    (a : 0 < r) (u : size x = 1) :
    coneAt (sweep S r₀ r₁) (r • x) ⊆ radialLift r₀ r₁ r x (coneAt S x) := by
  intro v m
  obtain ⟨ε,b,d⟩ := test.mp m
  let Y (t : ℝ) := r • x + t • v
  have f : Continuous Y := by unfold Y; fun_prop
  have c : Continuous (fun t => size (Y t)) := by unfold size; fun_prop
  have e : size (Y 0) = r := by simp [Y,radial u a.le]
  have l : Tendsto (fun t => (size (Y t))⁻¹ • Y t) (𝓝 0) (𝓝 x) := by
    have g := ((c.tendsto 0).inv₀ (show size (Y 0) ≠ 0 by rw [e]; exact a.ne')).smul
      (f.tendsto 0)
    rw [e,show Y 0 = r • x by simp [Y],inv_smul_smul₀ a.ne'] at g
    exact g
  obtain ⟨δ,o,z⟩ := short ((c.tendsto 0 |>.eventually
    (lt_mem_nhds (show 0 < size (Y 0) from e.symm ▸ a))).and (l.eventually (conical p x)))
  let t := min ε δ
  have w : 0 < t := lt_min b o
  obtain ⟨y,k,s,q,j⟩ := d t ⟨w,min_le_left _ _⟩
  have i : size (Y t) = s := by change size (r • x+t • v) = s; rw [← j,radial (g _ k) (h.trans q.1)]
  have m := z t ⟨w,min_le_right _ _⟩
  have hs : 0 < s := i ▸ m.1
  have v' : y ∈ tangent S x := by
    have r' : (size (Y t))⁻¹ • Y t = y := by rw [i,show Y t = s • y from j.symm,inv_smul_smul₀ hs.ne']
    simpa only [r'] using m.2.mp (r'.symm ▸ k)
  have vv : y-x ∈ coneAt S x := by
    change x+(y-x) ∈ tangent S x
    rwa [add_sub_cancel]
  refine ⟨(s-r)/t,⟨?_,?_⟩,(s/t) • (y-x),(scale (div_pos hs w)).mpr vv,?_⟩
  · intro eq; exact div_nonneg (sub_nonneg.mpr (eq.symm ▸ q.1)) w.le
  · intro eq; exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (eq.symm ▸ q.2)) w.le
  apply smul_right_injective Space w.ne'
  change t • v = t • (((s-r)/t) • x + (s/t) • (y-x))
  rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ w.ne',mul_div_cancel₀ _ w.ne',
    sub_smul,smul_sub,j]
  abel

theorem lift (p : PL.Polyhedral S) (g : OnSphere S) (h : 0 ≤ r₀)
    (a : 0 < r) (k : r ∈ Icc r₀ r₁) (u : size x = 1) :
    coneAt (sweep S r₀ r₁) (r • x) = radialLift r₀ r₁ r x (coneAt S x) :=
  Subset.antisymm (lift_out p g h a u) (lift_in a k x)

end Joint
end
end JFlat.Disk.Unbounded.Shell

namespace JFlat.Disk.Unbounded.Shell
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {x y : Space}
open Exhaust Cells
variable {c : Paint} {k : ℕ} {z : Patch}
variable {a b c₀ d e f g h n : ℕ} {R : Sketch}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}
open Spherical.Fixed
variable {A : Tape} {j : ℕ}
variable {Z : Set Space}

open Roots
variable {B C V W M : Set Space} {r t : ℝ} {P G : Sketch} {J K : Ink}
variable {N : Tape} {l : List ℕ}
variable {D E F X Y H : Set Space}
variable {O : Set Space}
namespace Joint
open Filter
open PL.Cone (tangent conical scaling)
variable {r₀ r₁ α β : ℝ} {v₀ v₁ v₂ : Space}

/-- One-sided directional derivative of the octahedral norm. -/
def rate (s t : ℝ) := if 0 < s then t else if s < 0 then -t else |t|

def speed (x v : Space) :=
  rate x.1 v.1 + rate x.2.1 v.2.1 + rate x.2.2 v.2.2

theorem rate_cont (s : ℝ) : Continuous (rate s) := by
  unfold rate; split_ifs <;> fun_prop

theorem speed_cont (x : Space) : Continuous (speed x) :=
  (((rate_cont _).comp continuous_fst).add
    ((rate_cont _).comp (continuous_fst.comp continuous_snd))).add
    ((rate_cont _).comp (continuous_snd.comp continuous_snd))

theorem rate_shift (s t b : ℝ) : rate s (b*s + t) = b*|s| + rate s t := by
  rcases lt_trichotomy 0 s with h|h|h
  · simp [rate,h,abs_of_pos h]
  · simp [← h,rate]
  · simp [rate,h,h.not_gt,abs_of_neg h]; ring

theorem rate_scale (s t : ℝ) (k : 0 ≤ α) : rate s (α*t) = α*rate s t := by
  unfold rate; split_ifs <;> simp [abs_mul,abs_of_nonneg k]

theorem speed_scale (x v : Space) (k : 0 ≤ α) : speed x (α • v) = α*speed x v := by
  simp only [speed,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,rate_scale _ _ k,mul_add]

theorem speed_shift (m : size x = 1) (b : ℝ) (v : Space) :
    speed x (b • x + v) = b + speed x v := by
  simp only [speed,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,rate_shift]
  unfold size at m
  linarith [congrArg (b * ·) m]

theorem short_abs (s t : ℝ) :
    ∀ᶠ u in 𝓝 (0:ℝ), 0 < u → |s+u*t| = |s| + u*rate s t := by
  have q : Continuous (fun u => s+u*t) := by fun_prop
  rcases lt_trichotomy 0 s with h|h|h
  · filter_upwards [(q.tendsto 0).eventually
      (lt_mem_nhds (show 0 < s+0*t by simpa using h))] with u a _
    simp only [abs_of_pos a,abs_of_pos h,rate,h,↓reduceIte]
  · exact Eventually.of_forall fun u a => by simp [← h,abs_mul,abs_of_pos a,rate]
  · filter_upwards [(q.tendsto 0).eventually
      (gt_mem_nhds (show s+0*t < 0 by simpa using h))] with u a _
    simp only [abs_of_neg a,abs_of_neg h,rate,h.not_gt,h,↓reduceIte]
    ring

theorem velocity (x v : Space) : ∀ᶠ u in 𝓝 (0:ℝ), 0 < u →
    size (x+u • v) = size x + u*speed x v := by
  filter_upwards [short_abs x.1 v.1,short_abs x.2.1 v.2.1,short_abs x.2.2 v.2.2] with t a b c l
  simp only [size,speed,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    a l,b l,c l]
  ring

theorem stopped (g : OnSphere S) (a : size x = 1) (m : v₀ ∈ coneAt S x) :
    speed x v₀ = 0 := by
  obtain ⟨r,b,h⟩ := short (velocity x v₀)
  obtain ⟨s,d,k⟩ := test.mp m
  have l := lt_min b d
  have t := h _ ⟨l,min_le_left _ _⟩ l
  rw [a,g _ (k _ ⟨l,min_le_right _ _⟩)] at t
  exact (mul_eq_zero.mp (by linarith : min r s * speed x v₀ = 0)).resolve_left l.ne'

abbrev Axis := ℝ × Space

def encode (x : Space) (p : Axis) := p.1 • x + p.2
def decode (x v : Space) : Axis := (speed x v,v - speed x v • x)

theorem encode_cont (x : Space) : Continuous (encode x) := by unfold encode; fun_prop
theorem decode_cont (x : Space) : Continuous (decode x) :=
  (speed_cont x).prodMk (continuous_id.sub ((speed_cont x).smul continuous_const))

theorem encode_decode (x v : Space) : encode x (decode x v) = v := by
  simp [encode,decode]

theorem decode_encode (a : size x = 1) {p : Axis} (v : speed x p.2 = 0) :
    decode x (encode x p) = p := by
  simp [encode,decode,speed_shift a,v]

theorem decode_scale (x v : Space) (h : 0 ≤ α) :
    decode x (α • v) = α • decode x v := by
  simp [decode,speed_scale x v h,smul_sub,smul_smul]

end Joint
end
end JFlat.Disk.Unbounded.Shell
