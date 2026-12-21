/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.Gauge
import JFlat.FlatCells

/-! Inner and outer halves have a common top level 64. Reversing
the order of levels preserves every radial wall and horizontal panel
as a polyhedral set, even though the reparametrization is nonlinear. -/
namespace JFlat.Disk.Spherical.Fixed
noncomputable section
open Set Rays Radial

def height (o : Bool) (n : ℕ) (r : ℝ) :=
  if o then 64+n-r else 64-n+r

def back (o : Bool) (n : ℕ) (r : ℝ) :=
  if o then 64+n-r else r-(64-n)

def shift (o : Bool) (n : ℕ) (b : Block) : Block :=
  if o then ⟨b.keys,64+n-b.hi,64+n-b.lo⟩
  else ⟨b.keys,64-n+b.lo,64-n+b.hi⟩

def move (o : Bool) (n : ℕ) (a : Table) (x : Coeff) : Coeff :=
  (height o n (radius a x) / radius a x) • x

variable {a : Table} {b c : Block} {ts : Web} {x : Coeff} {n : ℕ} {r : ℝ}

theorem back_height (o : Bool) (n : ℕ) (r : ℝ) : back o n (height o n r) = r := by
  cases o <;> simp [height,back]

theorem height_back (o : Bool) (n : ℕ) (r : ℝ) : height o n (back o n r) = r := by
  cases o <;> simp [height,back]

theorem height_pos (o : Bool) (k : n ≤ 64) (p : 0 < r) (u : r ≤ n) :
    0 < height o n r := by
  have : (n:ℝ) ≤ 64 := by exact_mod_cast k
  cases o <;> simp only [height,Bool.false_eq_true,ite_false,ite_true] <;> linarith

theorem shift_shape (o : Bool) (k : n ≤ 64) (u : b.hi ≤ n) (h : b.sane ts = true) :
    (shift o n b).sane ts = true := by
  simp only [Block.sane,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at h ⊢
  obtain ⟨⟨⟨ord,l⟩,sz⟩,m⟩ := h
  cases o <;> simp only [shift,Bool.false_eq_true,ite_false,ite_true] <;>
    exact ⟨⟨⟨ord,by omega⟩,by omega⟩,m⟩

def within (b : Block) (r : ℝ) := (b.lo:ℝ) ≤ r ∧ r ≤ b.hi

theorem within_shift (o : Bool) (k : n ≤ 64) (u : b.hi ≤ n) (v : b.lo ≤ b.hi) :
    within (shift o n b) (height o n r) ↔ within b r := by
  have h₁ : b.hi ≤ 64+n := by omega
  have h₂ : b.lo ≤ 64+n := by omega
  cases o <;> simp [within,shift,height,Nat.cast_sub k,Nat.cast_sub h₁,Nat.cast_sub h₂]
  constructor <;> rintro ⟨l,t⟩ <;> constructor <;> linarith

theorem rescaled (h : Ready a b) (hx : x ∈ Closed a b) (v : c.keys = b.keys)
    (p : 0 < r) (m : within c r) : (r / radius a x) • x ∈ Closed a c := by
  obtain ⟨pos,_,l,_,supp⟩ := closed_iff.mp hx
  have q : 0 < radius a x := lt_of_lt_of_le (by exact_mod_cast h.1) l
  have s := div_pos p q
  rw [closed_iff,radius_scale,div_mul_cancel₀ _ q.ne']
  refine ⟨fun i => mul_nonneg s.le (pos i),?_,m.1,m.2,?_⟩
  · intro i
    have bnd : x i ≤ radius a x := by
      by_cases e : i ∈ b.keys
      · exact Finset.single_le_sum (f:=x) (fun j _ => pos j)
          (Finset.mem_range.mpr (h.2.2.2.2 i e))
      · exact (supp i e).trans_le q.le
    exact (mul_le_mul_of_nonneg_left bnd s.le).trans (by rw [div_mul_cancel₀ _ q.ne']; exact m.2)
  · intro i hi
    simp [supp i (by rwa [← v])]

theorem move_image (o : Bool) (k : n ≤ 64) (u : b.hi ≤ n) (ok : valid a ts = true)
    (h : b.sane ts = true) : move o n a '' Closed a b = Closed a (shift o n b) := by
  have r := ready ok h
  have r' := ready ok (shift_shape o k u h)
  have eq : (shift o n b).keys = b.keys := by cases o <;> rfl
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨_,_,l,t,_⟩ := closed_iff.mp hx
    have p : 0 < radius a x := lt_of_lt_of_le (by exact_mod_cast r.1) l
    exact rescaled r hx eq (height_pos o k p (t.trans (by exact_mod_cast u)))
      ((within_shift o k u r.2.1).mpr ⟨l,t⟩)
  · intro hy
    obtain ⟨_,_,l,t,_⟩ := closed_iff.mp hy
    have p : 0 < radius a y := lt_of_lt_of_le (by exact_mod_cast r'.1) l
    let z := back o n (radius a y)
    have hz : height o n z = radius a y := height_back o n _
    have f : within b z :=
      (within_shift o k u r.2.1).mp (by rw [hz]; exact ⟨l,t⟩)
    have q : 0 < z := lt_of_lt_of_le (by exact_mod_cast r.1) f.1
    refine ⟨_,rescaled r' hy eq.symm q f,?_⟩
    rw [move,radius_scale,div_mul_cancel₀ _ p.ne',hz,smul_smul,
      div_mul_div_cancel₀ q.ne',div_self p.ne',one_smul]

end
end JFlat.Disk.Spherical.Fixed
