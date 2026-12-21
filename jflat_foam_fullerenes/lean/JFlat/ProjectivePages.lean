/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.Subdivide
import Mathlib.Tactic.FieldSimp

/-! Perspective maps take each triangular page onto a triangle.
The proof in both directions rescales barycentric coordinates.
It does not require nondegeneracy of the image triangle. -/
namespace JFlat.Disk.Spherical.Fixed.Tri
noncomputable section
open Set Rays

def frac (f g h d : XYZ → ℝ) (x : XYZ) : XYZ := (f x / d x,g x / d x,h x / d x)
variable {a b c : XYZ} {f g h d : XYZ → ℝ}

theorem ratio {x y z : ℝ} (u : x ≠ 0) (v : z ≠ 0) (r : ℝ) :
    r * x / z * (y / x) = r * y / z := by field_simp

theorem line_frac (hf : Linear f) (a b c : XYZ)
    {r s t : ℝ} (e : r+s+t = 1)
    (ha : d a ≠ 0) (hb : d b ≠ 0) (hc : d c ≠ 0)
    (hp : d (bary a b c r s t) ≠ 0) :
    let z := d (bary a b c r s t)
    f (bary a b c r s t) / z =
      r * d a / z * (f a / d a) + s * d b / z * (f b / d b) + t * d c / z * (f c / d c) := by
  dsimp only
  rw [hf _ _ _ _ _ _ e,ratio ha hp,ratio hb hp,ratio hc hp,add_div,add_div]

theorem fractions (hf : Linear f) (hg : Linear g) (hh : Linear h)
    {r s t : ℝ} (e : r+s+t = 1)
    (ha : d a ≠ 0) (hb : d b ≠ 0) (hc : d c ≠ 0)
    (hp : d (bary a b c r s t) ≠ 0) :
    let z := d (bary a b c r s t)
    let F := frac f g h d
    F (bary a b c r s t) = bary (F a) (F b) (F c) (r*d a/z) (s*d b/z) (t*d c/z) := by
  exact Prod.ext (line_frac hf a b c e ha hb hc hp)
    (Prod.ext (line_frac hg a b c e ha hb hc hp) (line_frac hh a b c e ha hb hc hp))

theorem scaled {x y z : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    z / x / y * x = z / y ∧ z / x / y * x / (1/y) = z := by
  constructor <;> field_simp

theorem triangle (hf : Linear f) (hg : Linear g) (hh : Linear h) (hd : Linear d)
    (pos : ∀ x ∈ page a b c, 0 < d x) :
    let F := frac f g h d
    F '' page a b c = page (F a) (F b) (F c) := by
  have x := pos a left
  have y := pos b mid
  have z := pos c right
  apply Set.ext
  intro q
  constructor
  · rintro ⟨_,⟨r,s,t,u,v,w,e,rfl⟩,rfl⟩
    have p := pos _ ⟨r,s,t,u,v,w,e,rfl⟩
    refine ⟨_,_,_,div_nonneg (mul_nonneg u x.le) p.le,div_nonneg (mul_nonneg v y.le) p.le,
      div_nonneg (mul_nonneg w z.le) p.le,?_,fractions hf hg hh e x.ne' y.ne' z.ne' p.ne'⟩
    rw [← add_div,← add_div,← hd _ _ _ _ _ _ e,div_self p.ne']
  · rintro ⟨r,s,t,u,v,w,e,rfl⟩
    let k := r/d a + s/d b + t/d c
    have i := div_nonneg u x.le
    have j := div_nonneg v y.le
    have l := div_nonneg w z.le
    have m : 0 < k := by
      unfold k
      rcases (show 0 < r ∨ 0 < s ∨ 0 < t by by_contra! bad; linarith) with p|p|p
      · linarith [div_pos p x]
      · linarith [div_pos p y]
      · linarith [div_pos p z]
    have E : r/d a/k + s/d b/k + t/d c/k = 1 := by
      rw [← add_div,← add_div]; exact div_self m.ne'
    have A := scaled (z:=r) x.ne' m.ne'
    have B := scaled (z:=s) y.ne' m.ne'
    have C := scaled (z:=t) z.ne' m.ne'
    have T : d (bary a b c (r/d a/k) (s/d b/k) (t/d c/k)) = 1/k := by
      rw [hd _ _ _ _ _ _ E,A.1,B.1,C.1,← add_div,← add_div,e]
    refine ⟨_,⟨_,_,_,div_nonneg i m.le,div_nonneg j m.le,div_nonneg l m.le,E,rfl⟩,?_⟩
    have eq := fractions hf hg hh E x.ne' y.ne' z.ne' (T.symm ▸ (one_div_pos.mpr m).ne')
    dsimp only at eq
    rw [T,A.2,B.2,C.2] at eq
    exact eq

theorem linear_sub (u : Linear f) (v : Linear g) : Linear (fun x => f x - g x) := by
  intro a b c r s t e
  dsimp only
  rw [u _ _ _ _ _ _ e,v _ _ _ _ _ _ e]
  ring

def maximum (base : XYZ → ℝ) : List (XYZ → ℝ) → XYZ → ℝ
  | [], x => base x
  | p::ps, x => maximum (fun y => max (base y) (p y)) ps x

theorem max_agrees {x : XYZ} (eq : f x = g x) (l : List (XYZ → ℝ)) :
    maximum f l x = maximum g l x := by
  induction l generalizing f g with
  | nil => exact eq
  | cons p ps ih =>
    rw [maximum,maximum]
    exact ih (by rw [eq])

theorem max_triangle (hf : Linear f) (hg : Linear g) (hd : Linear d)
    {l : List (XYZ → ℝ)} (hl : ∀ p ∈ l, Linear p)
    (hh : Linear h) (pos : ∀ x ∈ page a b c, 0 < d x) :
    PL.Polyhedral (frac f g (maximum h l) d '' page a b c) := by
  induction l generalizing a b c h with
  | nil =>
    change PL.Polyhedral (frac f g h d '' page a b c)
    rw [triangle hf hg hh hd pos]
    exact flat _ _ _
  | cons p l ih =>
    have hp := hl p List.mem_cons_self
    have ht := fun q hq => hl q (List.mem_cons_of_mem p hq)
    apply subdivision (linear_sub hh hp)
    intro x y z sub side
    have aux (k : XYZ → ℝ) (hk : Linear k)
        (eq : ∀ u ∈ page x y z, max (h u) (p u) = k u) :
        PL.Polyhedral (frac f g (maximum h (p::l)) d '' page x y z) := by
      have w : EqOn (frac f g (maximum h (p::l)) d) (frac f g (maximum k l) d)
          (page x y z) := by
        intro u hu
        have a := max_agrees (f:=fun v => max (h v) (p v)) (eq u hu) l
        rw [frac,frac,maximum,a]
      rw [w.image_eq]
      exact ih ht hk (fun u hu => pos u (sub hu))
    rcases side with s|s
    · exact aux h hh fun u hu => max_eq_left (sub_nonneg.mp (s u hu))
    · exact aux p hp fun u hu => max_eq_right (sub_nonpos.mp (s u hu))

end
end JFlat.Disk.Spherical.Fixed.Tri
