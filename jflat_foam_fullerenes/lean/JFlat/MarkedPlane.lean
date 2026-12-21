/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.MarkedTurns

/-! A labelled drawing on the actual boundary plane. The determinant
test uses the whole straight edge, with the sign of the projection
fixed once for the square. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary
noncomputable section
open Rays Set
variable {w : Web} {s : ℤ} {r : Ring} {i j k e : ℕ}

def site (V : View w) (i : ℕ) := draw V (point (ray (vertices w) i))

def area (s : ℤ) (x y z : PL.Plane) : ℝ :=
  s * ((y.1-x.1)*(z.2-x.2)-(y.2-x.2)*(z.1-x.1))

def positive (x y z : ℝ) :=
  x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ ((0 < x ∧ 0 < y) ∨ (0 < y ∧ 0 < z) ∨ (0 < z ∧ 0 < x))

def Turn (V : View w) (s : ℤ) (i : ℕ) :=
  let v := w[i]!
  let a := site V (far w i v.1)
  let b := site V (far w i v.2.1)
  let c := site V (far w i v.2.2)
  let x := site V i
  positive (area s x a b) (area s x b c) (area s x c a)

def Incident (w : Web) (e i j : ℕ) :=
  let p := ends ((mesh w).getD default) e
  (p = (i,j) ∨ p = (j,i)) ∧ i ≠ j ∧ i < w.length ∧ j < w.length ∧
    e ∈ labels w[i]! ∧ e ∈ labels w[j]!

theorem incident (h : link w e i j = true) : Incident w e i j := by
  simpa only [link,Incident,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne,
    decide_eq_true_eq,List.contains_iff_mem,and_assoc] using h

theorem real_sign (x y z : Node) (hx : 0 < x.d) (hy : 0 < y.d) (hz : 0 < z.d) (s : ℤ) :
    ∃ d : ℝ, 0 < d ∧ area s (PL.xy x.point) (PL.xy y.point) (PL.xy z.point) =
      ((s * side (direction y x) (direction z x) : ℤ) : ℝ) / d := by
  have a := Int.cast_pos (R:=ℝ) |>.mpr hx
  have b := Int.cast_pos (R:=ℝ) |>.mpr hy
  have c := Int.cast_pos (R:=ℝ) |>.mpr hz
  refine ⟨_,mul_pos (mul_pos b a) (mul_pos c a),?_⟩
  simp only [area,PL.xy,Node.point,div_sub_div _ _ b.ne' a.ne',div_sub_div _ _ c.ne' a.ne',
    div_mul_div_comm,div_sub_div_same,side,direction,Int.cast_mul,Int.cast_sub]
  rw [← mul_div_assoc]
  congr 1
  ring

theorem checkVertex (h : test w s r = true) (hi : i < w.length) : checkAt w s i = true :=
  List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1).1).1 i (List.mem_range.mpr hi)

theorem depth (h : test w s r = true) (hi : i < w.length) : 0 < (pt w i).d :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (checkVertex h hi)).1).1

theorem listed (h : test w s r = true) (hi : i < w.length) (he : e ∈ labels w[i]!) :
    e ∈ edges w ∧ Incident w e i (far w i e) := by
  have q := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (checkVertex h hi)).1).2
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp q e he)
  exact ⟨List.contains_iff_mem.mp a,incident b⟩

theorem listedEdge (h : test w s r = true) (he : e ∈ edges w) :
    let t := ends ((mesh w).getD default) e
    Incident w e t.1 t.2 :=
  incident (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1).1).2 e he)

theorem read (h : test w s r = true) (v : sighted w = true) (hi : i < w.length)
    (hj : j < w.length) (hk : k < w.length) :
    let A := area s (site (chart w v) i) (site (chart w v) j) (site (chart w v) k)
    let b := s * turnAt w i j k
    (A ≠ 0 ↔ b ≠ 0) ∧ (0 < A ↔ 0 < b) ∧ (A < 0 ↔ b < 0) := by
  obtain ⟨d,hd,eq⟩ := real_sign _ _ _ (depth h hi) (depth h hj) (depth h hk) s
  unfold pt at eq
  rw [node_xy v,node_xy v,node_xy v] at eq
  simp only [site,eq,turnAt,pt,ne_eq,div_eq_zero_iff,hd.ne',or_false,div_pos_iff_of_pos_right hd,
    div_lt_iff₀ hd,zero_mul,Int.cast_eq_zero,Int.cast_pos,Int.cast_lt_zero,and_self]

theorem turns (h : test w s r = true) (v : sighted w = true) (hi : i < w.length) :
    Turn (chart w v) s i := by
  have ha := (listed (e:=w[i]!.1) h hi (by simp [labels])).2.2.2.2.1
  have hb := (listed (e:=w[i]!.2.1) h hi (by simp [labels])).2.2.2.2.1
  have hc := (listed (e:=w[i]!.2.2) h hi (by simp [labels])).2.2.2.2.1
  have p := (Bool.and_eq_true_iff.mp (checkVertex h hi)).2
  simpa only [Turn,positive,(read h v hi ha hb).1,(read h v hi hb hc).1,(read h v hi hc ha).1,
    (read h v hi ha hb).2.1,(read h v hi hb hc).2.1,(read h v hi hc ha).2.1,
    order3,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,decide_eq_true_eq,and_assoc,or_assoc] using p

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary
