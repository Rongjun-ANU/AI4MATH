/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.SewnMovie

/-! Transfer the integer separation certificates to the real triangular
    pages. A strict barycentric coefficient must belong to the common
    face. In particular the relative interior of each triangle is
    disjoint from every sheet with a different owner. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film
noncomputable section
open Set Rays Tri

def Node.point (p : Node) : XYZ := (p.x / (p.d:ℝ),p.y / (p.d:ℝ),(p.h:ℝ)/2)
def Closed (A : Cell) := page A.p.point A.q.point A.r.point
def center (A : Cell) := bary A.p.point A.q.point A.r.point (1/3) (1/3) (1/3)

def Plane.score (g : Plane) (p : XYZ) : ℝ :=
  g.v.1 * p.1 + g.v.2 * p.2.1 - ((g.slope:ℝ) * (2*p.2.2) + g.off)

theorem Plane.linear (g : Plane) : Linear g.score := by
  intro a b c r s t e
  simp [score,bary]
  rw [show t = 1-r-s by linarith]
  ring

theorem Plane.evaluate (g : Plane) (p : Node) (h : 0 < p.d) :
    g.score p.point = (g.eval p : ℝ)/p.d := by
  have v : (p.d:ℝ) ≠ 0 := by exact_mod_cast h.ne'
  simp [score,Node.point,eval,scale]
  field_simp

variable {A B : Cell} {S : List Cell} {x : XYZ}

theorem atNode {p : Node} (h : p ∈ nodes A) : p.point ∈ Closed A := by
  simp only [nodes,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact Tri.left
  · exact Tri.mid
  · exact Tri.right

theorem center_mem (A : Cell) : center A ∈ Closed A :=
  ⟨_,_,_,by norm_num,by norm_num,by norm_num,by norm_num,rfl⟩

theorem Cell.bounds (h : nonflat A = true) (p : Node) (m : p ∈ nodes A) :
    0 < p.d ∧ p.h ≤ 6 := by
  have v := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 _ m
  simpa using v

theorem nonneg {g : Plane} (h : nonflat A = true) (u : ∀ p ∈ nodes A, 0 ≤ g.eval p) :
    ∀ x ∈ Closed A, 0 ≤ g.score x := by
  have l (p : Node) (m : p ∈ nodes A) : 0 ≤ g.score p.point := by
    rw [g.evaluate p (Cell.bounds h p m).1]
    exact div_nonneg (by exact_mod_cast u _ m) (by exact_mod_cast (Cell.bounds h p m).1.le)
  exact constant_sign g.linear (l A.p (by simp [nodes]))
    (l A.q (by simp [nodes])) (l A.r (by simp [nodes]))

theorem nonpos {g : Plane} (h : nonflat B = true) (u : ∀ p ∈ nodes B, g.eval p ≤ 0) :
    ∀ x ∈ Closed B, g.score x ≤ 0 := by
  have l (p : Node) (m : p ∈ nodes B) : 0 ≤ -g.score p.point := by
    rw [neg_nonneg,g.evaluate p (Cell.bounds h p m).1]
    exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast u _ m)
      (by exact_mod_cast (Cell.bounds h p m).1.le)
  exact fun x k => neg_nonneg.mp (constant_sign (Tri.neg g.linear) (l B.p (by simp [nodes]))
    (l B.q (by simp [nodes])) (l B.r (by simp [nodes])) x k)

theorem wall (ok : test S = true) (ha : A ∈ S) (hb : B ∈ S)
    (ne : A.owner ≠ B.owner) :
    ∃ g : Plane, (∀ x ∈ Closed A, 0 ≤ g.score x) ∧ (∀ x ∈ Closed B, g.score x ≤ 0) ∧
      (∀ p ∈ nodes A, p ∉ nodes B → 0 < g.score p.point) ∧ 0 < g.score (center A) := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1
  have z := List.all_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 A ha) B hb
  have diff : A ≠ B := fun e => ne (e ▸ rfl)
  simp only [separated,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,diff,ne,
    false_or,↓reduceIte,Bool.not_eq_true',cuts,List.all_eq_true,decide_eq_true_eq,
    List.contains_iff_mem] at z
  let g := propose A B
  have u := nonneg (g:=g) (h A ha) (fun p m => (z.2.1 p m).1)
  have v := nonpos (g:=g) (h B hb) z.2.2
  have positive (p : Node) (m : p ∈ nodes A) (no : p ∉ nodes B) : 0 < g.score p.point := by
    have d := (Cell.bounds (h _ ha) _ m).1
    rw [g.evaluate p d]
    exact div_pos (by exact_mod_cast ((z.2.1 p m).2.resolve_left no)) (by exact_mod_cast d)
  refine ⟨g,u,v,positive,?_⟩
  have n : ∃ p ∈ nodes A, p ∉ nodes B := by
    by_contra! all
    exact Bool.eq_false_iff.mp z.1 (List.all_eq_true.mpr fun p m => List.contains_iff_mem.mpr (all p m))
  obtain ⟨p,m,no⟩ := n
  have lt := positive p m no
  have a := u _ Tri.left
  have b := u _ Tri.mid
  have c := u _ Tri.right
  rw [center,g.linear _ _ _ _ _ _ (by norm_num)]
  simp only [nodes,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl <;> linarith

theorem closed_mix (a b c : XYZ) {x y : XYZ} (hx : x ∈ page a b c) (hy : y ∈ page a b c)
    {t : ℝ} (ht : 0 ≤ t) (le : t ≤ 1) : mix x y t ∈ page a b c := by
  obtain ⟨r,s,u,f,g,h,i,rfl⟩ := hx
  obtain ⟨k,l,m,b',c',d',v,rfl⟩ := hy
  have sign : 0 ≤ 1-t := sub_nonneg.mpr le
  refine ⟨(1-t)*r+t*k,(1-t)*s+t*l,(1-t)*u+t*m,
    add_nonneg (mul_nonneg sign f) (mul_nonneg ht b'),
    add_nonneg (mul_nonneg sign g) (mul_nonneg ht c'),
    add_nonneg (mul_nonneg sign h) (mul_nonneg ht d'),?_,?_⟩
  · rw [show u = 1-r-s by linarith,show m = 1-k-l by linarith]
    ring
  · simp only [mix,bary,smul_add,smul_smul,add_smul]
    ac_rfl

theorem Plane.mix (g : Plane) (x y : XYZ) (t : ℝ) :
    g.score (Fixed.mix x y t) = (1-t)*g.score x + t*g.score y := by
  have h := g.linear x y x (1-t) t 0 (by ring)
  simpa [bary,Fixed.mix] using h

theorem center_line (ok : test S = true) (ha : A ∈ S) (hb : B ∈ S)
    (hx : x ∈ Closed A) {t : ℝ} (pos : 0 < t) (le : t ≤ 1)
    (m : mix x (center A) t ∈ Closed B) : A.owner = B.owner := by
  by_contra ne
  obtain ⟨g,u,v,_,lt⟩ := wall ok ha hb ne
  have k := v _ m
  rw [g.mix] at k
  exact k.not_gt (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr le) (u _ hx)) (mul_pos pos lt))

theorem edge_line (ok : test S = true) (ha : A ∈ S) (hb : B ∈ S)
    {p q : Node} (hp : p ∈ nodes A) (hq : q ∈ nodes A) {t : ℝ}
    (pos : 0 < t) (lt : t < 1) (m : mix p.point q.point t ∈ Closed B)
    (ne : A.owner ≠ B.owner) : p ∈ nodes B ∧ q ∈ nodes B := by
  obtain ⟨g,u,v,k,_⟩ := wall ok ha hb ne
  have h := v _ m
  rw [g.mix] at h
  constructor
  · by_contra no
    exact h.not_gt (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr lt) (k _ hp no))
      (mul_nonneg pos.le (u _ (atNode hq))))
  · by_contra no
    exact h.not_gt (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr lt.le) (u _ (atNode hp)))
      (mul_pos pos (k _ hq no)))

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film
