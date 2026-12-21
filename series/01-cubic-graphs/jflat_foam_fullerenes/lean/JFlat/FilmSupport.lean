/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.IntrinsicMesh
import JFlat.RetainedFilm

/-! The vertices with positive barycentric coordinates recover the
unique open simplex containing a given point of a certified strip. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount
noncomputable section
open Set Topology Sewn Sewn.Film Tri
open Rays (XYZ)
open scoped Classical
variable {S : List Cell} {A : Cell} {x y : XYZ} {u v : Node} {e : Node × Node}

def Coords (A : Cell) (x : XYZ) (U : Set Node) :=
  ∃ r s t : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ 0 ≤ t ∧ r+s+t = 1 ∧
    x = bary A.p.point A.q.point A.r.point r s t ∧
    ∀ w, w ∈ U ↔ (0 < r ∧ w = A.p) ∨ (0 < s ∧ w = A.q) ∨ (0 < t ∧ w = A.r)

variable {U V : Set Node}

theorem Coords.unique (h : Coords A x U) (k : Coords A x V)
    (a : test S = true) (b : Film.named S = true) (m : A ∈ S) : U = V := by
  obtain ⟨_,_,_,_,_,_,s,f,p⟩ := h
  obtain ⟨_,_,_,_,_,_,t,g,q⟩ := k
  obtain ⟨rfl,rfl,rfl⟩ := bary_unique a b m s t (f.symm.trans g)
  exact Set.ext fun w => (p w).trans (q w).symm

theorem at_node (m : u ∈ nodes A) : Coords A u.point {u} := by
  simp only [nodes,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · exact ⟨1,0,0,by simp [bary]⟩
  · exact ⟨0,1,0,by simp [bary]⟩
  · exact ⟨0,0,1,by simp [bary]⟩

theorem Coords.blend (p : Coords A x U) (q : Coords A y V) {t : ℝ} (a : 0 < t) (b : t < 1) :
    Coords A (mix x y t) (U ∪ V) := by
  obtain ⟨i,j,k,o,l,r,g,rfl,h⟩ := p
  obtain ⟨d,e,f,m,n,s,v,rfl,w⟩ := q
  have u := sub_pos.mpr b
  refine ⟨(1-t)*i+t*d,(1-t)*j+t*e,(1-t)*k+t*f,add_nonneg (mul_nonneg u.le o) (mul_nonneg a.le m),
    add_nonneg (mul_nonneg u.le l) (mul_nonneg a.le n),
    add_nonneg (mul_nonneg u.le r) (mul_nonneg a.le s),?_,?_,?_⟩
  · linarith [congrArg (fun z => (1-t)*z) g,congrArg (fun z => t*z) v]
  · simp only [mix,bary,add_smul,smul_add,mul_smul]
    ac_rfl
  have pos {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
      0 < (1-t)*x+t*y ↔ 0 < x ∨ 0 < y := by
    constructor
    · intro c
      by_cases z : 0 < x
      · exact .inl z
      have i := le_antisymm (le_of_not_gt z) hx
      rw [i,mul_zero,zero_add] at c
      exact .inr (pos_of_mul_pos_right c a.le)
    · rintro (c|c)
      · exact add_pos_of_pos_of_nonneg (mul_pos u c) (mul_nonneg a.le hy)
      · exact add_pos_of_nonneg_of_pos (mul_nonneg u.le hx) (mul_pos a c)
  intro z
  rw [mem_union,h,w,pos o m,pos l n,pos r s]
  tauto

theorem open_coords (m : Interior A x) : Coords A x {v | v ∈ nodes A} := by
  obtain ⟨r,s,t,a,b,c,d,y⟩ := m
  exact ⟨_,_,_,a.le,b.le,c.le,d,y,by simp [nodes,a,b,c]⟩

variable (a : test S = true) (b : Film.named S = true)

include a b in
theorem distinct_nodes (m : A ∈ S) : A.p.point ≠ A.q.point ∧ A.q.point ≠ A.r.point ∧
    A.r.point ≠ A.p.point := by
  have f {p q r : XYZ} (h : Independent p q r) : p ≠ q := by
    intro e
    have y := (h 1 (-1) 0 (by norm_num) (by simp [bary,e])).1
    norm_num at y
  have k := independent a b m
  exact ⟨f k,f k.rotate,f k.rotate.rotate⟩

include a b in
theorem bar_ne (h : e ∈ bars S) : e.1.point ≠ e.2.point := by
  obtain ⟨C,j,u⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp h)
  obtain ⟨r,s,t⟩ := distinct_nodes a b j
  simp only [sides,List.mem_cons,List.not_mem_nil,or_false] at u
  rcases u with rfl|rfl|rfl <;> unfold spoke <;> split <;> simp_all only [ne_eq,not_false_eq_true] <;> grind

theorem ordered (h : e ∈ bars S) : number e.1 ≤ number e.2 := by
  obtain ⟨C,_,u⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp h)
  simp only [sides,List.mem_cons,List.not_mem_nil,or_false] at u
  rcases u with rfl|rfl|rfl <;> unfold spoke <;> split <;> dsimp <;> omega

include a b in
theorem triple_nodes (m : A ∈ S) : ¬ ({p | p ∈ nodes A} : Set Node) ⊆ {u,v} := by
  obtain ⟨i,j,k⟩ := distinct_nodes a b m
  intro q
  have x := q (show A.p ∈ nodes A by simp [nodes])
  have y := q (show A.q ∈ nodes A by simp [nodes])
  have z := q (show A.r ∈ nodes A by simp [nodes])
  simp only [mem_insert_iff,mem_singleton_iff] at x y z
  grind

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount
