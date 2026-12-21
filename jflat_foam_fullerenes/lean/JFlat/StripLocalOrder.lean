/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.StripLocalChart

/-! Reindexing barycentric coordinates and detecting which vertices
are common to two incident triangles. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film
noncomputable section
open Set Topology Filter Tri
open Unbounded.Shell.Joint
open Rays (XYZ)
open scoped Classical
namespace StripChart

variable {D : List Cell} {p q r v w : Node} {A B : Cell}

/-- Ordering the vertices does not affect the closed triangle. -/
structure Order (A : Cell) (p q r : Node) : Prop where
  whole : page p.point q.point r.point = Closed A
  points : ∀ n, n ∈ nodes A ↔ n = p ∨ n = q ∨ n = r
  indep : Independent p.point q.point r.point

theorem ordered (ok : test D = true) (nm : named D = true) (h : A ∈ D) :
    Order A A.p A.q A.r :=
  ⟨rfl,by simp [nodes],independent ok nm h⟩

namespace Order

theorem rotate (h : Order A p q r) : Order A q r p := by
  refine ⟨?_,fun n => by rw [h.points]; tauto,h.indep.rotate⟩
  rw [← h.whole,Tri.flip q.point,Tri.swap q.point]

theorem flip (h : Order A p q r) : Order A p r q := by
  refine ⟨(Tri.flip ..).trans h.whole,fun n => by rw [h.points]; tauto,?_⟩
  intro a b c k e
  obtain ⟨x,y,z⟩ := h.indep a c b (by linarith) (by
    rw [← e]
    unfold bary
    ac_rfl)
  exact ⟨x,z,y⟩

theorem diff (h : Order A p q r) : p ≠ q := by
  intro e
  have v := (h.indep 1 (-1) 0 (by norm_num) (by simp [bary,e])).1
  norm_num at v

theorem mem (h : Order A p q r) : p ∈ nodes A := (h.points p).mpr (.inl rfl)

theorem pool_of_mem (m : A ∈ D) (e : p ∈ nodes A) : p ∈ pool D :=
  List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨_,m,e⟩)

theorem in_pool (h : Order A p q r) (m : A ∈ D) : p ∈ pool D :=
  pool_of_mem m h.mem

theorem one_to_one (h : Order A p q r) : Function.Injective (tri p q r) := by
  intro u v e
  have s : bary p.point q.point r.point
      ((1-u.1-u.2)-(1-v.1-v.2)) (u.1-v.1) (u.2-v.2) = 0 := by
    rw [← sub_self (tri p q r v)]
    conv_rhs => lhs; rw [← e]
    simp only [tri,bary,sub_smul]
    abel
  have t := h.indep _ _ _ (by ring) s
  exact Prod.ext (sub_eq_zero.mp t.2.1) (sub_eq_zero.mp t.2.2)

theorem inside (h : Order A p q r) {u : Param} (a : u ∈ simplex) :
    tri p q r u ∈ Closed A := by
  rw [← h.whole,← on_page]
  exact ⟨u,a,rfl⟩

theorem contact (ok : test D = true) (m : A ∈ D) (n : B ∈ D) (h : Order A p q r)
    {u : Param} (a : u ∈ simplex) (k : tri p q r u ∈ Closed B) :
    (u.1 ≠ 0 → q ∈ nodes B) ∧ (u.2 ≠ 0 → r ∈ nodes B) := by
  by_cases e : A = B
  · subst B
    exact ⟨fun _ => h.rotate.mem,fun _ => h.rotate.rotate.mem⟩
  obtain ⟨g,l,b,c⟩ := halfspace ok m n e
  have t := b _ k
  rw [tri,g.linear _ _ _ _ _ _ (by ring)] at t
  obtain ⟨i,j,d⟩ := a
  have z := mul_nonneg (show 0 ≤ 1-u.1-u.2 by linarith) (l _ (atNode h.mem))
  constructor
  · intro f
    by_contra f'
    have b' := mul_nonneg j (l _ (atNode h.rotate.rotate.mem))
    have c' := mul_pos (lt_of_le_of_ne i (Ne.symm f)) (c _ h.rotate.mem f')
    linarith
  · intro f
    by_contra f'
    have b' := mul_nonneg i (l _ (atNode h.rotate.mem))
    have c' := mul_pos (lt_of_le_of_ne j (Ne.symm f)) (c _ h.rotate.rotate.mem f')
    linarith

end Order

def others (p : Node) (A : Cell) : Node × Node :=
  if p = A.p then (A.q,A.r) else if p = A.q then (A.r,A.p) else (A.p,A.q)

theorem vertex_order (ok : test D = true) (nm : named D = true) (h : A ∈ D) (m : p ∈ nodes A) :
    Order A p (others p A).1 (others p A).2 := by
  have k := ordered ok nm h
  unfold others
  split
  · rename_i e
    rw [e]
    exact k
  split
  · rename_i e
    rw [e]
    exact k.rotate
  have u : p = A.r := by rw [k.points] at m; tauto
  rw [u]
  exact k.rotate.rotate

def third (e : Node × Node) (A : Cell) :=
  let t := others e.1 A
  if e.2 = t.1 then t.2 else t.1

theorem bar_order (ok : test D = true) (nm : named D = true) {e : Node × Node}
    (m : e ∈ bars D) (k : A ∈ atBar D e) : Order A e.1 e.2 (third e A) := by
  have ne : e.1 ≠ e.2 :=
    fun v => Cellular.FilmCount.bar_ne ok nm m (congrArg Node.point v)
  simp only [atBar,List.mem_filter,Film.pair,Bool.and_eq_true,List.contains_iff_mem] at k
  have u := vertex_order ok nm k.1 k.2.1
  simp only [third]
  split
  · rename_i f
    rw [f]
    exact u
  have v : e.2 = (others e.1 A).2 := by
    have h := (u.points _).mp k.2.2
    tauto
  rw [v]
  exact u.flip

end StripChart

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film
