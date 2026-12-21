/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.SewnRail

/-! A point in an end collar can come from its two rectangles
    or the boundary of the middle section. The depth calculation
    includes the interfaces at depth exactly one. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film
noncomputable section
open Rays Tri

def depth (o : Bool) (p : XYZ) := level o (PL.up p)

theorem linear_depth (o : Bool) : Tri.Linear (depth o) := by
  have u : Tri.Linear PL.up := by intro a b c r s t e; simp [PL.up,bary]
  cases o
  · exact u
  · exact linear_sub (const _) u

theorem same_side {o k : Bool} {t : ℝ} {x : PL.Plane} (lt : t ≤ 1)
    (h : depth o (PL.atLevel x (level k t)) ≤ 3/2) : o = k := by
  cases o <;> cases k <;> first | rfl | simp [depth,level,PL.up,PL.atLevel] at h; linarith

namespace Rail
variable (d : Rail) {A : Cell} {s : Slot}

def Bounds (l : ℝ) (u : Node) :=
  l ≤ depth d.o u.point ∧ depth d.o u.point ≤ 3/2 ∧
    (PL.xy u.point = d.left ∨ PL.xy u.point = d.right ∨ l = 1 ∧ 1 < depth d.o u.point)

theorem rows (h : d.inBand s A = true) : ∃ l, ∀ u ∈ nodes A, d.Bounds l u := by
  have e (k : ℝ) (x : PL.Plane) : depth d.o (PL.atLevel x (level d.o k)) = k := by
    simp [depth,level,PL.atLevel,PL.up]
    split_ifs <;> ring
  have h1 : d.Bounds 0 d.u := by
    rw [Bounds,d.u_eq,e]
    exact ⟨le_rfl,by norm_num,Or.inl rfl⟩
  have h2 : d.Bounds 0 d.v := by
    rw [Bounds,d.v_eq,e]
    exact ⟨le_rfl,by norm_num,Or.inr (Or.inl rfl)⟩
  have h3 (k : ℝ) (l : k ≤ 1) : d.Bounds k d.p := by
    rw [Bounds,d.p_eq,e]
    exact ⟨l,by norm_num,Or.inl rfl⟩
  have h4 (k : ℝ) (l : k ≤ 1) : d.Bounds k d.q := by
    rw [Bounds,d.q_eq,e]
    exact ⟨l,by norm_num,Or.inr (Or.inl rfl)⟩
  simp only [inBand,Bool.or_eq_true,beq_iff_eq] at h
  rcases h with (rfl|rfl)|h
  · exact ⟨0,by simp only [first,nodes,List.forall_mem_cons,h1,h2,h4 0 zero_le_one,
      List.not_mem_nil,IsEmpty.forall_iff,implies_true,true_and]⟩
  · exact ⟨0,by simp only [second,nodes,List.forall_mem_cons,h1,h3 0 zero_le_one,h4 0 zero_le_one,
      List.not_mem_nil,IsEmpty.forall_iff,implies_true,true_and]⟩
  refine ⟨1,fun u hu => ?_⟩
  have m := List.all_eq_true.mp h u hu
  simp only [Bool.or_eq_true,beq_iff_eq] at m
  rcases m with (rfl|rfl)|m
  · exact h3 1 le_rfl
  · exact h4 1 le_rfl
  · have e : depth d.o u.point = 3/2 := by
      simp [depth,level,PL.up,Node.point,m]
      norm_num
    rw [Bounds,e]
    norm_num

theorem part {l r : ℝ} {u : Node} (h : d.Bounds l u) (hr : 0 ≤ r)
    (m : r * (depth d.o u.point - l) ≤ 1-l) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ r ∧ r • PL.xy u.point = (r-s) • d.left + s • d.right := by
  rcases h.2.2 with e|e|⟨rfl,e⟩
  · exact ⟨0,le_rfl,hr,by simp [e]⟩
  · exact ⟨r,hr,le_rfl,by simp [e]⟩
  · have eq : r = 0 := by
      rcases hr.eq_or_lt with f|f
      · exact f.symm
      · exact False.elim ((not_le.mpr (mul_pos f (sub_pos.mpr e))) (by simpa only [sub_self] using m))
    exact ⟨0,le_rfl,hr,by simp [eq]⟩

theorem slice (h : d.inBand s A = true) {o : Bool} {t : ℝ} {x : PL.Plane} (lt : t ≤ 1)
    (m : PL.atLevel x (level o t) ∈ Closed A) : d.o = o ∧ d.Arc x := by
  obtain ⟨l,p⟩ := d.rows h
  have a := p A.p (by simp [nodes])
  have b := p A.q (by simp [nodes])
  have c := p A.r (by simp [nodes])
  have k : depth d.o (PL.atLevel x (level o t)) ≤ 3/2 :=
    sub_nonneg.mp (constant_sign (linear_sub (const (3/2)) (linear_depth d.o))
      (sub_nonneg.mpr a.2.1) (sub_nonneg.mpr b.2.1) (sub_nonneg.mpr c.2.1) _ m)
  have e := same_side lt k
  subst o
  refine ⟨rfl,?_⟩
  obtain ⟨r,s,t',hr,hs,ht,total,u⟩ := m
  have g := congrArg (depth d.o) u
  have f : depth d.o (PL.atLevel x (level d.o t)) = t := by
    simp [depth,level,PL.atLevel,PL.up]
    split_ifs <;> ring
  rw [f,linear_depth _ _ _ _ _ _ _ total] at g
  have v : r * (depth d.o A.p.point-l) + s * (depth d.o A.q.point-l) +
      t' * (depth d.o A.r.point-l) ≤ 1-l := by
    linarith only [lt,g,congrArg (· * l) total]
  have ra := mul_nonneg hr (sub_nonneg.mpr a.1)
  have rb := mul_nonneg hs (sub_nonneg.mpr b.1)
  have rc := mul_nonneg ht (sub_nonneg.mpr c.1)
  obtain ⟨i,hi,ki,ui⟩ := d.part a hr (by linarith only [v,rb,rc])
  obtain ⟨m,hm,km,um⟩ := d.part b hs (by linarith only [v,ra,rc])
  obtain ⟨n,hn,kn,un⟩ := d.part c ht (by linarith only [v,ra,rb])
  refine ⟨i+m+n,by linarith,by linarith,?_⟩
  have v : x = r • PL.xy A.p.point + s • PL.xy A.q.point + t' • PL.xy A.r.point :=
    congrArg PL.xy u
  rw [v,ui,um,un,along,blend,← total,show r+s+t'-(i+m+n) = (r-i)+(s-m)+(t'-n) by ring]
  simp only [add_smul]
  ac_rfl

end Rail
end
end JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film
