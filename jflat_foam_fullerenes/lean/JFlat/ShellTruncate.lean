/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellPairCut
import JFlat.ProjectedFlat

/-! Truncation of triangular faces and line segments by closed half-spaces.
A face on the cutting plane is retained, including degenerate faces. -/

namespace JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab
noncomputable section
open Set Topology
open JFlat.PL (Space Plane atLevel xy)
open JFlat.Disk.Spherical.Fixed (Components atom transfer transfer_at)
open JFlat.Disk.Spherical.Fixed.Ordinary.Cellular
open Sweep
open scoped Classical
variable {S Z T U : Set Space} {P : Prescribed.Diagram} {W : Set Plane}
  {A B : Representative P W} {K : Type} [Field K]

namespace Scene.Truncate
open JFlat.Disk.Spherical.Fixed
open Tri
open PL.Cone (ray)
variable {x y z : Space} {f : Space → ℝ}

def keep (f : Space → ℝ) := {x | 0 ≤ f x}

theorem affine (h : Linear f) (x y : Space) (r : ℝ) :
    f (ray x y r) = (1-r) * f x + r * f y := by
  simpa [bary,ray] using h x y y (1-r) r 0 (by ring)

theorem directed (h : Linear f) (a : 0 ≤ f x) : Wires (Between x y ∩ keep f) := by
  by_cases b : 0 ≤ f y
  · have e : Between x y ⊆ keep f := by
      rintro _ ⟨r,u,rfl⟩
      change 0 ≤ f _
      rw [affine h]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr u.2) a) (mul_nonneg u.1 b)
    rw [inter_eq_left.mpr e]
    exact .single ⟨_,_,rfl⟩
  let k := f x / (f x - f y)
  have d : 0 < f x - f y := by linarith
  have m : 0 ≤ k := div_nonneg a d.le
  have n : k ≤ 1 := (div_le_one d).mpr (by linarith)
  have j (r : ℝ) : ray x y r ∈ keep f ↔ r ≤ k := by
    change 0 ≤ f _ ↔ r ≤ _ / _
    rw [affine h,le_div_iff₀ d]
    constructor <;> intro i <;> linarith
  have l (t : ℝ) : ray x (ray x y k) t = ray x y (t*k) := by
    ext <;> simp [ray] <;> ring
  apply Pieces.single
  refine ⟨x,ray x y k,?_⟩
  ext u
  constructor
  · rintro ⟨⟨r,v,rfl⟩,p⟩
    have q := (j r).mp p
    rcases m.eq_or_lt with e|e
    · refine ⟨0,⟨le_rfl,zero_le_one⟩,?_⟩
      rw [l,zero_mul,v.1.antisymm (q.trans e.ge)]
    · refine ⟨r/k,⟨div_nonneg v.1 m,(div_le_one e).mpr q⟩,?_⟩
      rw [l,div_mul_cancel₀ _ e.ne']
  · rintro ⟨r,v,rfl⟩
    have q : r*k ≤ k := mul_le_of_le_one_left m v.2
    rw [l]
    exact ⟨⟨_,⟨mul_nonneg v.1 m,q.trans n⟩,rfl⟩,(j _).mpr q⟩

theorem segment (h : Linear f) (x y : Space) : Wires (Between x y ∩ keep f) := by
  by_cases a : 0 ≤ f x
  · exact directed h a
  by_cases b : 0 ≤ f y
  · have r (v w : Space) : Between v w ⊆ Between w v := by
      rintro _ ⟨s,⟨l,k⟩,rfl⟩
      exact ⟨1-s,⟨by linarith,by linarith⟩,by simp [ray,add_comm]⟩
    rw [Subset.antisymm (r x y) (r y x)]
    exact directed h b
  have e : Between x y ∩ keep f = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro _ ⟨⟨r,u,rfl⟩,p⟩
    change 0 ≤ f _ at p
    rw [affine h] at p
    rcases u.1.eq_or_lt with t|t
    · simp [← t,a] at p
    exact (add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr u.2) (le_of_not_ge a)) (mul_neg_of_pos_of_neg t (lt_of_not_ge b))).not_ge p
  rw [e]; exact .nil

theorem wires (h : Linear f) (p : Wires S) : Wires (S ∩ keep f) := by
  induction p with
  | nil => rw [empty_inter]; exact .nil
  | cons q _ a =>
    obtain ⟨x,y,rfl⟩ := q
    rw [union_inter_distrib_right]
    exact (segment h x y).join a

theorem positive (h : Linear f) (a : 0 ≤ f x) (b : 0 ≤ f y) (c : 0 ≤ f z) :
    PL.Polyhedral (page x y z ∩ keep f) := by
  rw [inter_eq_left.mpr (show page x y z ⊆ keep f from fun p => constant_sign h a b c p)]
  exact flat _ _ _

theorem remove_vertex (h : Linear f) (a : f x < 0) (b : f y ≤ 0) (c : f z ≤ 0) :
    PL.Polyhedral (page x y z ∩ keep f) := by
  have e : page x y z ∩ keep f = Between y z ∩ keep f := by
    ext p
    constructor
    · rintro ⟨⟨r,s,t,i,j,k,l,rfl⟩,m⟩
      have d : r = 0 := by
        change 0 ≤ f _ at m
        rw [h _ _ _ _ _ _ l] at m
        by_contra ne
        linarith [mul_neg_of_pos_of_neg (i.lt_of_ne (Ne.symm ne)) a,
          mul_nonpos_of_nonneg_of_nonpos j b,mul_nonpos_of_nonneg_of_nonpos k c]
      subst r
      exact ⟨⟨t,⟨k,by linarith⟩,by simp [bary,ray,show 1-t = s by linarith]⟩,m⟩
    · rintro ⟨⟨t,v,rfl⟩,m⟩
      exact ⟨⟨0,1-t,t,le_rfl,sub_nonneg.mpr v.2,v.1,by ring,by simp [bary,ray]⟩,m⟩
  rw [e]
  exact (segment h y z).poly

theorem negative (h : Linear f) (a : f x ≤ 0) (b : f y ≤ 0) (c : f z ≤ 0) :
    PL.Polyhedral (page x y z ∩ keep f) := by
  rcases a.eq_or_lt with i|i
  · rcases b.eq_or_lt with j|j
    · rcases c.eq_or_lt with k|k
      · exact positive h i.ge j.ge k.ge
      rw [Tri.flip,Tri.swap]
      exact remove_vertex h k a b
    rw [Tri.swap]
    exact remove_vertex h j a c
  exact remove_vertex h i b c

theorem through (h : Linear f) (a : 0 ≤ f x) (b : f y ≤ 0) (c : f z = 0) :
    PL.Polyhedral (page x y z ∩ keep f) := by
  rcases a.eq_or_lt with i|i
  · exact negative h i.ge b c.le
  rcases b.eq_or_lt with j|j
  · exact positive h a j.ge c.ge
  obtain ⟨k,u,v,e⟩ := zero_at h i j
  rw [divide x y z u v,union_inter_distrib_right]
  exact .join (positive h a e.ge c.ge) (negative h b e.le c.le)

theorem across (h : Linear f) (a : 0 < f x) (b : f y < 0) :
    PL.Polyhedral (page x y z ∩ keep f) := by
  obtain ⟨k,u,v,e⟩ := zero_at h a b
  rw [divide x y z u v,union_inter_distrib_right]
  rcases le_total 0 (f z) with c|c
  · refine .join (positive h a.le e.ge c) ?_
    rw [Tri.flip,Tri.swap]
    exact through h c b.le e
  refine .join ?_ (negative h b.le e.le c)
  rw [Tri.flip]
  exact through h a.le c e

theorem triangle (h : Linear f) (x y z : Space) : PL.Polyhedral (page x y z ∩ keep f) := by
  by_cases a : 0 ≤ f x ∧ 0 ≤ f y ∧ 0 ≤ f z
  · exact positive h a.1 a.2.1 a.2.2
  by_cases b : f x ≤ 0 ∧ f y ≤ 0 ∧ f z ≤ 0
  · exact negative h b.1 b.2.1 b.2.2
  have k : (0 < f x ∧ f y < 0) ∨ (0 < f y ∧ f x < 0) ∨
      (0 < f x ∧ f z < 0) ∨ (0 < f z ∧ f x < 0) ∨
      (0 < f y ∧ f z < 0) ∨ (0 < f z ∧ f y < 0) := by grind
  rcases k with k|k|k|k|k|k
  · exact across h k.1 k.2
  · rw [Tri.swap]; exact across h k.1 k.2
  · rw [Tri.flip]; exact across h k.1 k.2
  · rw [Tri.flip,Tri.swap]; exact across h k.1 k.2
  · rw [Tri.swap,Tri.flip]; exact across h k.1 k.2
  · rw [Tri.swap,Tri.flip,Tri.swap]; exact across h k.1 k.2

theorem poly (h : Linear f) (p : PL.Polyhedral S) : PL.Polyhedral (S ∩ keep f) := by
  induction p with
  | empty => rw [empty_inter]; exact .empty
  | join _ _ i j => rw [union_inter_distrib_right]; exact .join i j
  | page x v w flag =>
    have e (a b : Space) : PL.face x a b true = page x (a+x) (b+(a+x)) := by
      rw [as_face,add_sub_cancel_right,add_sub_cancel_right]
    cases flag
    · rw [Tri.diagonal,e,e,union_inter_distrib_right]
      exact .join (triangle h _ _ _) (triangle h _ _ _)
    · rw [e]; exact triangle h _ _ _

theorem up : Linear PL.up := by
  intros a b c r s t _
  simp [bary,PL.up]

theorem poly_slab (p : PL.Polyhedral S) : PL.Polyhedral (S ∩ slab) := by
  have e : slab = keep PL.up ∩ keep (fun x => 1 - PL.up x) := by
    ext x
    exact and_congr Iff.rfl sub_nonneg.symm
  rw [e,← inter_assoc]
  exact poly (linear_sub (Tri.const 1) up) (poly up p)

theorem wires_slab (p : Wires S) : Wires (S ∩ slab) := by
  have e : slab = keep PL.up ∩ keep (fun x => 1 - PL.up x) := by
    ext x
    exact and_congr Iff.rfl sub_nonneg.symm
  rw [e,← inter_assoc]
  exact wires (linear_sub (Tri.const 1) up) (wires up p)

end Scene.Truncate

namespace Scene
variable {a : Scene} {F G : WebEnd}

theorem ClosedCut.actual (p : ClosedCut a F G) : Foam a := by
  apply p.foam
  · obtain ⟨_,_,k,h,_⟩ := p
    rw [← h]
    exact Truncate.poly_slab k.full
  · obtain ⟨_,_,k,_,i,_⟩ := p
    rw [← i]
    exact Truncate.wires_slab k.graph

end Scene

end
end JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab
