/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.PageBoundarySize

/-! Inclusion-exclusion on the genuine open cells of a radial grid.
Closed cells have value one. Removing endpoints gives minus one for
each open edge. Removing the boundary of a page leaves one. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount
noncomputable section
open Set Topology Rays Radial
open scoped Classical
variable {w : Web} {a : Table} {ts : Web} {d : Grid} {s : Soup} {n : ℕ}
  {b e : Block} {H : Common w a ts d s n} {V : View w} {x : Coeff}

def sign (b : Block) : ℤ := if b.side then -1 else 1

def unionOf (H : Common w a ts d s n) (V : View w) (l : Finset Block) :=
  {y | ∃ b ∈ l, y ∈ region H V b}

def Integral (H : Common w a ts d s n) (V : View w) (b : Block) :=
  Sweep.Measure 3 (Sweep.char (region H V b)) (sign b)

theorem apart {l : Finset Block} (g : Good H b) (f : ∀ e ∈ l, Good H e) (n : b ∉ l) :
    region H V b ∩ unionOf H V l = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro y ⟨h,e,m,t⟩
  exact n ((unique g (f e m) h t).symm ▸ m)

theorem total (l : Finset Block) (f : ∀ e ∈ l, Good H e ∧ Integral H V e) :
    Sweep.Measure 3 (Sweep.char (unionOf H V l)) (∑ b ∈ l, sign b) := by
  induction l using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,show unionOf H V ∅ = ∅ by ext; simp [unionOf]]
    exact Sweep.blank _
  | @insert b l n ih =>
    obtain ⟨g,u⟩ := f b (Finset.mem_insert_self _ _)
    have h := fun e (m : e ∈ l) => f e (Finset.mem_insert_of_mem m)
    have k := apart (V:=V) g (fun e m => (h e m).1) n
    have v : unionOf H V (insert b l) = region H V b ∪ unionOf H V l := by
      ext; simp [unionOf,or_and_right,exists_or]
    rw [v,Finset.sum_insert n]
    have a := Sweep.Measure.union u (ih h) (by rw [k]; exact Sweep.blank _ :
      Sweep.Measure 3 (Sweep.char (region H V b ∩ unionOf H V l)) 0)
    rwa [sub_zero] at a

theorem remove (h : Law H V) (g : Good H b) (l : Finset Block)
    (part : ∀ x ∈ Radial.Closed a b, Inner a b x ∨ ∃ e ∈ l, Inner a e x)
    (f : ∀ e ∈ l, Good H e ∧ e.incl b = true ∧ Integral H V e)
    (n : b ∉ l) (s : 1 - ∑ e ∈ l, sign e = sign b) : Integral H V b := by
  have eq : project H V '' Radial.Closed a b = region H V b ∪ unionOf H V l := by
    ext y
    constructor
    · rintro ⟨x,m,rfl⟩
      rcases part x m with t|⟨e,u,t⟩
      · exact .inl ⟨x,t,rfl⟩
      exact .inr ⟨e,u,x,t,rfl⟩
    · rintro (⟨x,m,rfl⟩|⟨e,u,x,m,rfl⟩)
      · exact ⟨x,m.1,rfl⟩
      exact ⟨x,mono (f e u).2.1 m.1,rfl⟩
  have dis := apart (V:=V) g (fun e m => (f e m).1) n
  have v := (h _ g).2.sub (total l (fun e m => ⟨(f e m).1,(f e m).2.2⟩))
  rw [eq,s] at v
  unfold Integral
  convert v using 1
  ext y
  by_cases p : y ∈ region H V b
  · have u : y ∉ unionOf H V l := fun q => (Set.notMem_empty y) (dis ▸
      (show y ∈ region H V b ∩ unionOf H V l from ⟨p,q⟩))
    simp [Sweep.char,p,u]
  · simp [Sweep.char,p]

theorem point_value (h : Law H V) (g : Good H b) (k : b.keys.length = 1) (p : b.lo = b.hi) :
    Integral H V b := by
  obtain ⟨i,t⟩ := List.length_eq_one_iff.mp k
  have eq : {x | Inner a b x} = Radial.Closed a b := by
    ext x
    refine ⟨fun m => m.1,fun m => ⟨m,?_,.inl p⟩⟩
    intro j r
    have e : j = i := by simpa [t] using r
    subst j
    obtain ⟨u,_,l,_,q⟩ := closed_iff.mp m
    by_contra n
    have z : radius a x = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      by_cases d : j = i
      · exact d.symm ▸ le_antisymm (le_of_not_gt n) (u i)
      exact q j (by simp [t,d])
    linarith [show (0:ℝ) < b.lo by exact_mod_cast g.ready.1]
  rw [Integral,region,eq,show sign b = 1 by simp [sign,Block.side,k,p]]
  exact (h _ g).2

theorem points_sum (g : Good H b) : (∑ e ∈ points b, sign e) = ((points b).card : ℤ) := by
  have sig (e) (m : e ∈ points b) : sign e = 1 := by
    obtain ⟨_,k,u⟩ := point_in m g.ready.2.1
    simp [sign,Block.side,k,u]
  rw [Finset.sum_congr rfl sig]
  simp

theorem disjoint (g : Good H b) : Disjoint (points b) (lines b) := by
  apply Finset.disjoint_left.mpr
  intro e m t
  obtain ⟨_,k,u⟩ := point_in m g.ready.2.1
  have n := side_length (line_in t g.ready.2.1).2
  omega

theorem line_value (h : Law H V) (g : Good H b) (p : b.side = true) : Integral H V b := by
  apply remove h g (points b) (fun _ => side_parts g p)
  · intro e m
    obtain ⟨q,t,u⟩ := point_in m g.ready.2.1
    exact ⟨g.point m,q,point_value h (g.point m) t u⟩
  · intro m
    obtain ⟨_,k,u⟩ := point_in m g.ready.2.1
    have := side_length p
    omega
  · rw [points_sum g,ends g.ord p]
    simp [sign,p]

theorem no_side (p : b.sane ts = true) : b.side ≠ true := by
  intro t
  have := side_length t
  have := (sizes p).2.2.1
  omega

theorem page_value (h : Law H V) (g : Good H b) (p : b.sane ts = true) : Integral H V b := by
  apply remove h g (points b ∪ lines b) (fun _ => face_parts g p)
  · intro e m
    rcases Finset.mem_union.mp m with m|m
    · obtain ⟨q,t,u⟩ := point_in m g.ready.2.1
      exact ⟨g.point m,q,point_value h (g.point m) t u⟩
    obtain ⟨q,t⟩ := line_in m g.ready.2.1
    exact ⟨g.line m,q,line_value h (g.line m) t⟩
  · intro m
    rcases Finset.mem_union.mp m with m|m
    · obtain ⟨_,k,_⟩ := point_in m g.ready.2.1
      have := (sizes p).2.2.1
      omega
    exact no_side p (line_in m g.ready.2.1).2
  · have sig (e) (m : e ∈ lines b) : sign e = -1 := by
      simp [sign,(line_in m g.ready.2.1).2]
    rw [Finset.sum_union (disjoint g),points_sum g,Finset.sum_congr (s₁ := lines b) rfl sig,cycle p]
    simp [sign,no_side p]

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount
