/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.PageBoundary

/-! A retained collar is a cylinder on the closed web trace.
Its intersection with the projected pages is its entire base.
This proves Euler invariance without assuming a topological
invariance theorem for a deformation retract. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic
noncomputable section
open Set Topology MarkedInput
open Rays (XYZ)
open scoped Classical
variable {w : Web} {V : View w}

open Sewn
variable {a : Input} {G : Geometry a} {D : Body V} {C : Class}

open Film Film.Boundary Extension
open PL (xy atLevel)
variable {c : Paint} {k : ℕ} {b : Bool} {e : Expression}

def base (F : D.Color c) (k : ℕ) := D.retained F k ∩ {x | PL.up x ≤ D.height}

theorem to_lid (F : D.Color c) (t : D.Traced) (a : D.Collared)
    {x : XYZ} (n : x ∈ D.retained F k) (l : D.height < PL.up x) :
    D.lid (xy x) ∈ closure (D.traceSet c k) := by
  let _ := D.finite
  rw [Body.retained,← closure_chosen] at n
  let O := {x | D.height < PL.up x}
  have op : IsOpen O := isOpen_lt continuous_const (by unfold PL.up; fun_prop)
  let g := D.lid ∘ xy
  have cont : Continuous g := by unfold g Body.lid xy atLevel; fun_prop
  have s : MapsTo g (O ∩ chosen F.val k) (D.traceSet c k) := by
    rintro y ⟨lo,m,j⟩
    obtain ⟨p,d⟩ := D.vertical a m lo
    obtain ⟨i,hi,r⟩ := (t.top _).mp p
    exact ⟨_,i,hi,r,by rwa [← t.agrees F i hi _ r p,← d],rfl⟩
  exact s.closure cont (op.inter_closure ⟨l,n⟩)

theorem from_lid (F : D.Color c) (t : D.Traced) (a : D.Collared)
    {u : PL.Plane} (m : D.lid u ∈ closure (D.traceSet c k)) {r : ℝ}
    (lo : D.height ≤ r) (hi : r ≤ D.height + 1) :
    atLevel u r ∈ D.retained F k := by
  have h : D.lid u ∈ D.retained F k := by
    refine closure_minimal ?_ (D.retained_closed F k) m
    rintro _ ⟨v,i,g,p,n,rfl⟩
    have d := (t.top v).mpr ⟨i,g,p⟩
    have ne : F.val (atom d) ≠ k := by rwa [t.agrees F i g _ p d]
    exact mem_iUnion.mpr ⟨⟨_,ne⟩,subset_closure (mem_connectedComponentIn d)⟩
  have eq : D.squeeze (D.height+1-r) (D.lid u) = atLevel u r := by
    change atLevel u ((1-(D.height+1-r)) * (D.height+1) +
      (D.height+1-r) * min (D.height+1) D.height) = _
    rw [min_eq_right (by linarith : D.height ≤ D.height + 1)]
    congr 1
    ring
  rw [← eq]
  exact D.preserves_closed a F k ⟨by linarith,by linarith⟩ h

theorem attach_lid (F : D.Color c) (t : D.Traced) (a : D.Collared) {U : Set PL.Plane}
    (p : PL.Polygonal U) (eq : closure (D.traceSet c k) = D.lid '' U)
    {n : ℤ} (core : Value (base F k) n) : Value (D.retained F k) n := by
  let B := lift D.height U
  have low : Below D.height B := by rintro _ ⟨_,_,rfl⟩; exact le_rfl
  have b := lifted p D.height
  have col := Extension.preserve b low
  have sub : B ⊆ base F k := by
    rintro _ ⟨u,h,rfl⟩
    exact ⟨from_lid F t a (by rw [eq]; exact ⟨_,h,rfl⟩) le_rfl (by linarith),show D.height ≤ D.height from le_rfl⟩
  have inter : base F k ∩ pad D.height B = B := by
    refine Subset.antisymm ?_ (subset_inter sub (into low))
    rintro x ⟨⟨_,l⟩,_,g⟩
    rwa [fixed l] at g
  have whole : D.retained F k = base F k ∪ pad D.height B := by
    ext x
    constructor
    · intro m
      rcases le_or_gt (PL.up x) D.height with l|l
      · exact .inl ⟨m,l⟩
      have e := to_lid F t a m l
      rw [eq] at e
      obtain ⟨v,y,z⟩ := e
      have u : v = xy x := congrArg xy z
      refine .inr ⟨(D.limits _ (D.contained F k m)).2,v,y,?_⟩
      rw [flatten,min_eq_right l.le,u]
    · rintro (h|⟨hi,y⟩)
      · exact h.1
      rcases le_or_gt (PL.up x) D.height with l|l
      · rw [fixed l] at y
        exact (sub y).1
      rw [flatten,min_eq_right l.le] at y
      obtain ⟨v,h,z⟩ := y
      have u : v = xy x := congrArg xy z
      exact from_lid F t a (by rw [eq]; exact ⟨v,h,by rw [u]⟩) l.le hi
  have z : Sweep.Measure 3 (Sweep.char (base F k ∩ pad D.height B)) (Sweep.euler B) := by
    rw [inter]
    exact b.count
  rw [whole]
  have v : Value (pad D.height B) (Sweep.euler B) := ⟨col.1,col.2 ▸ col.1.count⟩
  simpa using core.join v z

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic
