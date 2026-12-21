/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.GeometricIntegral

/-! In any supported view the retained trace is a polygonal set.
The proof allows the perspective map to change speeds on each edge. -/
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

def lift (z : ℝ) (U : Set PL.Plane) := (fun u => atLevel u z) '' U

theorem lifted {U : Set PL.Plane} (p : PL.Polygonal U) (z : ℝ) :
    Sweep.Covered (lift z U) := by
  have h : lift z U = PL.axis z 0 '' PL.liftSet atLevel U := by
    ext x
    constructor
    · rintro ⟨u,m,rfl⟩
      exact ⟨_,⟨u,m,0,⟨le_rfl,zero_le_one⟩,rfl⟩,by simp [PL.axis,xy,atLevel]⟩
    · rintro ⟨_,⟨u,m,t,_,rfl⟩,rfl⟩
      exact ⟨_,m,by simp [PL.axis,xy,atLevel]⟩
  rw [h]
  exact Sweep.covered ((PL.prism p).axis_image z 0)

variable (P : Supported w b e) (V : View w)
include P

theorem stroke_data {i : ℕ} (h : i ∈ edges w) :
    PL.Polygonal (stroke V i) ∧ IsCompact (stroke V i) ∧
      stroke V i ⊆ closure {u | rim V i u} := by
  obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil e.terms (show e.terms ≠ [] by
    intro h
    have m := (Bool.and_eq_true_iff.mp P.valid).1
    simp [h] at m)
  let H := (P.alignment ⟨u,hu⟩).common
  let L := line (endpoints w i)
  have pos (x : XYZ) (hx : x ∈ dilate 64 L) : 0 < V.gap x := by
    have m : x ∈ dilate 64 (drawing w) :=
      image_mono (show L ⊆ drawing w from fun _ v => ⟨i,h,v⟩) hx
    rw [← H.boundary false] at m
    exact V.positive m.2 le_rfl
  have cont : ContinuousOn (draw V) L := by
    rw [continuousOn_iff_continuous_domRestrict]
    have g := V.cont (f := fun x : L => (64:ℝ) • x.val) (by fun_prop)
      (fun x => pos _ ⟨_,x.property,rfl⟩)
    exact g.fst.prodMk g.snd.fst
  have f : IsCompact L ∧ IsPreconnected L :=
    ⟨isCompact_Icc.image (by unfold mix; fun_prop),
      isPreconnected_Icc.image _ (by unfold mix; fun_prop)⟩
  refine ⟨?_,f.1.image_of_continuousOn cont,?_⟩
  · have eq : stroke V i = (xy ∘ V.project) '' dilate 64 L := by
      rw [dilate,image_image]
      rfl
    rw [eq]
    unfold L at pos ⊢
    rw [View.single] at pos ⊢
    exact V.polygon pos
  apply dense_except (f.2.image _ cont)
  · obtain ⟨y,m⟩ := (rim_of_support V P).2.1 i h
    refine ⟨_,?_,m⟩
    obtain ⟨z,t,_,rfl⟩ := m
    exact ⟨z,t,rfl⟩
  · refine ((knots w).finite_toSet.image (fun v => draw V (point v))).subset ?_
    rintro _ ⟨⟨z,t,rfl⟩,n⟩
    by_cases l : ∃ v ∈ knots w, z = point v
    · obtain ⟨v,r,rfl⟩ := l
      exact ⟨v,r,rfl⟩
    exact (n ⟨z,t,l,rfl⟩).elim

theorem section_data (c : Paint) (k : ℕ) :
    PL.Polygonal (FilmCount.retained V c k) ∧ IsCompact (FilmCount.retained V c k) := by
  let I := {d | d ∈ edges w ∧ hue c d ≠ k}
  have f := (edges w).finite_toSet.subset (show I ⊆ _ from fun _ h => h.1)
  have eq : FilmCount.retained V c k = ⋃ d ∈ I, stroke V d := by
    ext; simp [I,FilmCount.retained,and_assoc]
  rw [eq]
  refine ⟨?_,f.isCompact_biUnion fun d p => (stroke_data P V p.1).2.1⟩
  have poly (J : Set ℕ) (fin : J.Finite) (sub : J ⊆ I) :
      PL.Polygonal (⋃ d ∈ J, stroke V d) := by
    induction J,fin using Set.Finite.induction_on with
    | empty => simp; exact .empty
    | insert _ _ ih =>
      rw [biUnion_insert]
      exact .join (stroke_data P V (sub (mem_insert _ _)).1).1
        (ih fun _ m => sub (mem_insert_of_mem _ m))
  exact poly I f subset_rfl

theorem lid_trace (T : Body V) :
    closure (T.traceSet c k) = T.lid '' FilmCount.retained V c k := by
  have g : Continuous T.lid := by unfold Body.lid atLevel; fun_prop
  apply Subset.antisymm
  · refine closure_minimal ?_ (((section_data P V c k).2).image g).isClosed
    rintro _ ⟨u,d,h,⟨z,m,_,rfl⟩,n,rfl⟩
    exact ⟨_,⟨d,h,n,_,m,rfl⟩,rfl⟩
  · rintro _ ⟨u,⟨d,h,n,y⟩,rfl⟩
    have f : MapsTo T.lid {v | rim V d v} (T.traceSet c k) :=
      fun v p => ⟨v,d,h,p,n,rfl⟩
    exact f.closure g ((stroke_data P V h).2.2 y)

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic
