/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellPLCut
import JFlat.ShellRibbon

/-! The board of a split edge on a PL disk. The six local cases
follow from intersections of the old graph with the disk and its boundary. -/

namespace JFlat.Disk.Unbounded.Shell.Joint.Splice
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.BallMap (size)
open PL.Cone (ray)
open Exhaust Cells
open scoped Classical

namespace Atlas
variable {S T D V M E : Set Space} {x y : Space}

variable {w v : Web} {z : Patch} {l : List ℕ} {R : Sketch} {P : Prescribed.Diagram}
  {U : Set PL.Plane} {h : ℝ} {Q : Board} {X Y : Set Space}

open Directions (Pair Single)
open Prescribed (put)

theorem ordinary (d : Prescribed.PlaneDrawing P w U) (m : Prescribed.Positioned h P R)
    (t : Net w R (put h '' U)) (p : x ∈ showAt all R) (n : x ∉ put h '' U) :
    Pair (showAt all R) x := by
  obtain ⟨i,_,a⟩ := seen_iff.mp p
  have e : coneAt (showAt all R) x = coneAt (edge R i) x := by
    apply eq_cones t.toDrawing
    intro j b
    have q : j = i := Classical.byContradiction fun k => n (t.simple _ _ k ⟨b,a⟩)
    exact iff_of_true trivial q
  unfold Pair
  rw [e]
  exact (Directions.split_edge d m a).2 n

theorem strip (r : Ports.Ribbon.Shape w R (put h '' U) z Q E D X Y)
    (d : Prescribed.PlaneDrawing P w U) (m : Prescribed.Positioned h P R)
    (t : Net w R (put h '' U)) (s : Step w z v l) (p : DiskLinks D (X ∪ Y)) :
    Ports.Strip Q (put h '' U) E := by
  let Z := showAt all R ∩ (Dᶜ ∪ Y)
  obtain ⟨panel,high,low,trace,contact,off,vertices,se,sx,sy⟩ := r.geometry t s
  obtain ⟨_,px,py⟩ := r.closed
  obtain ⟨xy,ex⟩ := r.points t s
  obtain ⟨pz,i,hi⟩ := r.remainder d m t s
  change PL.Polyhedral Z at pz
  have pe : PL.Polyhedral E := hi.symm ▸ (t.curves.arc i).1.poly
  have f : (Q.read all).panel = D := panel
  have a : (Q.read all).outer = showAt all R := high
  have b : (Q.read all).inner = Z ∪ Y := low
  have cut : showAt all R = Z ∪ (E ∪ X) := by
    rw [← trace]
    ext u
    simp only [Z,mem_union,mem_inter_iff,mem_compl_iff]
    tauto
  have touch : Z ∩ D ⊆ X ∩ Y := by
    rintro u ⟨⟨j,h⟩,k⟩
    have y := h.resolve_left (fun g => g k)
    exact ⟨contact ⟨j,y⟩,y⟩
  have bn : ((X ∪ Y) ∩ E).Finite := by
    refine (ex.subset (show (X ∪ Y) ∩ E ⊆ E ∩ X from ?_))
    exact fun _ j => ⟨j.2,j.1.resolve_right (disjoint_left.mp off j.2)⟩
  intro x w
  have u : x ∈ D := panel.subset w
  have vtx : x ∈ put h '' U ↔ x ∈ E ∧ x ∈ X :=
    ⟨fun k => vertices.subset ⟨u,k⟩,fun k => (vertices.symm.subset k).2⟩
  have outer : coneAt (Q.read all).outer x = coneAt Z x ∪ (coneAt E x ∪ coneAt X x) := by
    rw [a,cut,cone_union pz (.join pe px),cone_union pe px]
  have inner : coneAt (Q.read all).inner x = coneAt Z x ∪ coneAt Y x := by
    rw [b,cone_union pz py]
  have rim : coneAt (X ∪ Y) x = coneAt X x ∪ coneAt Y x := cone_union px py x
  have noneZ (k : x ∉ X ∩ Y) : coneAt Z x = ∅ :=
    absent pz (fun j => k (touch ⟨j,u⟩))
  by_cases e : x ∈ E
  · have y := disjoint_left.mp off e
    have zz := noneZ (fun k => y k.2)
    rw [zz,absent py y,union_empty] at inner
    rw [zz,empty_union] at outer
    have q := Directions.split_edge d m (hi.subset e)
    rw [← hi] at q
    by_cases j : x ∈ X
    · refine ⟨.endZip,p.tip u (.inl j) e se (q.1 (vtx.mpr ⟨e,j⟩)) bn ?_ inner f,?_⟩
      · rw [outer,rim,absent py y,union_empty,union_comm]
      simp [Site.kind,Site.star,e,vtx,j]
    have n : x ∉ X ∪ Y := fun k => k.elim j y
    have k : x ∉ put h '' U := fun t => j (vtx.mp t).2
    rw [absent px j,union_empty] at outer
    exact ⟨.coreZip,p.through u n se (q.2 k) outer inner f,by simp [Site.kind,Site.star,e,k]⟩
  have nv : x ∉ put h '' U := fun i => e (vtx.mp i).1
  rw [absent pe e,empty_union] at outer
  by_cases j : x ∈ X
  · by_cases k : x ∈ Y
    · have hit := (trace.symm.subset (.inr j)).2
      obtain ⟨l,g⟩ := r.split t s ⟨j,k⟩
      have reg : Pair (Q.read all).outer x := a.symm ▸ ordinary d m t hit nv
      refine ⟨.splice,splice (Z := Z) p u ⟨j,k⟩ xy sx px py ⟨hit,.inr k⟩
        ((t.curves.part all).2.mono inter_subset_left) (xy.subset touch)
        l g reg outer inner f,by simp [Site.kind,Site.star,e,nv]⟩
    have zz := noneZ (fun v => k v.2)
    rw [zz,absent py k,union_empty] at inner
    rw [zz,empty_union] at outer
    rw [absent py k,union_empty] at rim
    exact ⟨.upperCap,p.cap u (.inl j) (outer.trans rim.symm) inner f,
      by simp [Site.kind,Site.star,e,nv]⟩
  have zz := noneZ (fun v => j v.1)
  rw [zz,absent px j,union_empty] at outer
  rw [zz,empty_union] at inner
  rw [absent px j,empty_union] at rim
  by_cases k : x ∈ Y
  · exact ⟨.lowerCap,p.reversed u (.inr k) outer (inner.trans rim.symm) f,
      by simp [Site.kind,Site.star,e,nv]⟩
  rw [absent py k] at inner
  exact ⟨.sheet,p.interior u (fun v => v.elim j k) outer inner f,
    by simp [Site.kind,Site.star,e,nv]⟩

end Atlas
end
end JFlat.Disk.Unbounded.Shell.Joint.Splice
