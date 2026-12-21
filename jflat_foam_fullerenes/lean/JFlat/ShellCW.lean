/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellStandard
import JFlat.PolyComplex

/-! One regular finite CW structure on the closed extension. Its
subcomplexes include the actual unit-slab foam, both singular graphs,
the prescribed upper web and the upper vertices. -/

namespace JFlat.Disk.Unbounded.Shell.Joint.Standard
noncomputable section
open Set Topology
open JFlat.PL (Space Plane atLevel xy)
open JFlat.Disk.Spherical.Fixed (Components atom transfer transfer_at)
open JFlat.Disk.Spherical.Fixed.Ordinary.Cellular
open Sweep
open JFlat.Disk.Unbounded.Shell.Boundary
open Prescribed (Plan view)
open scoped Classical
variable {S Z U F G V : Set Space} {P : Prescribed.Diagram} {W : Set Plane}
  {w : Web} {p : Path} {c : Paint} {b : Bool} {R : Sketch}

open JFlat.PL.Cuts

def lid (T : Set Plane) := (fun u => atLevel u 1) '' T

theorem lid_graph {T : Set Plane} (i : PL.Polygonal T) : Wires (lid T) := by
  induction i with
  | empty => rw [lid,image_empty]; exact .nil
  | join _ _ a b => rw [lid,image_union]; exact a.join b
  | segment u v =>
    have e (s : ℝ) : atLevel (PL.line u v s) 1 =
        PL.Cone.ray (atLevel u 1) (atLevel (PL.line u v 1) 1) s := by
      ext <;> simp [PL.line,atLevel,PL.Cone.ray] <;> ring
    refine .single ⟨atLevel u 1,atLevel (PL.line u v 1) 1,?_⟩
    ext x
    constructor
    · rintro ⟨_,⟨s,h,rfl⟩,rfl⟩
      exact ⟨s,h,(e s).symm⟩
    · rintro ⟨s,h,rfl⟩
      exact ⟨_,⟨s,h,rfl⟩,e s⟩

def CellularModel (P : Prescribed.Diagram) (W : Set Plane) (S Z F G : Set Space) :=
  ∃ C : CWComplex F, letI := C; Regular F ∧ Part F G 1 ∧ Part F S 2 ∧ Part F Z 1 ∧
    Part F (lid (view P all)) 1 ∧ Part F (lid W) 0

theorem Extension.cellular (e : Extension P W S Z U F G) (a : Plan P) (f : W.Finite) :
    CellularModel P W S Z F G := by
  have t := lid_graph a.whole
  have v : (lid W).Finite := f.image _
  obtain ⟨A,i⟩ := cut_pages e.full
  obtain ⟨B,j⟩ := cut_wires e.graph
  obtain ⟨C,k⟩ := cut_pages e.shape
  obtain ⟨D,l⟩ := cut_wires e.axes
  obtain ⟨E,m⟩ := cut_wires t
  obtain ⟨J,n⟩ := cut_points v
  let H := A ∪ B ∪ C ∪ D ∪ E ∪ J
  have d : Layout H F := ⟨e.compact,i.finer (by intro r b; simp [H,b])⟩
  refine ⟨d.complex,d.regular,d.part e.singular (PL.Cone.uniform e.graph.poly 0).1.isClosed
    (j.finer ?_),d.part ?_ (PL.Cone.uniform e.shape 0).1.isClosed (k.finer ?_),
    d.part ?_ (PL.Cone.uniform e.axes.poly 0).1.isClosed (l.finer ?_),
    d.part ?_ (PL.Cone.uniform t.poly 0).1.isClosed (m.finer ?_),
    d.part ?_ v.isClosed (n.finer ?_)⟩
  · intro r b; simp [H,b]
  · rw [← e.body]; exact inter_subset_left
  · intro r b; simp [H,b]
  · rw [← e.cut]; exact inter_subset_left.trans e.singular
  · intro r b; simp [H,b]
  · rintro _ ⟨u,h,rfl⟩
    exact (e.upper _ (by norm_num [PL.up,atLevel])).mpr h
  · intro r b; simp [H,b]
  · rintro _ ⟨u,h,rfl⟩
    exact e.singular ((e.ends _ (by norm_num [PL.up,atLevel])).mpr h)
  · intro r b; simp [H,b]

def RealizesCW (P : Prescribed.Diagram) (w : Web) (p : Path) (W : Set Plane) :=
  ∃ S Z U F G, Extension P W S Z U F G ∧ CellularModel P W S Z F G ∧ Evaluation P w p S Z U

theorem Realizes.cellular (h : Realizes P w p W) (a : Plan P) (f : W.Finite) :
    RealizesCW P w p W := by
  obtain ⟨S,Z,U,F,G,d,k⟩ := h
  exact ⟨S,Z,U,F,G,d,d.cellular a f,k⟩

theorem prescribed_cw (a : Plan P) :
    ∃ k, Prescribed.Positioned k P (Prescribed.raise k P) ∧ Curves (Prescribed.raise k P) ∧
    ∀ w b p R V, Prescribed.Matches k P R → Framed w b p R V →
      RealizesCW P w p (Prescribed.large k '' Prescribed.lens.diagram V) := by
  obtain ⟨k,i,j,h⟩ := prescribed a
  refine ⟨k,i,j,?_⟩
  intro w b p R V m t
  have f : V.Finite := by
    cases t with
    | fill _ _ _ _ d _ _ _ => exact d.finite
    | add _ _ _ _ d _ _ _ => exact d.finite
  exact (h _ _ _ _ _ m t).cellular a (((f.image _).image _).image _)

end
end JFlat.Disk.Unbounded.Shell.Joint.Standard
