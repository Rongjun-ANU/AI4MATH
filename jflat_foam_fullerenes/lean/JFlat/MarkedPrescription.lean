/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.MarkedPrescriptionTrace
import JFlat.ShellLower

/-! The prescription for a registered view uses its own label on
each straight edge. The corresponding flag points are the projected
vertices of the same web. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary
noncomputable section
open Set Unbounded.Shell Unbounded.Shell.Joint
open Rotation
open scoped Classical
variable {w : Web} {b : Bool} {s : ℤ} {r : Spherical.Ring} {V : View w} {e i : ℕ} {x : PL.Plane}

def prescription (V : View w) : Prescribed.Diagram :=
  (edges w).map fun e => (e, stroke V e)

def vertexSet (V : View w) : Set PL.Plane :=
  site V '' Set.Iio w.length

theorem prescription_view (V : View w) :
    Prescribed.view (prescription V) Unbounded.Shell.all = V.diagram := by
  ext u
  rw [whole]
  constructor
  · rintro ⟨t,m,_,v⟩
    obtain ⟨e,h,rfl⟩ := List.mem_map.mp m
    exact ⟨e,h,v⟩
  · rintro ⟨e,h,v⟩
    exact ⟨_,List.mem_map.mpr ⟨e,h,rfl⟩,trivial,v⟩

theorem prescription_mem (V : View w) (e : ℕ) (x : PL.Plane) :
    x ∈ Prescribed.traceEdge (prescription V) e ↔ e ∈ edges w ∧ x ∈ stroke V e := by
  constructor
  · rintro ⟨t,m,h,v⟩
    obtain ⟨i,q,rfl⟩ := List.mem_map.mp m
    change i = e at h
    exact h ▸ (show i ∈ edges w ∧ x ∈ stroke V i from ⟨q,v⟩)
  · rintro ⟨h,v⟩
    exact ⟨_,List.mem_map.mpr ⟨e,h,rfl⟩,rfl,v⟩

theorem prescription_edge (V : View w) (he : e ∈ edges w) :
    Prescribed.traceEdge (prescription V) e = stroke V e := by
  ext x
  exact (prescription_mem V e x).trans (and_iff_right he)

namespace Separated

theorem rim_iff (h : Separated V) (d : Drawing V s r) (he : e ∈ edges w) :
    x ∈ Prescribed.traceEdge (prescription V) e ∧ x ∉ vertexSet V ↔ rim V e x := by
  rw [prescription_edge V he]
  constructor
  · rintro ⟨⟨z,m,rfl⟩,n⟩
    refine ⟨z,m,?_,rfl⟩
    rintro ⟨v,p,rfl⟩
    obtain ⟨i,l,g⟩ := Cellular.Intrinsic.vertex_site d p
    exact n ⟨i,l,g.symm⟩
  · intro u
    refine ⟨?_,?_⟩
    · obtain ⟨z,m,_,p⟩ := u
      exact ⟨z,m,p⟩
    · rintro ⟨i,l,rfl⟩
      exact h.off i l e he u

theorem at_vertex (h : Separated V) (d : Drawing V s r) (hi : i < w.length) (e : ℕ) :
    site V i ∈ Prescribed.traceEdge (prescription V) e ↔ e ∈ labels w[i]! := by
  rw [prescription_mem]
  refine ⟨fun m => h.incidence i hi e m.1 m.2,?_⟩
  intro m
  obtain ⟨q,_,t⟩ := d.star i hi e m
  exact ⟨q,by rw [t]; exact left_mem⟩

theorem segment_interval (x y : PL.Plane) : segment x y = PL.interval x (y-x) := by
  have eq (t : ℝ) : blend x y t = PL.line x (y-x) t := by
    ext <;> simp [blend,PL.line] <;> ring
  ext u
  simp only [segment,PL.interval,mem_ofPred_eq,PL.unit,and_assoc,eq]

theorem arc (h : Separated V) (d : Drawing V s r) (he : e ∈ edges w) :
    ∃ u ∈ vertexSet V, ∃ v ∈ vertexSet V,
      Prescribed.Arc u v (Prescribed.traceEdge (prescription V) e) ∧
      ∀ z ∈ Prescribed.traceEdge (prescription V) e, z ∈ vertexSet V → z = u ∨ z = v := by
  obtain ⟨q,m⟩ := d.edges_drawn e he
  have l := q.2.2.1
  have t := q.2.2.2.1
  refine ⟨_,⟨_,l,rfl⟩,_,⟨_,t,rfl⟩,?_,?_⟩
  · rw [prescription_edge V he,m,segment_interval]
    exact .line fun a => q.2.1 (h.points _ l _ t a)
  · rintro _ z ⟨i,b,rfl⟩
    have f := (d.star i b e ((h.at_vertex d b _).mp z)).2.1
    rcases f.1 with u|u
    · rw [u]
      exact .inl rfl
    rw [u]
    exact .inr rfl

theorem plane (h : Separated V) (d : Drawing V s r) :
    Prescribed.PlaneDrawing (prescription V) w (vertexSet V) := by
  refine ⟨?_,(Set.finite_Iio w.length).image _,?_,?_,?_,fun _ => h.arc d,?_⟩
  · intro t m
    obtain ⟨e,q,rfl⟩ := List.mem_map.mp m
    change PL.Polygonal (stroke V e)
    rw [(d.edges_drawn e q).2,segment_interval]
    exact .segment _ _
  · intro t m
    obtain ⟨e,q,rfl⟩ := List.mem_map.mp m
    exact q
  · rintro _ ⟨i,l,rfl⟩
    refine ⟨w[i]!,?_,h.at_vertex d l⟩
    rw [getElem!_pos w i l]
    exact List.getElem_mem l
  · rintro i j ne z ⟨u,v⟩
    by_contra n
    have a := ((prescription_mem V i z).mp u).1
    have b := ((prescription_mem V j z).mp v).1
    exact ne (h.unique i a j b z ((h.rim_iff d a).mp ⟨u,n⟩) ((h.rim_iff d b).mp ⟨v,n⟩))
  · have lift : ∀ u ∈ w.flatMap flags, ∃ j < w.length, u ∈ flags w[j]! := by
      intro u q
      obtain ⟨v,m,t⟩ := List.mem_flatMap.mp q
      obtain ⟨j,l,rfl⟩ := List.mem_iff_getElem.mp m
      exact ⟨j,l,by rw [getElem!_pos w j l]; exact t⟩
    choose! idx ok loc using lift
    refine ⟨fun u => site V (idx u),?_⟩
    intro u a
    refine ⟨⟨_,ok u a,rfl⟩,fun i p => (h.at_vertex d (ok u a) _).mpr
      ((Splice.labels_at (loc u a) i).mpr p),?_⟩
    intro v g n eq
    have same := h.points _ (ok u a) _ (ok v g) eq
    exact n ((Splice.cyclic_iff (loc u a)).mpr (by rw [same]; exact loc v g))

end Separated

theorem prescription_rim (h : (w,b) ∈ Disk.marked) (d : Drawing V s r) (he : e ∈ edges w) :
    x ∈ Prescribed.traceEdge (prescription V) e ∧ x ∉ vertexSet V ↔ rim V e x :=
  (separated h d).rim_iff d he

theorem prescription_plane (h : (w,b) ∈ Disk.marked) (d : Drawing V s r) :
    Prescribed.PlaneDrawing (prescription V) w (vertexSet V) :=
  (separated h d).plane d

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary
