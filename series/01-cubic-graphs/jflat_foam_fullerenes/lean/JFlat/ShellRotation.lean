/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellCharts

namespace JFlat.Disk.Unbounded.Shell
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {x y : Space}
open Exhaust Cells
variable {c : Paint} {k : ℕ} {z : Patch}
variable {a b c₀ d e f g h n : ℕ} {R : Sketch}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}
open Spherical.Fixed
variable {A : Tape} {j : ℕ}
variable {Z : Set Space}

open Roots
variable {B C V W M : Set Space} {r t : ℝ} {P G : Sketch} {J K : Ink}
variable {N : Tape} {l : List ℕ}
variable {D E F X Y H : Set Space}
variable {O : Set Space}
namespace Rotation
variable {u u₀ u₁ : Vertex} {K₀ L₀ : Web}

/-- An arrival is specified by a cyclic ordering starting with
the incoming label. The exit is the predecessor of that label.
Equal triples are counted with multiplicity. -/
def flags (u : Vertex) := [u,turn u,turn (turn u)]
def arrivals (w : Web) (i : ℕ) := (w.flatMap flags).filter (fun t => t.1 == i)
def cross (w : Web) (u : Vertex) :=
  (arrivals w u.2.2).erase (turn (turn u))
def next (w : Web) (u : Vertex) : Option Vertex :=
  match cross w u with
  | [t] => some t
  | _ => none

theorem turn_flags (u : Vertex) : (flags (turn u)).Perm (flags u) := by
  exact List.perm_append_comm (l₁:=[turn u,turn (turn u)]) (l₂:=[u])

theorem same_flags (u : Occurrences K₀ L₀) : (K₀.flatMap flags).Perm (L₀.flatMap flags) := by
  induction u with
  | empty => exact .refl _
  | @next x y xs ys e _ ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    refine List.Perm.append ?_ ih
    rcases e with rfl|rfl|rfl
    · exact .refl _
    · exact turn_flags _
    · exact (turn_flags _).trans (turn_flags _)

theorem no_flags {i : ℕ} (m : ∀ u ∈ w, i ∉ labels u) : arrivals w i = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro u h
  obtain ⟨b,g⟩ := List.mem_filter.mp h
  obtain ⟨y,k,t⟩ := List.mem_flatMap.mp b
  apply m y k
  simp [flags] at t
  rcases t with rfl|rfl|rfl <;> simp [turn,labels] at g ⊢ <;> grind

theorem rim_flags {i : ℕ} (s : Step w z v l) (h : i ∈ z.r) :
    (arrivals w i).Perm (arrivals (corners z) i) := by
  obtain ⟨c,k,r,u,o,t,y,_⟩ := s.cut
  have j : arrivals r i = [] := no_flags (fun _ n a => y _ n _ a h)
  have p : (w.flatMap flags).Perm ((c ++ r).flatMap flags) := by
    apply (o.flatMap (f:=flags) (g:=flags) (fun _ _ => .refl _)).trans
    rw [List.flatMap_append,List.flatMap_append]
    exact (same_flags t).symm.append_right _
  have e : arrivals (c ++ r) i = arrivals (corners z) i := by
    rw [corners,u,Option.getD_some]
    simp only [arrivals,List.flatMap_append,List.filter_append] at j ⊢
    rw [j,List.append_nil]
  rw [← e]
  exact p.filter _

theorem follow (s : Step w z v l) (b : u.2.2 ∈ z.r)
    (k : (arrivals (corners z) u.2.2).Perm [turn (turn u),u₁]) :
    next w u = some u₁ := by
  have e := ((rim_flags s b).trans k).erase (turn (turn u))
  rw [List.erase_cons_head,List.perm_singleton] at e
  rw [next,show cross w u = [u₁] from e]

def consecutive (q : Web) := q.zip (q.tail ++ q.take 1)

def Circuit (w q : Web) :=
  q ≠ [] ∧ (q.map (fun u => u.2.2)).Nodup ∧
    (∀ u ∈ q, ∀ v ∈ q, v ∈ flags u → u = v) ∧
    ∀ j ∈ consecutive q, next w j.1 = some j.2

theorem corners_list (s : Step w z v l) (h : z.r.length ≠ 1) :
    (corners z).map (fun u => u.2.2) = z.r ∧
    (corners z).map (fun u => u.2.1) = z.x ∧ corners z ≠ [] := by
  obtain ⟨vs,_,_,k,_⟩ := s.cut
  rw [corners,k,Option.getD_some]
  unfold sectors at k
  split at k <;> simp_all <;> subst vs <;> simp

theorem distinct_vertices (s : Step w z v l) (h : z.r.length ≠ 1) (a : u ∈ corners z)
    (b : u₁ ∈ corners z) (k : u₁ ∈ flags u) : u = u₁ := by
  obtain ⟨g,r,p⟩ := (corner_labels a).resolve_right h
  have t := s.apart _ ((corner_labels b).resolve_right h).2.2
  simp [flags] at k
  rcases k with rfl|rfl|rfl
  · rfl
  · exact (t r).elim
  · exact (t g).elim

end Rotation
end
end JFlat.Disk.Unbounded.Shell

namespace JFlat.Disk.Unbounded.Shell
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {x y : Space}
open Exhaust Cells
variable {c : Paint} {k : ℕ} {z : Patch}
variable {a b c₀ d e f g h n : ℕ} {R : Sketch}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}
open Spherical.Fixed
variable {A : Tape} {j : ℕ}
variable {Z : Set Space}

open Roots
variable {B C V W M : Set Space} {r t : ℝ} {P G : Sketch} {J K : Ink}
variable {N : Tape} {l : List ℕ}
variable {D E F X Y H : Set Space}
variable {O : Set Space}
namespace Rotation
variable {u u₀ u₁ : Vertex} {K₀ L₀ : Web}

theorem trace_port (s : Step w z v l) (h : z.r.length ≠ 1)
    (j : Vertex × Vertex) (m : j ∈ consecutive (corners z)) :
    j.1.2.2 ∈ z.r ∧ (arrivals (corners z) j.1.2.2).Perm [turn (turn j.1),j.2] := by
  obtain ⟨vs,_,_,k,_⟩ := s.cut
  have a := s.apart
  have b := s.rim
  rw [corners,k,Option.getD_some] at m ⊢
  clear s
  unfold sectors at k
  split at k <;> simp_all only [List.length_cons,List.length_nil,Nat.reduceAdd,ne_eq,
    not_true_eq_false,reduceCtorEq,Option.some.injEq]
  all_goals
    subst vs
    simp [consecutive] at m
    simp at a b
    repeat' rcases m with m|m
  all_goals
    simp_all [arrivals,flags,turn,List.filter_cons]
  all_goals
    first | exact List.Perm.swap .. | grind

theorem face_circuit (s : Step w z v l) (h : z.r.length ≠ 1) :
    Circuit w (corners z) := by
  obtain ⟨a,_,e⟩ := corners_list s h
  refine ⟨e,a.symm ▸ s.rim,fun _ i _ j k => distinct_vertices s h i j k,?_⟩
  intro j m
  obtain ⟨k,q⟩ := trace_port s h j m
  exact follow s k q

end Rotation
end
end JFlat.Disk.Unbounded.Shell

namespace JFlat.Disk.Unbounded.Shell
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {x y : Space}
open Exhaust Cells
variable {c : Paint} {k : ℕ} {z : Patch}
variable {a b c₀ d e f g h n : ℕ} {R : Sketch}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}
open Spherical.Fixed
variable {A : Tape} {j : ℕ}
variable {Z : Set Space}

open Roots
variable {B C V W M : Set Space} {r t : ℝ} {P G : Sketch} {J K : Ink}
variable {N : Tape} {l : List ℕ}
variable {D E F X Y H : Set Space}
variable {O : Set Space}
namespace Rotation
variable {u u₀ u₁ : Vertex} {K₀ L₀ : Web}

def Travels (w : Web) := Relation.ReflTransGen (fun u v => next w u = some v)

theorem Circuit.step (k : Circuit w K₀) {i : ℕ} (h : i < K₀.length) :
    ∃ v ∈ K₀, next w K₀[i] = some v ∧
      ∀ g : i+1 < K₀.length, v = K₀[i+1] := by
  have a : i < (K₀.tail ++ K₀.take 1).length := by
    rw [List.length_append,List.length_tail,List.length_take]
    omega
  have b : i < (consecutive K₀).length := by rw [consecutive,List.length_zip]; omega
  have q := k.2.2.2 _ (List.getElem_mem b)
  simp only [consecutive,List.getElem_zip] at q
  refine ⟨_,?_,q,?_⟩
  · rcases List.mem_append.mp (List.getElem_mem a) with l|l
    · exact List.mem_of_mem_tail l
    · exact List.mem_of_mem_take l
  · intro g
    rw [List.getElem_append_left (by rw [List.length_tail]; omega),List.getElem_tail]

theorem Circuit.orbit (k : Circuit w K₀) (u : Vertex) (m : K₀[0]? = some u) :
    ∀ v, Travels w u v ↔ v ∈ K₀ := by
  intro v
  have b := List.getElem?_eq_some_iff.mp m
  constructor
  · intro i
    induction i with
    | refl => exact List.mem_iff_getElem.mpr ⟨0,b⟩
    | @tail v j _ a ih =>
      obtain ⟨i,h,rfl⟩ := List.mem_iff_getElem.mp ih
      obtain ⟨x,n,l,_⟩ := k.step h
      exact (Option.some.inj (l.symm.trans a)) ▸ n
  · intro i
    obtain ⟨j,h,rfl⟩ := List.mem_iff_getElem.mp i
    clear i
    induction j with
    | zero => rw [b.choose_spec]; exact .refl
    | succ j ih =>
      have z : j < K₀.length := by omega
      obtain ⟨y,_,v,f⟩ := k.step z
      exact (ih z).tail (v.trans (congrArg some (f h)))

theorem Circuit.first (k : Circuit w K₀) : ∃ u : Vertex, K₀[0]? = some u := by
  cases K₀ with
  | nil => exact (k.1 rfl).elim
  | cons u _ => exact ⟨u,rfl⟩

end Rotation
end
end JFlat.Disk.Unbounded.Shell

namespace JFlat.Disk.Unbounded.Shell
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {x y : Space}
open Exhaust Cells
variable {c : Paint} {k : ℕ} {z : Patch}
variable {a b c₀ d e f g h n : ℕ} {R : Sketch}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}
open Spherical.Fixed
variable {A : Tape} {j : ℕ}
variable {Z : Set Space}

open Roots
variable {B C V W M : Set Space} {r t : ℝ} {P G : Sketch} {J K : Ink}
variable {N : Tape} {l : List ℕ}
variable {D E F X Y H : Set Space}
variable {O : Set Space}
namespace Rotation
variable {u u₀ u₁ : Vertex} {K₀ L₀ : Web}

theorem occurs (s : Step w z v l) (m : u ∈ corners z) : u ∈ w.flatMap flags := by
  obtain ⟨c,k,r,h,d,o,_⟩ := s.cut
  rw [corners,h,Option.getD_some] at m
  have a := (same_flags o).mem_iff.mp (show u ∈ c.flatMap flags from
    List.mem_flatMap.mpr ⟨_,m,List.mem_cons_self ..⟩)
  apply (d.flatMap (f:=flags) (g:=flags) (fun _ _ => .refl _)).mem_iff.mpr
  rw [List.flatMap_append]
  exact List.mem_append_left _ a

/-- Data of a face of an embedded labelled rotation. The incidence
rules concern the orbit of a single dart. No reduction is chosen. -/
structure Side (w : Web) (R : Sketch) (V : Set Space) (u : Vertex) (x : Space) : Prop where
  near : ∀ v, Travels w u v → edge R v.2.2 ⊆ closure (openFace R x)
  boundary : ∀ y ∈ closure (openFace R x), ∀ i, y ∈ edge R i →
    ∃ v, Travels w u v ∧ (y ∉ V ∧ i = v.2.2 ∨ ∀ j, y ∈ edge R j ↔ j ∈ labels v)

/-- Only simple face orbits require a shellable closed region. This
avoids assuming that the closure of every face of a web is a disk. -/
structure Atlas (w : Web) (R : Sketch) (V : Set Space) : Prop extends Drawing w R V where
  loopless : Unlooped w
  sides : ∀ u ∈ w.flatMap flags, ∃ x, Side w R V u x ∧
    ∀ q, Circuit w q → q[0]? = some u → FlatPanel (closure (openFace R x))

theorem Atlas.find (b : Atlas w R V) (s : Step w z v l) (h : z.r.length ≠ 1) :
    ∃ x, EmptySector R V z x := by
  have c := face_circuit s h
  obtain ⟨u,m⟩ := c.first
  have p := c.orbit u m
  obtain ⟨x,f,d⟩ := b.sides u (occurs s ((p u).mp .refl))
  have e := (corners_list s h).1
  refine ⟨x,d _ c m,?_,?_⟩
  · intro i k
    rw [← e] at k
    obtain ⟨v,j,rfl⟩ := List.mem_map.mp k
    exact f.near v ((p v).mpr j)
  · intro y t i k
    obtain ⟨v,g,j⟩ := f.boundary _ t _ k
    rcases j with ⟨o,rfl⟩|j
    · rw [← e]
      exact .inl ⟨o,List.mem_map.mpr ⟨_,(p _).mp g,rfl⟩⟩
    · exact .inr ⟨_,(p _).mp g,j⟩

theorem Atlas.polygon (b : Atlas w R V) (s : Step w z v l) (h : z.r.length ≠ 1) :
    ∃ Q, Window w R V z Q ∧ Mosaic w R z Q V (Joint.ridges R V z) ∅ := by
  obtain ⟨x,k⟩ := b.find s h
  exact ⟨_,.polygon h k,Joint.local_cut (.polygon h k) s b.toDrawing⟩

end Rotation
end
end JFlat.Disk.Unbounded.Shell
