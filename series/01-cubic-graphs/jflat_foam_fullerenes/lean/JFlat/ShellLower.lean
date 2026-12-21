/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellSurvive

/-! Transport of the trivalent flags and embedded lower drawing.
No choice of a face disk or of coordinates is needed for this step. -/

namespace JFlat.Disk.Unbounded.Shell.Joint.Splice
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open Exhaust Cells
open Terminal (Strand Ends)
open scoped Classical
variable {w v r : Web} {z : Patch} {R : Sketch} {D V W S T : Set Space}
  {x y u : Space} {i j k : ℕ} {l : List ℕ}

open Rotation
variable {a b c t : Vertex} {P : Prescribed.Diagram} {U : Set PL.Plane} {h : ℝ}


theorem flags_same (m : b ∈ flags a) : flags b = flags a ∨
    (flags b).Perm (flags a) := by
  simp only [flags,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · exact .inl rfl
  · exact .inr (turn_flags _)
  · exact .inr ((turn_flags _).trans (turn_flags _))

theorem cyclic_iff (m : b ∈ flags a) : t ∈ flags b ↔ t ∈ flags a := by
  rcases flags_same m with h|h
  · rw [h]
  · exact h.mem_iff

theorem hub_origin (s : Step w z v l) (e : b ∈ hub z)
    (n : (labels (recolor z b)).Nodup) :
    ∃ a ∈ corners z, Keeps z a b := by
  rcases z with ⟨r,u,t⟩
  unfold hub at e
  dsimp only at e
  split at e
  · rename_i e₁ e₂ e₃ a₁ a₂ a₃
    have eq := List.mem_singleton.mp e
    subst b
    exact ⟨(e₁,a₂,e₂),by simp [corners,sectors],triangle_hub s n⟩
  · contradiction

def Source (z : Patch) (r : Web) (a b : Vertex) :=
  (a ∈ r ∧ a = b) ∨ (a ∈ corners z ∧ b ∈ hub z)

theorem Source.mapped (u : Source z r a b) (m : CutList w z v r) : a ∈ w.flatMap flags := by
  apply m.top.mem_iff.mpr
  exact flagged (List.mem_append.mpr (u.elim (fun f => .inr f.1) (fun f => .inl f.1)))

theorem Source.no_cross (h : z.r.length ≠ 1) (m : CutList w z v r)
    (e : a ∈ r) (f : b ∈ corners z) (c : b ∈ flags a) : False :=
  m.away a e b.1 ((labels_at c _).mpr (by simp [labels]))
    ((corner_labels f).resolve_right h).1

theorem Source.same (u : Source z r a b) (o : Source z r c t)
    (h : z.r.length ≠ 1) (m : CutList w z v r) (e : c ∈ flags a) : t ∈ flags b := by
  rcases u with ⟨i,rfl⟩|⟨i,j⟩ <;> rcases o with ⟨g,rfl⟩|⟨g,k⟩
  · exact e
  · exact (Source.no_cross h m i g e).elim
  · exact (Source.no_cross h m g i ((cyclic_iff e).mpr (by simp [flags]))).elim
  · unfold hub at j
    split at j <;> simp_all [hub,flags]

theorem origin (s : Step w z v l) (h : z.r.length ≠ 1) (m : CutList w z v r)
    (q : Unlooped v) (e : t ∈ v.flatMap flags) :
    ∃ a b, Source z r a b ∧ Keeps z a b ∧ t ∈ flags (recolor z b) ∧ recolor z b ∈ v := by
  obtain ⟨o,u,p⟩ := List.mem_flatMap.mp e
  have i := u
  rw [m.lower] at i
  obtain ⟨b,f,rfl⟩ := List.mem_map.mp i
  rcases List.mem_append.mp f with j|j
  · exact ⟨b,b,.inl ⟨j,rfl⟩,keeps_outside m (polygon_data s h) q j,p,u⟩
  · obtain ⟨a,k,y⟩ := hub_origin s j (q _ u)
    exact ⟨a,b,.inr ⟨k,j⟩,y,p,u⟩

theorem locations (s : Step w z v l) (h : z.r.length ≠ 1)
    (d : Net w R V) (q : Unlooped v) (D : Set Space) :
    Located v (lower R z D) (vertices R V z D) := by
  obtain ⟨r,m⟩ := cut_list s
  obtain ⟨f,g,u⟩ := d.positions
  have a : ∀ t, ∃ a b, t ∈ v.flatMap flags →
      Source z r a b ∧ Keeps z a b ∧ t ∈ flags (recolor z b) ∧ recolor z b ∈ v := by
    intro t
    by_cases e : t ∈ v.flatMap flags
    · obtain ⟨a,b,k⟩ := origin s h m q e
      exact ⟨a,b,fun _ => k⟩
    · exact ⟨t,t,fun p => (e p).elim⟩
  choose A B F using a
  refine ⟨fun t => f (A t),?_,?_⟩
  · intro t e
    obtain ⟨o,p,i,b⟩ := F t e
    obtain ⟨y,l⟩ := g _ (o.mapped m)
    obtain ⟨x,n⟩ := remains d.toDrawing (polygon_data s h) l y p (q _ b) D
    exact ⟨x,flag_at i n⟩
  · intro t e c i eq
    obtain ⟨a,_,p,_⟩ := F t e
    obtain ⟨b,_,y,_⟩ := F c i
    have j := a.same b h m (u _ (a.mapped m) _ (b.mapped m) eq)
    exact (cyclic_iff p).mpr ((cyclic_iff (recolor_flag z j)).mp y)

theorem run (s : Step w z v l) (h : z.r.length ≠ 1) (d : Net w R V)
    (q : Unlooped v) (D : Set Space) (m : i ∈ edges v) :
    ∃ x ∈ vertices R V z D, ∃ y ∈ vertices R V z D,
      Ends (vertices R V z D) (lower R z D) i x y ∧ CellTree (edge (lower R z D) i) := by
  obtain ⟨f,g,_⟩ := locations s h d q D
  obtain ⟨a,b,u⟩ := edge_iff.mp m
  obtain ⟨e,t⟩ := g _ (flagged b)
  have p := (t i).mpr u
  have y := pieces (polygon_data s h) d.toDrawing D i
  rw [y] at p
  obtain ⟨z',k,c,r,j⟩ := (cables s h d q D i).join e p
  refine ⟨_,e,_,k,?_⟩
  rw [Ends,y]
  exact ⟨⟨r,j⟩,c⟩

theorem curves (p : PolygonData z) (d : Drawing w R V) (D : Set Space) :
    Curves (lower R z D) := by
  rw [lower,p.board]
  apply Curves.push
  intro i h
  rcases List.mem_append.mp h with u|u
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp u
    exact d.curves.arc _
  · exact d.curves.outside _ _ u

theorem uses (s : Step w z v []) (h : z.r.length ≠ 1) (d : Drawing w R V)
    (D : Set Space) : Uses v (lower R z D) := by
  have t := polygon_data s h
  rw [lower,t.board]
  intro i m
  obtain ⟨a,e,rfl⟩ := List.mem_map.mp m
  have q : a.1 ∈ edges w ∧ a.1 ∉ z.r := by
    rcases List.mem_append.mp e with u|u
    · obtain ⟨j,g,rfl⟩ := List.mem_map.mp u
      have k := (t.rim j g).2
      exact ⟨s.labels.1 (List.mem_append_right _ k),s.apart _ k⟩
    · obtain ⟨j,k⟩ := List.mem_filter.mp u
      exact ⟨d.uses _ j,of_decide_eq_true k⟩
  simpa using (s.survivors _).mpr ⟨_,q.1,q.2,rfl⟩

/-- All lower arcs and incidences are produced from the old drawing.
The choice of horizontal panel does not affect this conclusion. -/
theorem reduce (s : Step w z v []) (h : z.r.length ≠ 1)
    (d : Net w R V) (q : Unlooped v) (D : Set Space) :
    Net v (lower R z D) (vertices R V z D) := by
  refine ⟨⟨curves (polygon_data s h) d.toDrawing D,uses s h d.toDrawing D,
    d.finite.subset (fun _ a => a.1),fun _ => vertex_labels s h d q,
    ?_,fun _ _ => lower_simple s h d D,?_⟩,locations s h d q D,?_⟩
  · intro i e
    obtain ⟨_,a,_,b,⟨t,u⟩,_⟩ := run s h d q D e
    exact Prescribed.trace_interval t a b u
  · intro i e
    obtain ⟨_,_,_,_,_,t⟩ := run s h d q D e
    exact t
  · intro i e
    obtain ⟨x,a,y,b,t,_⟩ := run s h d q D e
    exact ⟨x,a,y,b,t⟩

end
end JFlat.Disk.Unbounded.Shell.Joint.Splice
