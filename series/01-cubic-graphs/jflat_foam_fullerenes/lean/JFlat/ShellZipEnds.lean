/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellRealization

/-! The two positive flags of a zip occur at opposite ends of the
marked edge. This also holds for a web with parallel edges. -/
namespace JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open Exhaust Cells
open Rotation
open scoped Classical
variable {w v r : Web} {fs : List Web} {R : Sketch} {V : Set Space}
  {a b : Vertex} {l : List ℕ} {α δ β γ ε n : ℕ}

private theorem flagNames (w : Web) : (w.flatMap flags).map Prod.fst = w.flatMap labels := by
  rw [List.map_flatMap]
  rfl

private theorem flagSize (w : Web) : (w.flatMap flags).length = 3 * w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,ih]
    change 3 + 3 * w.length = 3 * (w.length + 1)
    omega

private theorem cyclic (m : b ∈ flags a) : (flags b).Perm (flags a) := by
  simp [flags] at m
  rcases m with rfl|rfl|rfl
  · exact .refl _
  · exact turn_flags _
  exact (turn_flags _).trans (turn_flags _)

private theorem faceBound (h : ∀ q ∈ fs, 3 ≤ q.length) :
    3 * fs.length ≤ fs.flatten.length := by
  induction fs with
  | nil => simp
  | cons q f ih =>
    have a := h q (by simp)
    have b := ih (fun p m => h p (List.mem_cons_of_mem _ m))
    rw [List.flatten_cons,List.length_append,List.length_cons]
    omega

/-- If two occurrences have exactly the same cyclic order, they use up
all three pairs of incident labels. Crossing an edge from either one
would always return the twice-rotated flag. -/
private theorem duplicateNext (j : SphereTable w fs)
    (p : (w.flatMap flags).Perm ((a :: a :: r).flatMap flags)) :
    (labels a ⊆ edges w) ∧
    (∀ i ∈ labels a, i ∉ r.flatMap labels) ∧
    (∀ u ∈ flags a, Rotation.next w u = some (turn (turn u))) := by
  have q := p.map Prod.fst
  rw [flagNames,flagNames,List.flatMap_cons,List.flatMap_cons] at q
  have sub : labels a ⊆ edges w := by
    intro i m
    have h := q.mem_iff.mpr (List.mem_append_left _ m)
    exact edge_iff.mpr (List.mem_flatMap.mp h)
  have away (i) (m : i ∈ labels a) (n : i ∈ r.flatMap labels) : False := by
    have h := j.paired i (sub m)
    rw [q.count_eq,List.count_append,List.count_append] at h
    have k := List.count_pos_iff.mpr m
    have l := List.count_pos_iff.mpr n
    omega
  refine ⟨sub,away,?_⟩
  intro u m
  have g : u ∈ w.flatMap flags := p.mem_iff.mpr (List.mem_flatMap.mpr ⟨a,by simp,m⟩)
  have k := flag_valid j.loopless g
  have t : arrivals r u.2.2 = [] := no_flags (fun b l n =>
    away _ ((labels_at m _).mpr (by simp [labels])) (List.mem_flatMap.mpr ⟨b,l,n⟩))
  have arr : (arrivals w u.2.2).Perm [turn (turn u),turn (turn u)] := by
    have h := (cyclic m).symm
    rw [List.flatMap_cons,List.flatMap_cons] at p
    have f := (p.trans (h.append (h.append_right (r.flatMap flags)))).filter
      (fun b => b.1 == u.2.2)
    rw [List.filter_append,List.filter_append,show (r.flatMap flags).filter
      (fun b => b.1 == u.2.2) = [] from t] at f
    have e : (flags u).filter (fun b => b.1 == u.2.2) = [turn (turn u)] := by
      simp [labels] at k
      simp [flags,turn,k.1.2,k.2]
    rw [e] at f
    exact f
  have c := arr.erase (turn (turn u))
  rw [List.erase_cons_head,List.perm_singleton] at c
  rw [Rotation.next,show Rotation.cross w u = [turn (turn u)] from c]

/-- A double occurrence would force a theta web. Every boundary in
that web has at least three flags, leaving at most two faces, whereas
Euler's formula for the sphere requires three. -/
theorem differentFlags (j : SphereTable w fs)
    (p : (w.flatMap flags).Perm ((a :: a :: r).flatMap flags)) : False := by
  obtain ⟨sub,away,move⟩ := duplicateNext j p
  have start : a ∈ w.flatMap flags := p.mem_iff.mpr (flagged (by simp))
  have entire (u) (m : u ∈ w.flatMap flags) : u ∈ flags a := by
    have h := j.connected _ start _ m
    clear m
    induction h with
    | refl => simp [flags]
    | @tail u v _ e ih =>
      apply (cyclic ih).mem_iff.mp
      rcases e with rfl|e
      · simp [flags]
      rw [move u ih] at e
      rw [← Option.some.inj e]
      simp [flags]
  have rest : r = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro u m
    have h := entire u (p.mem_iff.mpr (flagged (by simp [m])))
    exact away u.1 ((labels_at h _).mpr (by simp [labels]))
      (List.mem_flatMap.mpr ⟨u,m,by simp [labels]⟩)
  have leaves : 3 * fs.length ≤ fs.flatten.length := by
    apply faceBound
    intro q m
    obtain ⟨ne,_,reach⟩ := j.boundary _ m
    obtain ⟨u,h⟩ := List.exists_mem_of_ne_nil q ne
    have top (u) (l : u ∈ q) : u ∈ w.flatMap flags :=
      j.cover.mem_iff.mp (List.mem_flatten.mpr ⟨_,m,l⟩)
    have across (u) (l : u ∈ q) : turn (turn u) ∈ q :=
      (reach u l _).mp (.single (move u (entire u (top u l))))
    have d : (flags u).Nodup := List.Nodup.of_map Prod.fst (flag_valid j.loopless (top u h))
    have c : flags u ⊆ q := by
      intro b f
      simp [flags] at f
      rcases f with rfl|rfl|rfl
      · exact h
      · exact across _ (across _ h)
      exact across _ h
    exact d.length_le_of_subset c
  have total := j.cover.length_eq
  have verts := p.length_eq
  have e : 3 ≤ (edges w).length := (flag_valid j.loopless start).length_le_of_subset sub
  have count := j.euler
  rw [flagSize] at total
  rw [flagSize,flagSize,rest] at verts
  simp only [List.length_cons,List.length_nil] at verts
  omega

/-- The first labels designate the actual marked edge. Its two
prescribed cyclic flags must have different points of realization,
even if all three labels are shared by the two vertices. -/
theorem orderedEnds {o : Directed.Order} (s : Step w (zip α δ β γ ε n) v l)
    (j : PlanarWeb w) (t : Net w R V) (k : Directed.Compatible o w R V)
    (cy : ∀ x I A O, o.positive x (I,A,O) → o.positive x (A,O,I)) :
    ∃ x ∈ V, ∃ y ∈ V, Terminal.Ends V R ε x y ∧ At R x (ε,α,β) ∧ At R y (ε,γ,δ) ∧
      o.positive x (triple R x (ε,α,β)) ∧ o.positive y (triple R y (ε,γ,δ)) := by
  have a : (ε,α,β) ∈ w.flatMap flags := occurs s (by simp [zip,corners,sectors])
  have b : (ε,γ,δ) ∈ w.flatMap flags := occurs s (by simp [zip,corners,sectors])
  obtain ⟨x,h,p,u⟩ := k _ a
  obtain ⟨y,g,q,z⟩ := k _ b
  have ne : x ≠ y := by
    rintro rfl
    have n := flag_valid j.loopless a
    have m := flag_valid j.loopless b
    have i := (p α).symm.trans (q α)
    have l := (p β).symm.trans (q β)
    have al : (γ = α ∧ δ = β) ∨ (γ = β ∧ δ = α) := by
      simp [labels] at n m i l
      grind
    rcases al with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · obtain ⟨r,d⟩ := cut_list s
      exact differentFlags (a:=(ε,γ,δ)) (r:=r) j.choose_spec d.top
    exact o.reverse _ _ _ _ u (cy _ _ _ _ z)
  refine ⟨_,h,_,g,?_,p,q,u,z⟩
  obtain ⟨r,_,v,_,ends⟩ := t.ends ε (s.labels.1 (by simp [zip]))
  have i := ends.2 _ ((p _).mpr (by simp [labels])) h
  have l := ends.2 _ ((q _).mpr (by simp [labels])) g
  rcases i with i|i <;> rcases l with l|l
  · exact (ne (i.trans l.symm)).elim
  · rw [i,l]; exact ends
  · rw [i,l]; exact ends.swap
  exact (ne (i.trans l.symm)).elim

end
end JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports
