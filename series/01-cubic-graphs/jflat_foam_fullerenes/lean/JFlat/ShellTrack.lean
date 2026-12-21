/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellChain
import JFlat.ShellPins

/-! The pieces of a lower edge are indexed by their original labels.
An outside edge keeps its own name until the final relabelling.
A retained side first takes the name of its outgoing port. -/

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


def Goes (z : Patch) (i k : ℕ) :=
  (i ∉ z.r ∧ rep (strands z) i = k) ∨
    ∃ p ∈ rails z, p.1 = i ∧ rep (strands z) p.2 = k

def group (w : Web) (z : Patch) (k : ℕ) : Set ℕ :=
  {i | i ∈ edges w ∧ Goes z i k}

def lower (R : Sketch) (z : Patch) (D : Set Space) :=
  push z (removeRim R z D).inner

theorem active (d : Drawing w R V) (m : x ∈ edge R i) : i ∈ edges w := by
  obtain ⟨o,h,e,_⟩ := shown.mp m
  exact (show o.1 = i from e) ▸ d.uses _ h

theorem outside_iff (s : PolygonData z) (h : i ∉ z.r) :
    Goes z i k ↔ rep (strands z) i = k := by
  refine ⟨?_,fun q => .inl ⟨h,q⟩⟩
  rintro (m|⟨p,e,rfl,_⟩)
  · exact m.2
  · exact (h (s.rim p e).1).elim

theorem rail_unique (s : Step w z v l) (p q : ℕ × ℕ)
    (i : p ∈ rails z) (j : q ∈ rails z) (e : p.1 = q.1) : p.2 = q.2 := by
  have h := s.rim
  unfold rails at i
  split at i <;> simp_all [rails] <;> grind

theorem dest (s : Step w z v l) (d : PolygonData z)
    (a : Goes z i j) (b : Goes z i k) : j = k := by
  by_cases n : i ∉ z.r
  · exact ((outside_iff d n).mp a).symm.trans ((outside_iff d n).mp b)
  obtain ⟨p,e,f,rfl⟩ := a.resolve_left (fun g => n g.1)
  obtain ⟨q,u,h,rfl⟩ := b.resolve_left (fun g => n g.1)
  rw [rail_unique s p q e u (f.trans h.symm)]

theorem pieces (t : PolygonData z) (d : Drawing w R V) (D : Set Space) (k : ℕ) :
    edge (lower R z D) k = trace (edge R) (group w z k) := by
  rw [lower,t.board]
  ext x
  constructor
  · intro h
    obtain ⟨o,m,q,g⟩ := shown.mp h
    obtain ⟨p,n,rfl⟩ := List.mem_map.mp m
    change rep (strands z) p.1 = k at q
    change x ∈ p.2 at g
    rcases List.mem_append.mp n with u|u
    · obtain ⟨b,e,rfl⟩ := List.mem_map.mp u
      exact ⟨b.1,⟨active d g,.inr ⟨_,e,rfl,q⟩⟩,g⟩
    · obtain ⟨a,f⟩ := List.mem_filter.mp u
      exact ⟨_,⟨d.uses _ a,.inl ⟨of_decide_eq_true f,q⟩⟩,edge_in a rfl g⟩
  · rintro ⟨i,⟨_,h⟩,p⟩
    rcases h with ⟨n,rfl⟩|⟨o,q,rfl,rfl⟩
    · apply after_push
      rw [planarBoard,edge_join,untouched n]
      exact .inr p
    · apply after_push
      rw [planarBoard,edge_join]
      exact .inl (shown.mpr ⟨_,List.mem_map.mpr ⟨o,q,rfl⟩,rfl,p⟩)

def Adj (z : Patch) (i j : ℕ) :=
  ∃ a ∈ corners z, i ∈ labels a ∧ j ∈ labels a

theorem rail_adj (s : Step w z v l) {p : ℕ × ℕ} (m : p ∈ rails z) :
    Adj z p.1 p.2 := by
  obtain ⟨vs,_,_,e,_⟩ := s.cut
  unfold sectors at e
  split at e <;> simp_all [rails,Adj,corners,sectors,labels] <;> grind

theorem pair_adj (s : Step w z v l) (h : z.r.length ≠ 1) {p : ℕ × ℕ}
    (m : p ∈ strands z) :
    ∃ q ∈ rails z, q.2 = p.1 ∧ Adj z q.1 p.2 := by
  obtain ⟨vs,_,_,e,_⟩ := s.cut
  unfold sectors at e
  split at e <;> simp_all [strands,rails,Adj,corners,sectors,labels] <;> grind

theorem meeting (s : Step w z v l) (d : Net w R V) (h : Adj z i j) :
    (edge R i ∩ edge R j).Nonempty := by
  obtain ⟨a,m,o,p⟩ := h
  obtain ⟨x,_,f⟩ := d.realize (Rotation.occurs s m)
  exact ⟨x,(f i).mpr o,(f j).mpr p⟩

theorem Adj.flip (a : Adj z i j) : Adj z j i := by
  obtain ⟨u,m,p,q⟩ := a
  exact ⟨u,m,q,p⟩


theorem grouped (s : Step w z v l) (h : z.r.length ≠ 1) (d : Net w R V)
    (B : Set ℕ) (sub : B ⊆ group w z k) (hit : B.Nonempty)
    (sat : ∀ i ∈ B, ∀ j ∈ group w z k, (edge R i ∩ edge R j).Nonempty → j ∈ B) :
    group w z k ⊆ B := by
  have pd := polygon_data s h
  have stub (i) (a : i ∈ z.x) (q : rep (strands z) i = k) : i ∈ group w z k :=
    ⟨s.labels.1 (List.mem_append_right _ a),.inl ⟨s.apart _ a,q⟩⟩
  have rail (p) (a : p ∈ rails z) (q : rep (strands z) p.2 = k) :
      p.1 ∈ group w z k :=
    ⟨s.labels.1 (List.mem_append_left _ (pd.rim p a).1),.inr ⟨p,a,rfl,q⟩⟩
  have same (p) (a : p ∈ strands z) : p.1 ∈ B ↔ p.2 ∈ B := by
    obtain ⟨q,g,u,t⟩ := pair_adj s h a
    have ax := (pd.rim _ g).2
    have bx : p.2 ∈ z.x := by
      obtain ⟨_,_,_,e,_⟩ := s.cut
      exact ((sector_ports e).2 _).mpr (.inr ⟨p,a,.inr rfl⟩)
    have y := rep_equal _ p a
    have m := rail_adj s g
    rw [u] at m ax
    constructor
    · intro b
      have f := (outside_iff pd (s.apart _ ax)).mp (sub b).2
      have r := sat _ b _ (rail q g (by rw [u,f])) (meeting s d m.flip)
      exact sat _ r _ (stub _ bx (y.symm.trans f)) (meeting s d t)
    · intro b
      have f := y.trans ((outside_iff pd (s.apart _ bx)).mp (sub b).2)
      have r := sat _ b _ (rail q g (by rw [u,f])) (meeting s d t.flip)
      exact sat _ r _ (stub _ ax f) (meeting s d m)
  let χ := fun i : ℕ => if i ∈ B then 1 else 0
  have consistent : EqualOn χ (strands z) := by
    intro p a
    simp [χ,same p a]
  have eq (i) (m : i ∈ group w z k) : i ∈ B ↔ k ∈ B := by
    have old (j) (u : rep (strands z) j = k) : j ∈ B ↔ k ∈ B := by
      have y := rep_color consistent j
      rw [u] at y
      simp only [χ] at y
      split_ifs at y <;> grind
    rcases m.2 with ⟨_,e⟩|⟨p,a,rfl,e⟩
    · exact old _ e
    · rw [← old _ e]
      exact ⟨fun b => sat _ b _ (stub _ (pd.rim _ a).2 e) (meeting s d (rail_adj s a)),
        fun b => sat _ b _ (rail _ a e) (meeting s d (rail_adj s a).flip)⟩
  obtain ⟨i,m⟩ := hit
  exact fun j a => (eq j a).mpr ((eq i (sub m)).mp m)

end
end JFlat.Disk.Unbounded.Shell.Joint.Splice
