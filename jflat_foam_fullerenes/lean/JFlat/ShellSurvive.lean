/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellNodes

/-! The vertex set is read from the labelled traces. At a surviving
vertex there are at least two different labels. At all other old
vertices exactly two arcs of a single label meet. -/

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


def vertices (R : Sketch) (V : Set Space) (z : Patch) (D : Set Space) :=
  {x ∈ V | ∃ i j, i ≠ j ∧ x ∈ edge (lower R z D) i ∧ x ∈ edge (lower R z D) j}

theorem at_lower (d : Drawing w R V) (p : PolygonData z) (m : At R x a) (D : Set Space)
    (k : ℕ) : x ∈ edge (lower R z D) k ↔ ∃ i, Hit z a k i := by
  rw [pieces p d]
  constructor
  · rintro ⟨i,⟨_,g⟩,e⟩
    exact ⟨i,(m i).mp e,g⟩
  · rintro ⟨i,f,g⟩
    exact ⟨i,⟨active d ((m i).mpr f),g⟩,(m i).mpr f⟩

theorem remains (d : Drawing w R V) (p : PolygonData z) (m : At R x a)
    (e : x ∈ V) (f : Keeps z a b) (nd : (labels (recolor z b)).Nodup) (D : Set Space) :
    x ∈ vertices R V z D ∧ At (lower R z D) x (recolor z b) := by
  have t : At (lower R z D) x (recolor z b) := fun k =>
    (at_lower d p m D k).trans (f.1 k)
  have y : (recolor z b).1 ≠ (recolor z b).2.1 := by simp [labels] at nd; grind
  exact ⟨⟨e,_,_,y,(t _).mpr (by simp [labels]),(t _).mpr (by simp [labels])⟩,t⟩

theorem bypass (d : Drawing w R V) (p : PolygonData z) (m : At R x a)
    (h : Through z a) (D : Set Space) : x ∉ vertices R V z D := by
  obtain ⟨_,_,k,_,s⟩ := h
  rintro ⟨_,i,j,n,b,c⟩
  obtain ⟨o,g⟩ := (at_lower d p m D i).mp b
  obtain ⟨u,t⟩ := (at_lower d p m D j).mp c
  exact n (((s _ _).mp g).2.trans ((s _ _).mp t).2.symm)

theorem vertex_labels (s : Step w z v l) (h : z.r.length ≠ 1)
    (d : Net w R V) (q : Unlooped v) (e : x ∈ vertices R V z D) :
    ∃ b ∈ v, At (lower R z D) x b := by
  obtain ⟨r,m⟩ := cut_list s
  obtain ⟨a,i,t⟩ := m.locate d e.1
  have p := polygon_data s h
  obtain ⟨b,j,f⟩ := (classify s h m q i).resolve_left
    (fun u => bypass d.toDrawing p t u D e)
  exact ⟨_,m.lower.symm ▸ List.mem_map.mpr ⟨_,j,rfl⟩,fun k =>
    (at_lower d.toDrawing p t D k).trans (f.1 k)⟩

theorem valence (s : Step w z v l) (h : z.r.length ≠ 1) (d : Net w R V)
    (q : Unlooped v) (D : Set Space) (e : x ∈ V)
    (m : i ∈ group w z k) (u : x ∈ edge R i) :
    (x ∈ vertices R V z D ↔ ∀ j ∈ group w z k, x ∈ edge R j → i = j) ∧
    ∀ j ∈ group w z k, ∀ o ∈ group w z k, x ∈ edge R j → x ∈ edge R o →
      i = j ∨ i = o ∨ j = o := by
  obtain ⟨r,b⟩ := cut_list s
  obtain ⟨a,g,t⟩ := b.locate d e
  have p := polygon_data s h
  have f (j) : j ∈ group w z k ∧ x ∈ edge R j ↔ Hit z a k j :=
    ⟨fun y => ⟨(t _).mp y.2,y.1.2⟩,fun y =>
      ⟨⟨active d.toDrawing ((t _).mpr y.1),y.2⟩,(t _).mpr y.1⟩⟩
  have hi := (f i).mp ⟨m,u⟩
  rcases classify s h b q g with y|⟨c,j,r⟩
  · have n := bypass d.toDrawing p t y D
    obtain ⟨a₁,a₂,b₀,ne,y⟩ := y
    have v₀ := (y _ _).mp hi
    have e₁ := (f a₁).mpr ((y a₁ k).mpr ⟨.inl rfl,v₀.2⟩)
    have e₂ := (f a₂).mpr ((y a₂ k).mpr ⟨.inr rfl,v₀.2⟩)
    constructor
    · exact ⟨fun h => (n h).elim,fun r => (ne ((r _ e₁.1 e₁.2).symm.trans
        (r _ e₂.1 e₂.2))).elim⟩
    · intro j hj o ho xj xo
      have yj := ((y _ _).mp ((f j).mp ⟨hj,xj⟩)).1
      have yo := ((y _ _).mp ((f o).mp ⟨ho,xo⟩)).1
      grind
  · have c₀ : recolor z c ∈ v := by rw [b.lower]; exact List.mem_map.mpr ⟨_,j,rfl⟩
    have eq (o) (l : o ∈ group w z k) (t : x ∈ edge R o) :=
      r.2 _ _ _ hi ((f o).mp ⟨l,t⟩)
    exact ⟨⟨fun _ => eq,fun _ => (remains d.toDrawing p t e r (q _ c₀) D).1⟩,
      fun j a _ _ v _ => .inl (eq j a v)⟩

theorem cables (s : Step w z v l) (h : z.r.length ≠ 1) (d : Net w R V)
    (q : Unlooped v) (D : Set Space) (k : ℕ) :
    Family (edge R) (group w z k) V (vertices R V z D) := by
  refine ⟨(List.finite_toSet (edges w)).subset (fun _ m => m.1),fun _ e => e.1,
    fun i m => ⟨d.cells i m.1,d.ends i m.1⟩,fun i _ j _ => d.simple i j,
    fun i m x u e => (valence s h d q D e m u).1,?_,grouped s h d⟩
  intro i m j n o a x b c e
  by_cases r : i = j
  · exact .inl r
  · exact (valence s h d q D (d.simple _ _ r ⟨b,c⟩) m b).2 j n o a c e

theorem lower_simple (s : Step w z v l) (h : z.r.length ≠ 1)
    (d : Net w R V) (D : Set Space) (n : i ≠ j) :
    edge (lower R z D) i ∩ edge (lower R z D) j ⊆ vertices R V z D := by
  rintro x ⟨p,q⟩
  refine ⟨?_,i,j,n,p,q⟩
  have f := polygon_data s h
  rw [pieces f d.toDrawing] at p q
  obtain ⟨a,u,m⟩ := p
  obtain ⟨b,v,e⟩ := q
  have ne : a ≠ b := by
    rintro rfl
    exact n (dest s f u.2 v.2)
  exact d.simple _ _ ne ⟨m,e⟩

end
end JFlat.Disk.Unbounded.Shell.Joint.Splice
