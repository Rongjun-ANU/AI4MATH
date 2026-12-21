/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellLower

/-! Preservation of the three actual tangent sets in cyclic order.
This lets a single test of the order on the original sphere pass to
every polygon reduction without building an atlas at each stage. -/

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


open Filter
variable {P₁ P₂ : Sketch} {w₁ w₂ : Web} {V₁ V₂ : Set Space}

/-- The germ is the cyclic triple of sets of tangent vectors. -/
def triple (R : Sketch) (x : Space) (a : Vertex) :=
  (coneAt (edge R a.1) x, coneAt (edge R a.2.1) x, coneAt (edge R a.2.2) x)

def Inherited (w : Web) (R : Sketch) (V : Set Space) (v : Web) (P : Sketch) (W : Set Space) :=
  W ⊆ V ∧ ∀ t ∈ v.flatMap flags, ∃ a ∈ w.flatMap flags,
    ∀ x ∈ V, At R x a → x ∈ W ∧ At P x t ∧ triple P x t = triple R x a

theorem Inherited.refl (w : Web) (R : Sketch) (V : Set Space) : Inherited w R V w R V :=
  ⟨Subset.rfl,fun a m => ⟨a,m,fun _ e t => ⟨e,t,rfl⟩⟩⟩

theorem Inherited.trans (d : Inherited w R V w₁ P₁ V₁)
    (e : Inherited w₁ P₁ V₁ w₂ P₂ V₂) : Inherited w R V w₂ P₂ V₂ := by
  refine ⟨e.1.trans d.1,?_⟩
  intro t n
  obtain ⟨b,h,j⟩ := e.2 _ n
  obtain ⟨a,g,m⟩ := d.2 _ h
  refine ⟨a,g,?_⟩
  intro x f r
  obtain ⟨i,k,p⟩ := m _ f r
  obtain ⟨u,l,q⟩ := j _ i k
  exact ⟨u,l,q.trans p⟩

theorem germ (p : PolygonData z) (d : Net w R V) (m : At R x a)
    (k₀ : Keeps z a b) (h : Hit z a k i) (D : Set Space) :
    coneAt (edge (lower R z D) k) x = coneAt (edge R i) x := by
  rw [pieces p d.toDrawing]
  let S := group w z k \ {i}
  have fin : S.Finite :=
    (List.finite_toSet (edges w)).subset (fun _ e => e.1.1)
  have closed : IsClosed (⋃ j ∈ S, edge R j) := fin.isClosed_biUnion
    (fun j _ => (PL.Cone.uniform (d.curves.arc j).1.poly 0).1.isClosed)
  have x₀ : x ∉ ⋃ j ∈ S, edge R j := by
    intro e
    obtain ⟨j,t⟩ := mem_iUnion.mp e
    obtain ⟨u,o⟩ := mem_iUnion.mp t
    exact u.2 (show j = i from k₀.2 k j i ⟨(m _).mp o,u.1.2⟩ h)
  apply same_near
  filter_upwards [closed.isOpen_compl.mem_nhds x₀] with y g
  constructor
  · rintro ⟨j,e,r⟩
    by_cases u : j = i
    · exact u ▸ r
    · exact (g (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨⟨e,u⟩,r⟩⟩)).elim
  · exact fun r => ⟨i,⟨active d.toDrawing ((m i).mpr h.1),h.2⟩,r⟩

def Ordered (z : Patch) (a b : Vertex) :=
  Hit z a (recolor z b).1 a.1 ∧ Hit z a (recolor z b).2.1 a.2.1 ∧
    Hit z a (recolor z b).2.2 a.2.2

theorem ordered_hub (s : Step w z v l) (e : b ∈ hub z)
    (n : (labels (recolor z b)).Nodup) :
    ∃ a ∈ corners z, Keeps z a b ∧ Ordered z a b := by
  rcases z with ⟨r,u,t⟩
  unfold hub at e
  dsimp only at e
  split at e
  · rename_i e₁ e₂ e₃ a₁ a₂ a₃
    have eq := List.mem_singleton.mp e
    subst b
    refine ⟨(e₁,a₂,e₂),by simp [corners,sectors],triangle_hub s n,?_⟩
    have p := s.apart
    simp [Ordered,Hit,labels,recolor,Goes,strands,rails,rep] at p ⊢
    grind
  · contradiction

theorem ordered (s : Step w z v l) (h : z.r.length ≠ 1) (m : CutList w z v r)
    (q : Unlooped v) (e : b ∈ r ++ hub z) :
    ∃ a ∈ w.flatMap flags, Keeps z a b ∧ Ordered z a b := by
  rcases List.mem_append.mp e with i|i
  · have j := m.away _ i
    refine ⟨b,m.top.mem_iff.mpr (flagged (List.mem_append_right _ i)),
      keeps_outside m (polygon_data s h) q i,?_⟩
    exact ⟨⟨by simp [labels],.inl ⟨j _ (by simp [labels]),rfl⟩⟩,
      ⟨by simp [labels],.inl ⟨j _ (by simp [labels]),rfl⟩⟩,
      ⟨by simp [labels],.inl ⟨j _ (by simp [labels]),rfl⟩⟩⟩
  · have r₀ : recolor z b ∈ v := by
      rw [m.lower]
      exact List.mem_map.mpr ⟨_,List.mem_append_right _ i,rfl⟩
    obtain ⟨a,j,t⟩ := ordered_hub s i (q _ r₀)
    exact ⟨a,Rotation.occurs s j,t⟩

theorem shift (e : triple P₁ x b = triple R x a) :
    triple P₁ x (turn b) = triple R x (turn a) :=
  congrArg (fun t : Set Space × Set Space × Set Space => (t.2.1,t.2.2,t.1)) e

theorem rotation (s : Step w z v l) (h : z.r.length ≠ 1)
    (d : Net w R V) (q : Unlooped v) (D : Set Space) :
    Inherited w R V v (lower R z D) (vertices R V z D) := by
  obtain ⟨r,m⟩ := cut_list s
  refine ⟨fun _ e => e.1,?_⟩
  intro t u
  obtain ⟨o,p,i⟩ := List.mem_flatMap.mp u
  have n := p
  rw [m.lower] at n
  obtain ⟨b,f,rfl⟩ := List.mem_map.mp n
  obtain ⟨a,y,k,g⟩ := ordered s h m q f
  have pd := polygon_data s h
  have basic (x) (e : x ∈ V) (t : At R x a) :
      x ∈ vertices R V z D ∧ At (lower R z D) x (recolor z b) ∧
      triple (lower R z D) x (recolor z b) = triple R x a := by
    obtain ⟨i,j⟩ := remains d.toDrawing pd t e k (q _ p) D
    refine ⟨i,j,?_⟩
    unfold triple
    rw [germ pd d t k g.1 D,germ pd d t k g.2.1 D,germ pd d t k g.2.2 D]
  have flag (c) (e : c ∈ flags a) : c ∈ w.flatMap flags := by
    obtain ⟨a',g,u⟩ := List.mem_flatMap.mp y
    exact List.mem_flatMap.mpr ⟨_,g,(cyclic_iff u).mp e⟩
  simp only [flags,List.mem_cons,List.not_mem_nil,or_false] at i
  rcases i with rfl|rfl|rfl
  · exact ⟨_,y,basic⟩
  · refine ⟨turn a,flag _ (by simp [flags]),?_⟩
    intro x f t
    obtain ⟨i,j,l⟩ := basic _ f (flag_at (by simp [flags,turn]) t)
    exact ⟨i,flag_at (by simp [flags]) j,shift l⟩
  · refine ⟨turn (turn a),flag _ (by simp [flags]),?_⟩
    intro x f t
    obtain ⟨i,j,l⟩ := basic _ f (flag_at (by simp [flags,turn]) t)
    exact ⟨i,flag_at (by simp [flags]) j,shift (shift l)⟩

end
end JFlat.Disk.Unbounded.Shell.Joint.Splice
