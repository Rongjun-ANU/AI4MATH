/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellPLDisk

/-! Identify the complementary component of a marked circle from
a two-disk decomposition. The orientation chooses the disk containing
the intervening directions. The opposite disk supplies the panel. -/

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

open Directions (beam)
variable {I A O F : Set Space} {o : Directed.Order}
  {q : Space → Set Space → Set Space → Prop}

theorem Ray.sub (a : Ray I) (v : Space) (h : ‖v‖ = 1) (m : v ∈ I) :
    I = beam v := by
  have b := a
  obtain ⟨u,i,rfl⟩ := a
  rw [b.unique u v i h (unit_mem _) m]

theorem Ray.either (a : Ray I) (b : Ray A) (c : Ray O) (e : A ⊆ I ∪ O) :
    A = I ∨ A = O := by
  obtain ⟨u,h,rfl⟩ := b
  rcases e (unit_mem u) with i|i
  · exact .inl (a.sub _ h i).symm
  exact .inr (c.sub _ h i).symm

theorem Loop.ray {i j} (L : Loop) (h : side i j ⊆ cycle) : Ray (L.point i) := by
  have n : L.map (spoke i) ≠ 0 := by
    have a := L.unit _ (base h (mem_singleton _))
    intro k
    simp [k,size] at a
  obtain ⟨v,t,e,_⟩ := Directions.unit_beam n
  refine ⟨v,t,Eq.trans ?_ e⟩
  ext x
  simp [Loop.point,Loop.span,cone,beam]

theorem pair_eq (d : DiskLinks D S) (m : x ∈ D) (n : x ∈ S)
    (a : Ray I) (b : Ray O) (k : I ≠ O) (i : I ⊆ coneAt S x) (j : O ⊆ coneAt S x) :
    I ∪ O = coneAt S x := by
  obtain ⟨L,h,_⟩ := d.boundary m n
  rw [h] at i j ⊢
  rcases Ray.either (L.ray ab) a (L.ray bc) i with rfl|rfl <;>
    rcases Ray.either (L.ray ab) b (L.ray bc) j with rfl|rfl <;>
    first | exact (k rfl).elim | rfl | exact union_comm _ _

theorem meet (x : Space) : coneAt (D ∩ F) x = coneAt D x ∩ coneAt F x := by
  refine Subset.antisymm (subset_inter (cone_mono _ inter_subset_left)
    (cone_mono _ inter_subset_right)) ?_
  rintro v ⟨i,j⟩
  obtain ⟨b,h,g⟩ := test.mp i
  obtain ⟨c,k,l⟩ := test.mp j
  exact test.mpr ⟨min b c,lt_min h k,fun t a =>
    ⟨g _ ⟨a.1,le_trans a.2 (min_le_left _ _)⟩,
     l _ ⟨a.1,le_trans a.2 (min_le_right _ _)⟩⟩⟩

/-- A family of connected patches in a disk. A single closed square
parametrization suffices, as does a chain of overlapping patches. -/
structure Patches (S D : Set Space) : Prop where
  charts : ∃ (ι : Type) (_ : Nonempty ι) (P : ι → Set Space),
    (∀ i, IsConnected (P i)) ∧
    (∀ i j, Relation.ReflTransGen (fun i j => (P i ∩ P j).Nonempty) i j) ∧
    (⋃ i, P i) ⊆ D \ S ∧ D ⊆ closure (⋃ i, P i)

theorem square {f : ℝ × ℝ → Space} (c : Continuous f)
    (e : f '' (Icc 0 1 ×ˢ Icc 0 1) = D)
    (g : Disjoint (f '' (Ioo 0 1 ×ˢ Ioo 0 1)) S) : Patches S D := by
  let J := Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1
  refine ⟨⟨Unit,inferInstance,fun _ => f '' J,fun _ => ?_,?_,?_,?_⟩⟩
  · refine ⟨?_,(isPreconnected_Ioo.prod isPreconnected_Ioo).image _ c.continuousOn⟩
    exact ((nonempty_Ioo.mpr zero_lt_one).prod (nonempty_Ioo.mpr zero_lt_one)).image _
  · intro i j
    cases i; cases j; exact .refl
  · rw [iUnion_const,← e]
    exact fun _ m => ⟨image_mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self) m,
      disjoint_left.mp g m⟩
  rw [iUnion_const,← e]
  apply Subset.trans _ (image_closure_subset_closure_image c)
  rw [show J = _ from rfl,closure_prod_eq,closure_Ioo zero_ne_one]

/-- The two closed pieces cover the surface and share just the rim.
Only connectivity on the selected side is needed. -/
structure Division (S D F : Set Space) : Prop where
  cover : D ∪ F = {y | size y = 1}
  common : D ∩ F = S
  closed : IsClosed F
  cells : Shelling D
  inside : Patches S D
  links : DiskLinks D S

namespace Division
variable (a : Division S D F)
include a

theorem border : S ⊆ D := a.common.symm.subset.trans inter_subset_left
theorem sphere : OnSphere D := fun _ m => a.cover.subset (.inl m)

theorem component : ∃ x ∈ {y | size y = 1} \ S, Directed.disk S x = D := by
  obtain ⟨ι,⟨i⟩,P,c,k,b,h⟩ := a.inside.charts
  obtain ⟨x,r⟩ := (c i).nonempty
  let G := {y | size y = 1} \ S
  have j : D \ S ⊆ G := fun y s => ⟨a.sphere _ s.1,s.2⟩
  have u := mem_iUnion.mpr (show ∃ j, x ∈ P j from ⟨i,r⟩)
  have t : x ∈ G := j (b u)
  have l := (PL.Cone.uniform a.cells.faces.1 0).1.isClosed
  refine ⟨x,t,Subset.antisymm (closure_minimal ?_ l) (h.trans (closure_mono ?_))⟩
  · have m : connectedComponentIn G x ⊆ G := connectedComponentIn_subset _ _
    intro y v
    by_contra e
    have p : x ∉ F := fun o => (b u).2 (a.common.subset ⟨(b u).1,o⟩)
    have w : connectedComponentIn G x ⊆ Fᶜ ∪ Dᶜ := by
      intro z g
      by_cases d : z ∈ D
      · exact .inl (fun n => (m g).2 (a.common.subset ⟨d,n⟩))
      exact .inr d
    obtain ⟨z,o,f,d⟩ := isPreconnected_connectedComponentIn _ _
      a.closed.isOpen_compl l.isOpen_compl w ⟨x,mem_connectedComponentIn t,p⟩ ⟨y,v,e⟩
    exact (a.cover.symm.subset (m o).1).elim d f
  exact (IsPreconnected.iUnion_of_reflTransGen (fun i => (c i).isPreconnected)
    k).subset_connectedComponentIn u (b.trans j)

end Division

/-- Restrict cyclic order to genuine half-edges. This does not
change a compatible order at any vertex of the original drawing. -/
def rays (o : Directed.Order) : Directed.Order where
  positive x s := o.positive x s ∧ Ray s.1 ∧ Ray s.2.1 ∧ Ray s.2.2 ∧
    s.2.1 ≠ s.1 ∧ s.2.1 ≠ s.2.2
  reverse x i a b h k := o.reverse x i a b h.1 k.1

theorem compatible {w : Web} {R : Sketch} {h : ℝ} {P : Prescribed.Diagram}
    {U : Set PL.Plane} (d : Prescribed.PlaneDrawing P w U)
    (m : Prescribed.Positioned h P R) (n : Net w R (Prescribed.put h '' U))
    (l : Unlooped w) (t : Directed.Compatible o w R (Prescribed.put h '' U)) :
    Directed.Compatible (rays o) w R (Prescribed.put h '' U) := by
  intro a j
  obtain ⟨x,k,b,e⟩ := t a j
  have r (i) (u : i ∈ labels a) : Ray (coneAt (edge R i) x) :=
    (Directions.split_edge d m ((b i).mpr u)).1 k
  have f := flag_valid l j
  have y (i) (u : i ∈ labels a) (q) (g : q ∈ labels a) (z : i ≠ q) :
      coneAt (edge R i) x ≠ coneAt (edge R q) x := by
    intro eq
    obtain ⟨v,h,s⟩ := r i u
    exact Directions.distinct n.finite (n.simple _ _ z) h s (eq.symm.trans s) rfl
  simp [labels] at f
  exact ⟨x,k,b,e,r _ (by simp [labels]),r _ (by simp [labels]),r _ (by simp [labels]),
    y _ (by simp [labels]) _ (by simp [labels]) (by grind),
    y _ (by simp [labels]) _ (by simp [labels]) (by grind)⟩

/-- Coherence of orientation on a surface. The intervening direction
of a positive triple is on the same side of the directed circle at
every mark. The other side will be used as the panel. -/
def Follows (o : Directed.Order) (q : Space → Set Space → Set Space → Prop)
    (F : Set Space) :=
  ∀ x I O, q x I O → ∀ A, (rays o).positive x (I,A,O) → A ⊆ coneAt F x

theorem Division.side (a : Division S D F) (c : Directed.Circuit S M q)
    (k : Follows o q F) : ∃ x, Directed.RightSide (rays o) S M q x := by
  obtain ⟨x,t,e⟩ := a.component
  refine ⟨x,t,e.symm ▸ a.cells.panel a.sphere,e.symm ▸ a.border,?_,?_,?_⟩
  · rw [e]
    exact fun y m n => a.links.interior m n (no_cone _) (no_cone _) rfl
  · rw [e]
    exact fun y m _ => a.links.cap (a.border m) m rfl (no_cone _) rfl
  rw [e]
  intro y I O g A p
  have other := k _ _ _ g A p
  obtain ⟨_,i,r,b,j,l⟩ := p
  obtain ⟨⟨_,n⟩,v,_⟩ := c.pin y I O g
  have h : I ∪ O = coneAt S y := by
    apply pair_eq a.links (a.border n) n i b v
    · obtain ⟨_,_,_,_,T,h,_,_,_,_,u⟩ := c.backward _ _ _ g
      exact u ▸ cone_mono y h
    obtain ⟨_,_,_,_,T,h,_,_,_,u,_⟩ := c.forward _ _ _ g
    exact u ▸ cone_mono y h
  apply a.links.corner (a.border n) n i r b v h
    (other.trans (cone_mono _ (fun _ m => a.cover.subset (.inr m))))
  intro z
  have u : A ⊆ I ∪ O := by
    rw [h,← a.common,meet]
    exact subset_inter z other
  exact (Ray.either i r b u).elim j l

def OrientedCut (o : Directed.Order) :=
  ∀ S M q, Directed.Circuit S M q → ∃ D F, Division S D F ∧ Follows o q F

theorem polygon (h : OrientedCut o) : Directed.PolygonLaw (rays o) := by
  intro S M q c
  obtain ⟨_,_,a,k⟩ := h _ _ _ c
  exact a.side c k

end Atlas
end
end JFlat.Disk.Unbounded.Shell.Joint.Splice
