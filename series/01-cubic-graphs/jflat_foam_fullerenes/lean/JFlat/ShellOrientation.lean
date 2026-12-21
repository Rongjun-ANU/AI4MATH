/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellPortOrder

/-! A cyclic order at the top of the path gives a coherent orientation
of every later rim. Only marked points and directed subarcs are used. -/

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

namespace Directed
open PL.BallMap (size)
variable {M : Set Space} {q : Space → Set Space → Set Space → Prop}
  {π : Vertex → Space} {α β : Set Space}

/-- A choice of orientation, expressed on triples of actual tangent
sets. Reversing a positive triple reverses its orientation. -/
structure Order where
  positive : Space → Set Space × Set Space × Set Space → Prop
  reverse : ∀ x I A O, positive x (I,A,O) → ¬ positive x (O,A,I)

variable {o : Order}

def Compatible (o : Order) (w : Web) (R : Sketch) (V : Set Space) :=
  ∀ a ∈ w.flatMap flags, ∃ x ∈ V, At R x a ∧ o.positive x (triple R x a)

theorem Compatible.down {L : Sketch} (c : Compatible o w R V)
    (h : Inherited w R V v L W) : Compatible o v L W := by
  intro a p
  obtain ⟨b,t,k⟩ := h.2 _ p
  obtain ⟨x,u,y,e⟩ := c _ t
  obtain ⟨m,l,g⟩ := k _ u y
  exact ⟨_,m,l,g.symm ▸ e⟩

def Marked (o : Order) (R : Sketch) (V : Set Space) (z : Patch) (π : Vertex → Space) :=
  ∀ a ∈ corners z, π a ∈ V ∧ At R (π a) a ∧ o.positive (π a) (triple R (π a) a)

theorem Compatible.mark (c : Compatible o w R V) (s : Step w z v l) :
    ∃ π, Marked o R V z π := by
  have p : ∀ a, ∃ x, a ∈ corners z → x ∈ V ∧ At R x a ∧ o.positive x (triple R x a) := by
    intro a
    by_cases m : a ∈ corners z
    · obtain ⟨x,b⟩ := c _ (Rotation.occurs s m)
      exact ⟨x,fun _ => b⟩
    exact ⟨0,fun e => (m e).elim⟩
  choose π t using p
  exact ⟨π,t⟩

def flip (a : Vertex) : Vertex := (a.2.2,a.2.1,a.1)

theorem alignment (s : Step w z v l) (h : z.r.length ≠ 1)
    (m : a ∈ corners z) (n : b ∈ corners z) (t : At R x a) (u : At R x b) :
    a = b ∨ b = flip a := by
  obtain ⟨i,j,r⟩ := (corner_labels m).resolve_right h
  obtain ⟨p,y,k⟩ := (corner_labels n).resolve_right h
  have r' := s.apart _ r
  have k' := s.apart _ k
  have f (i) := (t i).symm.trans (u i)
  have e := f a.1
  have g := f a.2.1
  have v := f a.2.2
  have w := f b.1
  have d := f b.2.2
  simp [labels,flip,Prod.ext_iff] at e g v w d ⊢
  grind

theorem Marked.one (k : Marked o R V z π) (s : Step w z v l) (h : z.r.length ≠ 1)
    (m : a ∈ corners z) (n : b ∈ corners z) (e : π a = π b) : a = b := by
  obtain ⟨_,t,p⟩ := k _ m
  obtain ⟨_,u,r⟩ := k _ n
  rw [← e] at u r
  exact (alignment s h m n t u).resolve_right (fun g =>
    o.reverse _ _ _ _ p (by rw [g] at r; exact r))

theorem neighbors (s : Step w z v l) (h : z.r.length ≠ 1) (m : a ∈ corners z) :
    (∃ b ∈ corners z, a ≠ b ∧ a.2.2 = b.1) ∧
    (∃ c ∈ corners z, c ≠ a ∧ c.2.2 = a.1) := by
  obtain ⟨vs,_,_,e,_⟩ := s.cut
  have n := s.rim
  unfold sectors at e
  split at e <;> simp_all [corners,sectors,Prod.ext_iff] <;> grind

theorem Marked.arc (k : Marked o R V z π) (s : Step w z v l) (h : z.r.length ≠ 1)
    (d : Net w R V) (m : a ∈ corners z) (n : b ∈ corners z) (e : a ≠ b) (g : a.2.2 = b.1) :
    Ends V R a.2.2 (π a) (π b) := by
  have ne := mt (k.one s h m n) e
  obtain ⟨x,_,y,_,t⟩ := d.ends _ (s.labels.1 (List.mem_append_left _
    ((corner_labels m).resolve_right h).2.1))
  have i := t.2 _ (((k _ m).2.1 _).mpr (by simp [labels])) (k _ m).1
  have j := t.2 _ (((k _ n).2.1 _).mpr (by simp [labels,g])) (k _ n).1
  rcases i with i|i <;> rcases j with j|j
  · exact (ne (i.trans j.symm)).elim
  · rw [i,j]; exact t
  · rw [i,j]; exact t.swap
  · exact (ne (i.trans j.symm)).elim

def direction (R : Sketch) (z : Patch) (π : Vertex → Space) (x : Space)
    (I O : Set Space) :=
  ∃ a ∈ corners z, π a = x ∧ coneAt (edge R a.1) x = I ∧ coneAt (edge R a.2.2) x = O

theorem Marked.covers (k : Marked o R V z π) (s : Step w z v l) (h : z.r.length ≠ 1)
    (d : Net w R V) (e : x ∈ V ∩ rim R z) : ∃ a ∈ corners z, π a = x := by
  obtain ⟨i,p,t⟩ := seen_iff.mp e.2
  rw [← (corners_list s h).1] at p
  obtain ⟨a,m,rfl⟩ := List.mem_map.mp p
  obtain ⟨b,n,r,g⟩ := (neighbors s h m).1
  rcases (k.arc s h d m n r g).2 _ t e.1 with y|y
  · exact ⟨_,m,y.symm⟩
  · exact ⟨_,n,y.symm⟩

/-- A directed arc on a marked curve, with no intervening marks. -/
def GoesTo (S M : Set Space) (x y : Space) (O I : Set Space) :=
  ∃ T ⊆ S, Wires T ∧ Strand x y T ∧ (∀ u ∈ T, u ∈ M → u = x ∨ u = y) ∧
    coneAt T x = O ∧ coneAt T y = I

/-- Purely geometric data on one marked polygonal circle. -/
structure Circuit (S M : Set Space) (q : Space → Set Space → Set Space → Prop) : Prop where
  wire : Wires S
  sphere : OnSphere S
  loop : Terminal.Loop S
  marks : M.Finite
  hit : M.Nonempty
  locate : ∀ x ∈ M, ∃ I O, q x I O
  pin : ∀ x I O, q x I O → x ∈ M ∩ S ∧ I ≠ O ∧ ∀ A B, q x A B → I = A ∧ O = B
  forward : ∀ x I O, q x I O → ∃ y A B, q y A B ∧ GoesTo S M x y O A
  backward : ∀ x I O, q x I O → ∃ y A B, q y A B ∧ GoesTo S M y x B I

theorem Marked.circuit (k : Marked o R V z π) (s : Step w z v l) (h : z.r.length ≠ 1)
    (d : Net w R V) : Circuit (rim R z) (V ∩ rim R z) (direction R z π) := by
  have p (a) (m : a ∈ corners z) : π a ∈ V ∩ rim R z :=
    ⟨(k _ m).1,on_rim ((corner_labels m).resolve_right h).1
      (((k _ m).2.1 _).mpr (by simp [labels]))⟩
  obtain ⟨a,m⟩ := List.exists_mem_of_ne_nil _ (corners_list s h).2.2
  obtain ⟨g,t⟩ := d.curves.part (fun i => i ∈ z.r)
  refine ⟨g,t,rim_loop s h d,d.finite.inter_of_left _,⟨_,p a m⟩,?_,?_,?_,?_⟩
  · intro x e
    obtain ⟨a,u,rfl⟩ := k.covers s h d e
    exact ⟨_,_,_,u,rfl,rfl,rfl⟩
  · rintro _ _ _ ⟨a,u,rfl,rfl,rfl⟩
    refine ⟨⟨p _ u,(p _ u).2⟩,?_,?_⟩
    · have v := (k _ u).2.2
      intro eq
      apply o.reverse _ _ _ _ v
      unfold triple at v
      rw [eq] at v ⊢
      exact v
    · rintro _ _ ⟨b,t,e,rfl,rfl⟩
      rw [k.one s h t u e]
      exact ⟨rfl,rfl⟩
  · rintro _ _ _ ⟨a,u,rfl,rfl,rfl⟩
    obtain ⟨b,t,e,r⟩ := (neighbors s h u).1
    obtain ⟨i,j⟩ := k.arc s h d u t e r
    exact ⟨_,_,_,⟨_,t,rfl,rfl,rfl⟩,edge R a.2.2,fun _ => on_rim ((corner_labels u).resolve_right h).2.1,
      (d.curves.arc _).1,i,fun _ m b => j _ m b.1,rfl,by rw [r]⟩
  · rintro _ _ _ ⟨a,u,rfl,rfl,rfl⟩
    obtain ⟨b,t,e,r⟩ := (neighbors s h u).2
    obtain ⟨i,j⟩ := k.arc s h d t u e r
    exact ⟨_,_,_,⟨_,t,rfl,rfl,rfl⟩,edge R b.2.2,fun _ => on_rim ((corner_labels t).resolve_right h).2.1,
      (d.curves.arc _).1,i,fun _ m b => j _ m b.1,rfl,by rw [r]⟩

end Directed

end
end JFlat.Disk.Unbounded.Shell.Joint.Splice

/-! Reduce the side choice to a fact about an oriented polygonal circle
on the octahedron. Its statement does not refer to a graph or a path. -/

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

namespace Directed
open PL.BallMap (size)
variable {M : Set Space} {q : Space → Set Space → Set Space → Prop}
  {π : Vertex → Space} {α β : Set Space}

variable {o : Order} {p : Path} {Q : Board} {E : Set Space}

theorem swap_leg (a b : ℕ) (e : rename (spoke a) = spoke b) :
    rename '' legs [a] = legs [b] := by
  have m (t : ℝ) : rename (t • spoke a) = t • spoke b := by rw [← e]; rfl
  ext v
  constructor
  · rintro ⟨x,⟨i,j,t,h,rfl⟩,rfl⟩
    cases List.mem_singleton.mp j
    exact ⟨_,List.mem_singleton_self _,t,h,m _⟩
  · rintro ⟨i,j,t,h,rfl⟩
    cases List.mem_singleton.mp j
    exact ⟨_,⟨a,by simp,t,h,rfl⟩,m _⟩

theorem swap_angle : rename '' angles [(1,2)] = angles [(1,2)] := by
  have e (s t : ℝ) : rename (s • spoke 1 + t • spoke 2) = t • spoke 1 + s • spoke 2 := by
    rw [add_comm (t • spoke 1)]
    rfl
  ext v
  constructor
  · rintro ⟨x,⟨i,j,t,b,h,l,rfl⟩,rfl⟩
    cases List.mem_singleton.mp j
    exact ⟨(1,2),by simp,b,t,l,h,e _ _⟩
  · rintro ⟨i,j,t,b,h,l,rfl⟩
    cases List.mem_singleton.mp j
    exact ⟨_,⟨(1,2),by simp,b,t,l,h,rfl⟩,e _ _⟩

theorem swap (g : Angle M S T D) : Nonempty (Angle M T S D) := by
  refine ⟨⟨rename ∘ g.f,g.back ∘ rename.symm,rename.continuous.comp g.cont,
    g.inv.comp rename.symm.continuous,?_,?_,?_,?_,?_,?_⟩⟩
  · intro v t h
    rw [Function.comp_apply,g.radial v t h]
    rfl
  · intro v m
    simp only [Function.comp_apply,Homeomorph.symm_apply_apply]
    apply g.left
    simp only [mem_union] at m ⊢
    tauto
  · rw [Set.image_comp,g.stem,swap_leg 0 0 rfl]
  · rw [Set.image_comp,g.last,swap_leg 2 1 rfl]
  · rw [Set.image_comp,g.first,swap_leg 1 2 rfl]
  · rw [Set.image_comp,g.face,swap_angle]

def disk (S : Set Space) (x : Space) :=
  closure (connectedComponentIn ({y | size y = 1} \ S) x)

/-- A polygonal Jordan disk, with its interior, ordinary boundary
and directed corner charts. The mark at a corner specifies just the
incoming and outgoing directions. The third ray can be chosen later. -/
structure RightSide (o : Order) (S M : Set Space)
    (q : Space → Set Space → Set Space → Prop) (x : Space) : Prop where
  sample : x ∈ {t | size t = 1} \ S
  panel : FlatPanel (disk S x)
  border : S ⊆ disk S x
  patch : ∀ y ∈ disk S x, y ∉ S → Nonempty (Rows y ⟨∅,∅,disk S x⟩ .sheet)
  edge : ∀ y ∈ S, y ∉ M → Nonempty (Rows y ⟨S,∅,disk S x⟩ .upperCap)
  angular : ∀ y I O, q y I O → ∀ A, o.positive y (I,A,O) →
    Nonempty (Angle A I O (coneAt (disk S x) y))

def PolygonLaw (o : Order) := ∀ S M q, Circuit S M q → ∃ x, RightSide o S M q x

theorem Marked.side (k : Marked o R V z π) (s : Step w z v l) (h : z.r.length ≠ 1)
    (d : Net w R V) (r : RightSide o (rim R z) (V ∩ rim R z) (direction R z π) x) :
    DiskSide R V z x := by
  refine ⟨r.sample,r.panel,r.border,r.patch,fun _ m e =>
    r.edge _ m (fun b => e b.1),?_⟩
  intro y m a t u i j g
  have f := on_rim ((corner_labels t).resolve_right h).1
    ((u a.1).mpr (by simp [labels]))
  obtain ⟨b,n,rfl⟩ := k.covers s h d ⟨m,f⟩
  obtain ⟨_,v,w⟩ := k _ n
  obtain ⟨q⟩ := r.angular _ _ _ ⟨_,n,rfl,rfl,rfl⟩ _ w
  rcases alignment s h t n u v with rfl|e
  · rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨q⟩
    · exact swap q
  · subst b
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact swap q
    · exact ⟨q⟩

theorem available (p : PolygonLaw o) (c : Compatible o w R V) : SidesAvailable w R V := by
  intro v T W z u l j _ d _ s h _ _ _
  obtain ⟨π,k⟩ := (c.down j).mark s
  obtain ⟨x,m⟩ := p _ _ _ (k.circuit s h d)
  exact ⟨x,k.side s h d m⟩

theorem zip_order (n : Ports.Neighborhood w R V z Q E) (s : Step w z v [])
    (t : Net w R V) (a : Unlooped v) :
    Inherited w R V v (push z Q.inner) (V \ E) := by
  cases n with
  | cut eye e _ => exact Ports.order s t eye e a

/-- A single test of cyclic compatibility on the original drawing
suffices, also when the path starts with the zip. -/
theorem polygon (law : PolygonLaw o) (k : Compatible o w R V)
    (d : Net w R V) (g : Upright (showAt all R) V) (j : History w false p) :
    Framed w false p R V :=
  SidesAvailable.start (available law k) j d g

theorem smoothing (law : PolygonLaw o) (k : Compatible o w R V)
    (d : Net w R V) (g : Upright (showAt all R) V) (j : History w true (z::p))
    (n : Ports.Neighborhood w R V z Q E) : Framed w true (z::p) R V := by
  apply n.frame j d g
  intro v s u
  exact available law (k.down (zip_order n s d u.start.loopless))

end Directed

end
end JFlat.Disk.Unbounded.Shell.Joint.Splice
