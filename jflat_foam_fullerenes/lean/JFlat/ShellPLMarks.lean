/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellPLBox
import JFlat.ShellPLCut
import JFlat.ShellThreeArcs

/-! Choose all marked directions after taking the ordinary, unmarked
link of a disk. At a boundary point the two complementary intervals
are split according to which of them contains the new direction. -/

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


open Ports (Line)
open Directions (beam Pair Single)
variable {A B C I O K P Q : Set Space} {u v w z : Space}

/-- A polygonal circle, cut at any two distinct points. -/
def Circle (K : Set Space) :=
  K.Nontrivial ∧ ∀ u ∈ K, ∀ v ∈ K, u ≠ v → ∃ A B, Line u v A ∧ Line u v B ∧
    A ∪ B = K ∧ (∀ p ∈ A, p ∈ B → p = u ∨ p = v)

/-- The occupied interval A runs from u to v on the surface link K.
Its complement, with both endpoints restored, is a polygonal arc. -/
structure Interval (K A : Set Space) (u v : Space) : Prop where
  inside : Line u v A
  other : ∃ B, Line u v B ∧ A ∪ B = K ∧ (∀ p ∈ A, p ∈ B → p = u ∨ p = v)

/-- The ordinary links in a triangulated surface disk. -/
structure OrdinaryLinks (D S : Set Space) : Prop where
  body : ∀ x ∈ D, x ∉ S → Circle (link D x)
  edge : ∀ x ∈ S, ∃ u v, link S x = {u,v} ∧
    Interval (link {p | size p = 1} x) (link D x) u v

theorem Ray.direction (h : Ray A) : ∃ u, directions A = {u} := by
  obtain ⟨u,k,rfl⟩ := h
  have n := Spherical.Fixed.Solid.size_pos (show u ≠ 0 by intro e; simp [e] at k)
  have m := inv_pos.mpr n
  refine ⟨(size u)⁻¹ • u,Subset.antisymm ?_ (singleton_subset_iff.mpr
    ⟨(Spherical.Fixed.Solid.size_scale _ m.le).trans (inv_mul_cancel₀ n.ne'),_,m.le,rfl⟩)⟩
  rintro _ ⟨i,t,g,rfl⟩
  change size (t • u) = 1 at i
  rw [Spherical.Fixed.Solid.size_scale _ g] at i
  have e : t = (size u)⁻¹ := by
    rw [← one_div,eq_div_iff n.ne']
    exact i
  rw [e]
  exact mem_singleton _

theorem ray_neq (a : Ray I) (b : Ray O) (e : I ≠ O)
    (i : directions I = {u}) (j : directions O = {v}) : u ≠ v := by
  rintro rfl
  apply e
  exact a.restore.symm.trans ((congrArg cone (i.trans j.symm)).trans b.restore)

theorem pair_marks (a : Pair S x) : ∃ u v, link S x = {u,v} ∧ u ≠ v := by
  obtain ⟨i,j,h,g,k,l⟩ := a
  have b : Ray (beam i) := ⟨_,h,rfl⟩
  have c : Ray (beam j) := ⟨_,g,rfl⟩
  obtain ⟨u,m⟩ := b.direction
  obtain ⟨v,n⟩ := c.direction
  have d : beam i ≠ beam j := fun e =>
    k (b.unique i j h g (unit_mem _) (e.symm ▸ unit_mem j))
  refine ⟨u,v,?_,ray_neq b c d m n⟩
  unfold link directions
  unfold directions at m n
  rw [l,inter_union_distrib_left,m,n]
  ext; simp [or_comm]

theorem unit_link (S : Set Space) (x : Space) : OnSphere (link S x) := fun _ m => m.1

theorem Interval.flip (h : Interval K A u v) : Interval K A v u := by
  obtain ⟨b,i,k,g⟩ := h.other
  exact ⟨h.inside.flip,b,i.flip,k,fun _ a d => (g _ a d).symm⟩

theorem inside_point (h : Line u v A) : ∃ w ∈ A, w ≠ u ∧ w ≠ v := by
  obtain ⟨f,_,j,s,t,e⟩ := h.parts.1
  have m : (0:ℝ) ∈ Icc (-1) 1 := by norm_num
  refine ⟨_,e.subset (mem_image_of_mem _ m),?_,?_⟩
  · intro g
    have k := j m (left_mem_Icc.mpr (by norm_num)) (g.trans s.symm)
    norm_num at k
  intro g
  have k := j m (right_mem_Icc.mpr (by norm_num)) (g.trans t.symm)
  norm_num at k

structure Three (K : Set Space) (u v w : Space) (A B C : Set Space) : Prop where
  one : Line u v A
  two : Line v w B
  last : Line w u C
  ab : ∀ x ∈ A, x ∈ B → x = v
  bc : ∀ x ∈ B, x ∈ C → x = w
  ca : ∀ x ∈ C, x ∈ A → x = u
  total : A ∪ B ∪ C = K

theorem Three.rotate (t : Three K u v w A B C) : Three K v w u B C A := by
  refine ⟨t.two,t.last,t.one,t.bc,t.ca,t.ab,?_⟩
  rw [← t.total,union_comm _ A,union_assoc]

theorem Interval.insert (a : Interval K P u v) (p : w ∈ P) (l : w ≠ u) (r : w ≠ v) :
    ∃ A B C, Three K u w v A B C ∧ P = A ∪ B := by
  obtain ⟨A,B,i,j,f,g⟩ := a.inside.split p l r
  obtain ⟨C,h,t,b⟩ := a.other
  rw [f] at b t
  refine ⟨A,B,C,⟨i,j,h.flip,g,?_,?_,t⟩,f⟩
  · intro z m n
    refine (b _ (.inr m) n).resolve_left ?_
    rintro rfl
    exact l (g _ i.ends.1 m).symm
  intro z n m
  refine (b _ (.inl m) n).resolve_right ?_
  rintro rfl
  exact r (g _ m j.ends.2.1).symm

theorem Interval.append (a : Interval K P u v) (p : w ∈ K) (l : w ∉ P) :
    ∃ A B, Three K u v w P A B := by
  obtain ⟨Q,h,t,b⟩ := a.other
  have k : Interval K Q v u :=
    Interval.flip ⟨h,P,a.inside,(union_comm _ _).trans t,fun _ i j => b _ j i⟩
  have n := (t.symm.subset p).resolve_left l
  have s : w ≠ v := fun e => l (e.symm ▸ a.inside.ends.2.1)
  have z : w ≠ u := fun e => l (e.symm ▸ a.inside.ends.1)
  obtain ⟨A,B,i,j,f,g⟩ := k.inside.split n s z
  rw [f] at b t
  refine ⟨A,B,a.inside,i,j,?_,g,?_,by rw [union_assoc,t]⟩
  · intro y q m
    refine (b _ q (.inl m)).resolve_left ?_
    rintro rfl
    exact z (g _ m j.ends.2.1).symm
  intro y m q
  refine (b _ q (.inr m)).resolve_right ?_
  rintro rfl
  exact s (g _ i.ends.1 m).symm

theorem Interval.refine (a : Interval K P u v) : ∃ w A B, Three K u v w P A B := by
  obtain ⟨Q,h,t,b⟩ := a.other
  obtain ⟨w,j,l,r⟩ := inside_point h
  exact ⟨w,a.append (t.subset (.inr j)) (fun i => (b _ i j).elim l r)⟩

theorem Three.realize (t : Three K u v w A B C) (h : OnSphere K) :
    ∃ L : Loop, L.map (spoke 0) = u ∧ L.map (spoke 1) = v ∧ L.map (spoke 2) = w ∧
      L.map '' side 0 1 = A ∧ L.map '' side 1 2 = B ∧ L.map '' side 2 0 = C ∧
      L.map '' cycle = K := by
  obtain ⟨L,i,j,k,r,s,g⟩ := three_arcs t.one t.two t.last t.ab t.bc t.ca
    (t.total.symm ▸ h)
  exact ⟨L,i,j,k,r,s,g,by rw [cycle,image_union,image_union,r,s,g,t.total]⟩

theorem Circle.number (t : Circle K) (h : OnSphere K) (i : u ∈ K) (j : v ∈ K)
    (k : u ≠ v) : ∃ L : Loop, K = L.map '' cycle ∧
      ({u,v} : Set Space) = L.map '' {spoke 0,spoke 1} := by
  obtain ⟨P,Q,a,b,g,m⟩ := t.2 _ i _ j k
  have e : Interval K P u v := ⟨a,Q,b,g,m⟩
  obtain ⟨_,_,_,s⟩ := e.refine
  obtain ⟨L,i,j,_,_,_,_,q⟩ := s.realize h
  exact ⟨L,q.symm,by simp [i,j]⟩

theorem ordered_interval (d : OrdinaryLinks D S) (m : x ∈ S)
    (h : link S x = {u,v}) (e : u ≠ v) :
    Interval (link {p | size p = 1} x) (link D x) u v := by
  obtain ⟨a,b,k,p⟩ := d.edge x m
  have j := h.symm.trans k
  have i : u = a ∨ u = b := j.subset (mem_insert _ _)
  have l : v = a ∨ v = b := j.subset (mem_insert_of_mem _ (mem_singleton _))
  rcases i with rfl|rfl <;> rcases l with rfl|rfl <;>
    first | exact (e rfl).elim | exact p | exact p.flip

theorem OrdinaryLinks.mark (d : OrdinaryLinks D S) (inc : S ⊆ D) : DiskLinks D S := by
  constructor
  · intro x m n
    have c := d.body x m n
    obtain ⟨u,a,v,b,e⟩ := c.1
    obtain ⟨L,k,_⟩ := c.number (unit_link _ _) a b e
    exact ⟨L,k⟩
  · intro x m n T s t
    obtain ⟨u,v,h,e⟩ := pair_marks t
    have g : ({u,v} : Set Space) ⊆ link D x :=
      h.symm.subset.trans (inter_subset_inter_right _ (cone_mono _ s))
    rw [h]
    exact (d.body x m n).number (unit_link _ _)
      (g (mem_insert _ _)) (g (mem_insert_of_mem _ (mem_singleton _))) e
  · intro x n
    obtain ⟨u,v,h,e⟩ := d.edge x n
    obtain ⟨w,A,B,s⟩ := e.refine
    obtain ⟨L,i,j,_,p,_⟩ := s.realize (unit_link _ _)
    exact ⟨L,p.symm,by simp [h,i,j]⟩
  · intro x n T g t k
    obtain ⟨u,v,h,e⟩ := d.edge x n
    obtain ⟨w,j⟩ := Ray.direction t
    have m : w ∈ link T x := j.symm.subset (mem_singleton _)
    have p : w ∈ link D x := ⟨m.1,cone_mono _ g m.2⟩
    have l : w ∉ link S x := by
      intro a
      have z := finite_contact k a.2 m.2
      have b : size w = 1 := m.1
      simp [z,size] at b
    rw [h] at l
    simp only [mem_insert_iff,mem_singleton_iff,not_or] at l
    obtain ⟨A,B,C,s,a⟩ := e.insert p l.1 l.2
    obtain ⟨L,i,b,q,r,o,_⟩ := s.realize (unit_link _ _)
    exact ⟨L,by rw [image_union,r,o,a],by simp [h,i,q],by simpa [link,b] using j⟩
  intro x n I A O i a o e f g k
  obtain ⟨u,h⟩ := i.direction
  obtain ⟨v,j⟩ := o.direction
  obtain ⟨w,m⟩ := a.direction
  have ends : link S x = {u,v} := by
    unfold link directions
    unfold directions at h j
    rw [← f,inter_union_distrib_left,h,j]
    ext; simp [or_comm]
  have b := ordered_interval d n ends (ray_neq i o e h j)
  have p := m.symm.subset (mem_singleton _)
  have q : w ∈ link {z | size z = 1} x := ⟨p.1,g p.2⟩
  have l : w ∉ link D x := by
    intro r
    apply k
    rw [← a.restore,m]
    rintro _ ⟨_,y,t,s,rfl⟩
    cases mem_singleton_iff.mp y
    rcases s.eq_or_lt with z|z
    · rw [← z,zero_smul]
      exact at_origin (inc n)
    exact (scale z).mpr r.2
  obtain ⟨B,C,t⟩ := b.append q l
  obtain ⟨L,i,j',q',_,s,_⟩ := t.rotate.rotate.realize (unit_link _ _)
  exact ⟨L,s.symm,by simp [m,i],by simp [h,j'],by simp [j,q']⟩

theorem Tile.sub (t : Tile D S) : S ⊆ D := by
  obtain ⟨_,_,_,_,_,_,rfl,rfl⟩ := t.param
  exact image_mono (fun _ h => h.1)

/-- Unmarked, ordinary facts about PL disks suffice. -/
structure Triangulation : Prop where
  shell : ∀ D S, Tile D S → Shelling D
  links : ∀ D S, Tile D S → OrdinaryLinks D S

theorem Triangulation.disks (t : Triangulation) : Disks :=
  ⟨t.shell,fun D S p => (t.links D S p).mark p.sub⟩

end Atlas
end
end JFlat.Disk.Unbounded.Shell.Joint.Splice
