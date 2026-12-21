/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellMoves

/-! Track all labels through a splice. The image includes circles
which no longer occur at a vertex of the lower web. -/
namespace JFlat.Disk.Unbounded
open Exhaust Cells

theorem rep_idem (l : Pairs) (i : ℕ) : rep l (rep l i) = rep l i :=
  rep_color (rep_equal l) i

variable {w v vs used rest : Web} {z : Patch} {loose : List ℕ}

theorem used_edges (o : Occurrences vs used) : edges used ⊆ edges vs := by
  apply occ_edges
  induction o with
  | empty => exact .empty
  | @next x y xs ys order _ ih =>
    refine .next ?_ ih
    rcases order with rfl|rfl|rfl
    · exact .inl rfl
    · exact .inr (.inr rfl)
    · exact .inr (.inl rfl)

theorem sector_ports (s : sectors z = some vs) :
    edges vs ⊆ z.r ++ z.x ∧
    ∀ j, j ∈ z.x ↔ j ∈ edges (hub z) ∨ ∃ d ∈ strands z, j = d.1 ∨ j = d.2 := by
  unfold sectors at s
  split at s <;> simp_all [List.subset_def,edge_iff,labels,hub,strands] <;> grind

theorem splice_labels (eq : spliceAll z rest = (v,loose)) (i : ℕ) :
    i ∈ edges v ++ loose ↔
      (∃ j ∈ edges (rest ++ hub z), rep (strands z) j = i) ∨
      ∃ d ∈ strands z, rep (strands z) d.1 = i := by
  cases eq.symm
  let m := rep (strands z)
  let lower := (rest ++ hub z).map fun t => (m t.1,m t.2.1,m t.2.2)
  have at_node : i ∈ edges lower ↔ ∃ j ∈ edges (rest ++ hub z), m j = i := by
    constructor
    · intro p
      obtain ⟨q,hq,k⟩ := edge_iff.mp p
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hq
      simp only [labels,List.mem_cons,List.not_mem_nil,or_false] at k
      rcases k with rfl|rfl|rfl <;> exact ⟨_,edge_iff.mpr ⟨_,ht,by simp [labels]⟩,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      obtain ⟨t,ht,k⟩ := edge_iff.mp hj
      refine edge_iff.mpr ⟨_,List.mem_map.mpr ⟨_,ht,rfl⟩,?_⟩
      simp only [labels,List.mem_cons,List.not_mem_nil,or_false] at k ⊢
      rcases k with rfl|rfl|rfl <;> simp
  rw [List.mem_append,← at_node]
  simp only [List.mem_filter,List.mem_eraseDups,List.mem_map,
    Bool.not_eq_true',Bool.eq_false_iff,ne_eq,List.contains_iff_mem]
  unfold lower m
  tauto

theorem Step.survivors (s : Step w z v loose) (i : ℕ) :
    i ∈ edges v ++ loose ↔ ∃ j ∈ edges w, j ∉ z.r ∧ rep (strands z) j = i := by
  obtain ⟨vs,used,rest,sec,perm,occ,apart,eq⟩ := s.cut
  obtain ⟨all,ports⟩ := sector_ports sec
  have top {j} (m : j ∈ z.x) : j ∈ edges w := s.labels.1 (List.mem_append_right _ m)
  rw [splice_labels eq]
  constructor
  · rintro (⟨j,hj,g⟩|⟨d,hd,g⟩)
    · obtain ⟨u,hu,y⟩ := edge_iff.mp hj
      rcases List.mem_append.mp hu with a|a
      · exact ⟨j,edge_iff.mpr ⟨u,perm.mem_iff.mpr (List.mem_append_right _ a),y⟩,
          apart _ a _ y,g⟩
      · have m := (ports j).mpr (.inl (edge_iff.mpr ⟨_,a,y⟩))
        exact ⟨j,top m,s.apart _ m,g⟩
    · have m := (ports d.1).mpr (.inr ⟨d,hd,.inl rfl⟩)
      exact ⟨d.1,top m,s.apart _ m,g⟩
  · rintro ⟨j,hj,out,rfl⟩
    obtain ⟨u,hu,y⟩ := edge_iff.mp hj
    rcases List.mem_append.mp (perm.mem_iff.mp hu) with a|a
    · have m := (List.mem_append.mp (all (used_edges occ (edge_iff.mpr ⟨_,a,y⟩)))).resolve_left out
      rcases (ports j).mp m with q|⟨d,hd,rfl|rfl⟩
      · obtain ⟨t,ht,k⟩ := edge_iff.mp q
        exact .inl ⟨j,edge_iff.mpr ⟨_,List.mem_append_right _ ht,k⟩,rfl⟩
      · exact .inr ⟨d,hd,rfl⟩
      · exact .inr ⟨d,hd,rep_equal _ _ hd⟩
    · exact .inl ⟨j,edge_iff.mpr ⟨_,List.mem_append_left _ a,y⟩,rfl⟩

theorem Step.terminal (s : Step w z [] [z.cap]) (j : ℕ)
    (hj : j ∈ edges w) (out : j ∉ z.r) : rep (strands z) j = z.cap := by
  have m := (s.survivors _).mpr ⟨j,hj,out,rfl⟩
  simpa [edges] using m

end JFlat.Disk.Unbounded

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
variable {a b c₀ d e f g h n : ℕ} {R : Sketch} {X Y D E F G H : Set Space}

variable {P Q : Board} {A B : Sketch} {I : Ink} {L : List Board}

def Fused (z : Patch) (I : Ink) :=
  ∀ i j : ℕ, rep (strands z) i = rep (strands z) j → (I i ↔ I j)

theorem Proper.fused (p : Proper z c) (k : ℕ) : Fused z (retain c k) := by
  have ok : strands z ⊆ joins z := by
    obtain ⟨q,m,_⟩ := p.colors
    unfold model at m
    split at m <;> simp_all [strands,joins,List.subset_def]
  intro i j e
  have h := (rep_iff _ _ _).mp e (hue c) (fun a d => p.agree a (ok d))
  simp [retain,h]

def arrange (I : Ink) (L : List Board) := L.map (fun Q => Q.read I)

end
end JFlat.Disk.Unbounded.Shell

/-! The next drawing is computed by relabeling the surviving arcs.
All comparisons are between subsets of the unit sphere. -/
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
variable {a b c₀ d e f g h n : ℕ} {R : Sketch} {X Y D E F G H : Set Space}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}

def edge (R : Sketch) (i : ℕ) := showAt (· = i) R

def outside (R : Sketch) (l : List ℕ) := R.filter fun e => e.1 ∉ l

def push (z : Patch) (R : Sketch) : Sketch :=
  R.map fun e => (rep (strands z) e.1,e.2)

def Curves (R : Sketch) := ∀ e ∈ R, Wires e.2 ∧ OnSphere e.2
def Uses (w : Web) (R : Sketch) := ∀ e ∈ R, e.1 ∈ edges w

theorem Curves.part (d : Curves R) (I : Ink) : Wires (showAt I R) ∧ OnSphere (showAt I R) :=
  Board.displayed I (P := Wires) .nil (fun x y => x.join y) d

theorem Curves.arc (d : Curves R) (e : ℕ) : Wires (edge R e) ∧ OnSphere (edge R e) := d.part _

theorem Curves.outside (d : Curves R) (l : List ℕ) : Curves (Shell.outside R l) :=
  fun _ h => d _ (List.mem_filter.mp h).1

theorem Curves.push (d : Curves R) (z : Patch) : Curves (Shell.push z R) := by
  intro e h
  obtain ⟨r,m,rfl⟩ := List.mem_map.mp h
  exact d r m

theorem Curves.add (d : Curves R) (g : Wires S ∧ OnSphere S) (i : ℕ) :
    Curves ((i,S)::R) := by
  intro e h
  rcases List.mem_cons.mp h with rfl|h
  · exact g
  · exact d _ h

theorem show_push (z : Patch) (R : Sketch) (I : Ink) :
    showAt I (push z R) = showAt (I ∘ rep (strands z)) R := by
  ext x
  rw [shown,shown]
  constructor
  · rintro ⟨e,h,l,t⟩
    obtain ⟨r,m,rfl⟩ := List.mem_map.mp h
    exact ⟨r,m,l,t⟩
  · rintro ⟨r,h,l,t⟩
    exact ⟨_,List.mem_map_of_mem h,l,t⟩

def tags (R : Sketch) (l : List ℕ) := l.map fun i => (i,edge R i)

theorem by_tags (R : Sketch) (l : List ℕ) (I : Ink) :
    showAt I (tags R l ++ outside R l) = showAt I R := by
  ext x
  rw [shown,shown]
  constructor
  · rintro ⟨e,h,t,m⟩
    rcases List.mem_append.mp h with i|i
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp i
      obtain ⟨f,u,q,r⟩ := shown.mp m
      exact ⟨f,u,q.symm ▸ t,r⟩
    · exact ⟨e,(List.mem_filter.mp i).1,t,m⟩
  · rintro ⟨e,h,t,m⟩
    by_cases y : e.1 ∈ l
    · refine ⟨(e.1,edge R e.1),List.mem_append_left _ (List.mem_map_of_mem y),t,?_⟩
      exact shown.mpr ⟨e,h,rfl,m⟩
    · exact ⟨_,List.mem_append_right _ (List.mem_filter.mpr ⟨h,decide_eq_true y⟩),t,m⟩

theorem by_curves (d : Curves R) (l : List ℕ) : Curves (tags R l ++ outside R l) := by
  intro e m
  rcases List.mem_append.mp m with u|u
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp u
    exact d.arc i
  · exact d.outside l _ u

end
end JFlat.Disk.Unbounded.Shell

/-! A simple facial disk is specified before any coloring. An exterior
edge that enters the closed disk must be at the corner of its own
sector. Nonadjacent sides are disjoint. -/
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
variable {a b c₀ d e f g h n : ℕ} {R : Sketch} {X Y D E F G H : Set Space}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}

def corners (z : Patch) := (sectors z).getD []

structure FlatPanel (D : Set Space) : Prop where
  flat : PL.Polyhedral D
  unit : OnSphere D
  tree : CellTree D

structure Facial (R : Sketch) (z : Patch) (D : Set Space) : Prop extends FlatPanel D where
  sides : ∀ i ∈ z.r, edge R i ⊆ D ∧ CellTree (edge R i)
  simple : ∀ i ∈ z.r, ∀ j ∈ z.r, i ≠ j → ∀ x ∈ edge R i, x ∈ edge R j →
    ∃ r ∈ corners z, (i = r.1 ∧ j = r.2.2) ∨ (i = r.2.2 ∧ j = r.1)
  empty : ∀ t ∈ R, t.1 ∉ z.r → ∀ x ∈ t.2, x ∈ D →
    ∃ r ∈ corners z, t.1 = r.2.1 ∧ x ∈ edge R r.1 ∧ x ∈ edge R r.2.2

theorem Facial.touch (j : Facial R z D) {B : Sketch}
    (p : ∀ r ∈ corners z, edge R r.1 ∩ edge R r.2.2 ⊆ showAt (· = r.2.1) B) :
    Lands (outside R z.r) D B := by
  intro t m x hx
  obtain ⟨l,k⟩ := List.mem_filter.mp m
  obtain ⟨r,u,e,a,b⟩ := j.empty t l (of_decide_eq_true k) x hx.1 hx.2
  rw [e]
  exact p r u ⟨a,b⟩

theorem Facial.bigon (j : Facial R ⟨[e,f],[a,b],n⟩ D) :
    Bigon (outside R [e,f]) a b (edge R e) (edge R f) D := by
  have i := j.sides e (by simp)
  refine ⟨j.tree,i.2,i.1,(j.sides f (by simp)).1,j.touch ?_⟩
  intro r hr
  simp [corners,sectors] at hr
  rcases hr with rfl|rfl <;> simp [showAt,select,Set.subset_def]
  grind

theorem Facial.triangle (j : Facial R ⟨[e,f,g],[a,b,c₀],n⟩ D) :
    Triangle (outside R [e,f,g]) a b c₀ (edge R e) (edge R f) (edge R g) D := by
  have i := j.sides e (by simp)
  have k := j.sides f (by simp)
  refine ⟨j.tree,i.2,k.2,i.1,k.1,(j.sides g (by simp)).1,j.touch ?_⟩
  intro r hr
  simp [corners,sectors] at hr
  rcases hr with rfl|rfl|rfl <;> simp [showAt,select,Set.subset_def] <;> grind

theorem Facial.square (j : Facial R ⟨[e,f,g,h],[a,b,c₀,d],n⟩ D)
    (nd : [e,f,g,h].Nodup) :
    Square (outside R [e,f,g,h]) a b c₀ d (edge R e) (edge R f) (edge R g) (edge R h) D := by
  have i := j.sides e (by simp)
  have k := j.sides g (by simp)
  refine ⟨j.tree,i.2,k.2,?_,i.1,(j.sides f (by simp)).1,k.1,(j.sides h (by simp)).1,j.touch ?_⟩
  · simp at nd
    apply Set.disjoint_left.mpr
    intro x ex gx
    obtain ⟨r,u,v⟩ := j.simple e (by simp) g (by simp) (by tauto) x ex gx
    simp [corners,sectors] at u
    rcases u with rfl|rfl|rfl|rfl <;> simp at v <;> grind
  · intro r hr
    simp [corners,sectors] at hr
    rcases hr with rfl|rfl|rfl|rfl <;> simp [showAt,select,Set.subset_def] <;> grind

end
end JFlat.Disk.Unbounded.Shell

/-! A facial cut needs only a disk on the current drawing. The optional
initial smoothing also supplies the two wings of an edge neighborhood.
We distinguish the four stub occurrences until after the splice. -/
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
variable {a b c₀ d e f g h n : ℕ} {R : Sketch} {X Y D E F G H : Set Space}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}

def removeRim (R : Sketch) (z : Patch) (D : Set Space) : Board :=
  let A := outside R z.r
  let L := edge R
  match z.r,z.x with
  | [e,f],[a,_] => two A a e f (L e) (L f) D
  | [e,f,g],[a,_,c] => three A a c e f g (L e) (L f) (L g) D
  | [e,f,g,h],[a,_,c,_] => four A a c e f g h (L e) (L f) (L g) (L h) D
  | _,_ => ⟨[],[],[]⟩

inductive Cut : Sketch → Patch → Board → Prop
  | face {R : Sketch} {z : Patch} {D : Set Space} (h : z.r.length ≠ 1)
      (p : Facial R z D) : Cut R z (removeRim R z D)
  | zip {R : Sketch} {a d b c₀ e n : ℕ} {A B C D X Y G H U : Set Space}
      (p : Zip R a d b c₀ X Y (A ∪ D) (B ∪ C) G H U)
      (j : Wires X ∧ OnSphere X) (k : Wires Y ∧ OnSphere Y)
      (s : PL.Polyhedral G ∧ OnSphere G) (t : PL.Polyhedral H ∧ OnSphere H)
      (away : ∀ i ∈ R, i.1 ≠ e) :
      Cut ((a,A)::(d,D)::(b,B)::(c₀,C)::(e,U)::R)
        ⟨[e],[a,d,b,c₀],n⟩ (wings R a b e X Y (A ∪ D) (B ∪ C) G H U)

structure Features (R : Sketch) (z : Patch) (Q : Board) : Prop where
  move : Move z Q
  drawn : Q.Drawn
  curves : Curves Q.inner
  survive : ∀ i ∈ Q.inner, i.1 ∈ z.x ∨ ∃ e ∈ R, i.1 = e.1 ∧ e.1 ∉ z.r
  boundary : ∀ I, (z.r.length = 1 → Fused z I) → showAt I Q.outer = showAt I R

theorem remnant {i} {l : List ℕ} (m : i ∈ outside R l) :
    ∃ e ∈ R, i.1 = e.1 ∧ e.1 ∉ l :=
  ⟨i,(List.mem_filter.mp m).1,rfl,of_decide_eq_true (List.mem_filter.mp m).2⟩

theorem face_spec {vs : Web} (j : Facial R z D) (d : Curves R) (noZip : z.r.length ≠ 1)
    (m : sectors z = some vs) (nd : z.r.Nodup) : Features R z (removeRim R z D) := by
  obtain ⟨r,l,n⟩ := z
  dsimp at noZip m nd
  unfold sectors at m
  split at m
  · simp_all
  · rename_i e f a b r₁ r₂
    dsimp only at r₁ r₂
    subst r l
    refine ⟨.bigon j.bigon,⟨by_curves d [e,f],?_⟩,
      (d.outside _).add (d.arc e) a,?_,fun I _ => by_tags R [e,f] I⟩
    · simpa [removeRim,two] using (show PL.Polyhedral D ∧ OnSphere D from ⟨j.flat,j.unit⟩)
    · intro i u
      rcases List.mem_cons.mp u with rfl|k
      · exact .inl (by simp)
      · exact .inr (remnant k)
  · rename_i e f g a b c r₁ r₂
    dsimp only at r₁ r₂
    subst r l
    refine ⟨.triangle j.triangle,⟨by_curves d [e,f,g],?_⟩,
      ((d.outside _).add (d.arc f) c).add (d.arc e) a,?_,
      fun I _ => by_tags R [e,f,g] I⟩
    · simpa [removeRim,three] using (show PL.Polyhedral D ∧ OnSphere D from ⟨j.flat,j.unit⟩)
    · intro i u
      rcases List.mem_cons.mp u with rfl|k
      · exact .inl (by simp)
      rcases List.mem_cons.mp k with rfl|k
      · exact .inl (by simp)
      · exact .inr (remnant k)
  · rename_i e f g h a b c d₀ r₁ r₂
    dsimp only at r₁ r₂
    subst r l
    refine ⟨.square (j.square nd),⟨by_curves d [e,f,g,h],?_⟩,
      ((d.outside _).add (d.arc g) c).add (d.arc e) a,?_,
      fun I _ => by_tags R [e,f,g,h] I⟩
    · simpa [removeRim,four] using (show PL.Polyhedral D ∧ OnSphere D from ⟨j.flat,j.unit⟩)
    · intro i u
      rcases List.mem_cons.mp u with rfl|k
      · exact .inl (by simp)
      rcases List.mem_cons.mp k with rfl|k
      · exact .inl (by simp)
      · exact .inr (remnant k)
  · contradiction

end
end JFlat.Disk.Unbounded.Shell

/-! Derive label validity and the common boundary of consecutive
moves. The two copies of a stub can have different labels before
a smoothing. The uncolored web and every compatible subweb agree. -/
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
variable {a b c₀ d e f g h n : ℕ} {R : Sketch} {X Y D E F G H : Set Space}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}

theorem Curves.tail {l : ℕ × Set Space} (u : Curves (l::R)) : Curves R :=
  fun i m => u i (List.mem_cons_of_mem _ m)

theorem Curves.head {l : ℕ × Set Space} (u : Curves (l::R)) : Wires l.2 ∧ OnSphere l.2 :=
  u _ (List.mem_cons_self ..)

theorem pairs {i j : ℕ × Set Space} (p : Wires i.2 ∧ OnSphere i.2)
    (q : Wires j.2 ∧ OnSphere j.2) : Wires (i.2 ∪ j.2) ∧ OnSphere (i.2 ∪ j.2) :=
  ⟨p.1.join q.1,p.2.union q.2⟩

theorem Cut.facts {loose : List ℕ} (d : Cut R z Q) (s : Step w z v loose)
    (u : Curves R) : Features R z Q := by
  cases d with
  | face h j =>
    obtain ⟨_,_,_,m,_⟩ := s.cut
    exact face_spec j u h m s.rim
  | @zip R a d b c₀ e n A B C D X Y G H U p j k o t l =>
    have rest := u.tail.tail.tail.tail.tail
    have first := pairs u.head u.tail.head
    have second := pairs u.tail.tail.head u.tail.tail.tail.head
    refine ⟨.zip p,⟨((u.tail.tail.tail.tail.add second b).add first a),?_⟩,
       (rest.add k b).add j a,?_,?_⟩
    · simpa [wings] using And.intro o t
    · intro i h
      rcases List.mem_cons.mp h with rfl|h
      · exact Or.inl (by simp)
      rcases List.mem_cons.mp h with rfl|h
      · exact Or.inl (by simp)
      · exact Or.inr ⟨i,by simp [h],rfl,by simpa using l i h⟩
    · intro I r
      have f := r rfl
      have m := f a d (rep_equal _ (a,d) (by simp [strands]))
      have q := f b c₀ (rep_equal _ (b,c₀) (by simp [strands]))
      ext x
      simp [showAt,select,wings]
      tauto

variable {loose : List ℕ}

theorem Features.available (j : Features R z Q) (u : Uses w R) (s : Step w z v loose)
    (i : ℕ × Set Space) (t : i ∈ Q.inner) : i.1 ∈ edges w ∧ i.1 ∉ z.r := by
  rcases j.survive i t with h|⟨a,m,e,k⟩
  · exact ⟨s.labels.1 (List.mem_append_right _ h),s.apart _ h⟩
  · rw [e]
    exact ⟨u a m,k⟩

theorem Features.next (j : Features R z Q) (u : Uses w R) (s : Step w z v []) :
    Uses v (push z Q.inner) := by
  intro i t
  obtain ⟨b,k,rfl⟩ := List.mem_map.mp t
  obtain ⟨m,n⟩ := j.available u s b k
  simpa using (s.survivors _).mpr ⟨b.1,m,n,rfl⟩

theorem Features.last (j : Features R z Q) (u : Uses w R) (s : Step w z [] [z.cap])
    (i : ℕ × Set Space) (t : i ∈ Q.inner) : rep (strands z) i.1 = z.cap :=
  s.terminal i.1 (j.available u s i t).1 (j.available u s i t).2

end
end JFlat.Disk.Unbounded.Shell
