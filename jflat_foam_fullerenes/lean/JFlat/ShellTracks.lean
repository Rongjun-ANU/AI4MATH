/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellSections
import JFlat.PathCover

/-! Decompose a closed spatial selector into the patches carrying
each original edge label. This works even for selections that do
not agree across a splice. -/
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
open Spherical.Fixed
variable {A : Tape} {j : ℕ}

theorem Stamped.tail (h : Stamped w ⟨Q::L,R⟩) : Stamped w ⟨L,R⟩ :=
  ⟨h.base,h.labels,fun P m => h.boards P (List.mem_cons_of_mem _ m)⟩

theorem Stamped.flat (h : Stamped w A) (I : Ink) : PL.Polyhedral (region A I) := by
  obtain ⟨L,B⟩ := A
  induction L with
  | nil => exact (fan (h.base.part I).1).1
  | cons Q L ih =>
    have d := (h.boards Q (List.mem_cons_self ..)).drawn
    have i := Board.displayed I (P := Wires) .nil (fun x y => x.join y) d.edges
    have t := Board.displayed I (P := PL.Polyhedral) .empty (fun x y => .join x y) d.faces
    exact .join (.join (ih h.tail) (flat_level t.1 _)) (wall i.1 (Beam.height_pos _))

theorem Stamped.closed (h : Stamped w A) (I : Ink) : IsClosed (region A I) :=
  (PL.Cone.uniform (h.flat I) 0).1.isClosed

theorem labeled {B : Sketch} (u : Uses w B) (m : x ∈ showAt I B) :
    ∃ i : Label w, I i.val ∧ ∀ J : Ink, J i.val → x ∈ showAt J B := by
  obtain ⟨e,a,b,c⟩ := shown.mp m
  exact ⟨⟨_,u e a⟩,b,fun _ d => shown.mpr ⟨e,a,d,c⟩⟩

def locus (A : Tape) (I : Ink) := Beam.domain (A.core I) (A.levels I)

theorem Stamped.source (h : Stamped w A) {v : Space × ℝ} (m : v ∈ locus A I) :
    ∃ i : Label w, I i.val ∧ ∀ J : Ink, J i.val → v ∈ locus A J := by
  obtain ⟨L,B⟩ := A
  induction L with
  | nil =>
    obtain ⟨i,n,b⟩ := labeled h.labels m.1
    exact ⟨i,n,fun j l => ⟨b j l,m.2⟩⟩
  | cons Q L ih =>
    have q := h.boards Q (List.mem_cons_self ..)
    simp only [locus,Tape.core,Tape.levels,arrange,List.map_cons,Beam.domain,Board.read,
      Beam.height,List.length_map] at m ih ⊢
    rcases m with ((m|⟨m,s⟩)|⟨m,s⟩)
    · obtain ⟨i,n,b⟩ := ih h.tail m
      exact ⟨i,n,fun j l => .inl (.inl (b j l))⟩
    · obtain ⟨i,n,b⟩ := labeled q.panel m
      exact ⟨i,n,fun j l => .inl (.inr ⟨b j l,s⟩)⟩
    · obtain ⟨i,n,b⟩ := labeled q.outer m
      exact ⟨i,n,fun j l => .inr ⟨b j l,s⟩⟩

def patchAt (A : Tape) (i : Label w) := region A (· = i.val)

theorem Stamped.point (h : Stamped w A) (m : x ∈ region A I) :
    ∃ i : Label w, I i.val ∧ ∀ J : Ink, J i.val → x ∈ region A J := by
  simp only [region,← Beam.image] at m ⊢
  obtain ⟨v,k,rfl⟩ := m
  obtain ⟨i,l,b⟩ := h.source k
  exact ⟨i,l,fun J m => ⟨v,b J m,rfl⟩⟩

theorem Stamped.read (h : Stamped w A) :
    x ∈ region A I ↔ ∃ i : Label w, I i.val ∧ x ∈ patchAt A i := by
  constructor
  · intro m
    obtain ⟨i,l,b⟩ := h.point m
    exact ⟨i,l,b _ rfl⟩
  · rintro ⟨i,k,v⟩
    obtain ⟨j,e,d⟩ := h.point (I := (· = i.val)) v
    exact d _ (e.symm ▸ k)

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
variable {a b c₀ d e f g h n : ℕ} {R : Sketch} {X Y D E F G H : Set Space}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}

theorem Aligned.locate (h : Aligned R p A) (a : Complete w b₀ p) (s : Stamped w A)
    (o : Run R p A) (i : Label w) (u : x ∈ rimAt R p i) :
    ∃ j : Label w, outer p j = outer p i ∧ x ∈ patchAt A j := by
  have k : edge R i.val ⊆ showAt (single p i) R := by
    intro y m
    obtain ⟨d,b,e,f⟩ := shown.mp m
    exact shown.mpr ⟨d,b,⟨i,e.symm,rfl⟩,f⟩
  obtain ⟨j,⟨v,b,d⟩,m⟩ := s.read.mp (h.rim o (one_class a i) (image_mono k u))
  have eq : v = j := Subtype.ext b
  exact ⟨j,eq ▸ d,m⟩

end
end JFlat.Disk.Unbounded.Shell

/-! Finite local checks for a proposed polygonal seam set. Each
individual label and each elementary pair of joined labels has a
finite connected cover by straight pieces. -/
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
open Spherical.Fixed
variable {A : Tape} {j : ℕ}

variable {Z : Set Space}

inductive Chain : Set Space → Prop
  | basic {S : Set Space} : Straight S → Chain S
  | join {S T : Set Space} : Chain S → Chain T → (S ∩ closure T).Nonempty → Chain (S ∪ T)

theorem Chain.connected (h : Chain S) : IsPreconnected S := by
  induction h with
  | @basic S h =>
    rw [isPreconnected_closed_iff]
    rintro A B i j k ⟨x,m,n⟩ ⟨y,l,r⟩
    have c : Continuous (ray x y) := by unfold ray; fun_prop
    have u : ray x y '' Icc (0:ℝ) 1 ⊆ S := by
      rintro _ ⟨s,q,rfl⟩
      exact h _ m _ l _ q
    obtain ⟨z,a,b⟩ := isPreconnected_closed_iff.mp (isPreconnected_Icc.image _ c.continuousOn)
      A B i j (u.trans k) ⟨x,⟨0,⟨le_rfl,zero_le_one⟩,by simp [ray]⟩,n⟩
      ⟨y,⟨1,⟨zero_le_one,le_rfl⟩,by simp [ray]⟩,r⟩
    exact ⟨z,u a,b⟩
  | @join S T _ _ m h k =>
    obtain ⟨x,i,j⟩ := m
    have e : S ∪ T = S ∪ insert x T := by simp [i]
    rw [e]
    exact h.union x i (mem_insert _ _)
      (k.subset_closure (subset_insert _ _) (insert_subset j subset_closure))

def site (A : Tape) (Z : Set Space) (i : Label w) := patchAt A i \ Z

structure Links (w : Web) (p : Path) (A : Tape) (Z : Set Space) : Prop where
  visible : ∀ i : Label w, (site A Z i).Nonempty
  local_join : ∀ i j : Label w, i = j ∨ linked w p i j → Chain (site A Z i ∪ site A Z j)
  overlap : ∀ i j : Label w, (site A Z i ∩ site A Z j).Nonempty → outer p i = outer p j

def endsAt (t : Track w p) (i : Label w) :=
  match t with
  | .inl u => u = i
  | .inr j => i.val ∈ (band j).ends

def footprint (A : Tape) (Z : Set Space) (t : Track w p) :=
  ⋃ i : {i : Label w // endsAt t i}, site A Z i.val

theorem on_track {t : Track w p} {i : Label w} (m : endsAt t i) :
    outer p i = Quot.mk (Touches w p) t := by
  cases t with
  | inl u =>
    change u = i at m
    rw [m]; rfl
  | inr j => exact Quot.sound (.attached i j m)

theorem first_track (a : Complete w b₀ p) (t : Track w p) :
    ∃ i : Label w, endsAt t i ∧ ∀ j, endsAt t j → i = j ∨ linked w p i j := by
  cases t with
  | inl u => exact ⟨u,rfl,fun _ m => .inl m⟩
  | inr j =>
    refine ⟨a.first j,List.mem_cons_self ..,?_⟩
    intro i h
    rcases List.mem_cons.mp h with m|m
    · exact .inl (Subtype.ext m.symm)
    · exact .inr ((a.same_piece _).mpr ⟨j,List.mem_map.mpr ⟨_,m,rfl⟩⟩)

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
variable {a b c₀ d e f g h n : ℕ} {R : Sketch} {X Y D E F G H : Set Space}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}
open Spherical.Fixed
variable {A : Tape} {j : ℕ}

variable {Z : Set Space}

theorem foot_iff {t : Track w p} :
    x ∈ footprint A Z t ↔ ∃ i : Label w, endsAt t i ∧ x ∈ site A Z i := by
  rw [footprint,mem_iUnion]
  exact ⟨fun ⟨i,m⟩ => ⟨i.val,i.property,m⟩,fun ⟨i,h,m⟩ => ⟨⟨i,h⟩,m⟩⟩

theorem Links.connected (l : Links w p A Z) (a : Complete w b₀ p) (t : Track w p) :
    IsConnected (footprint A Z t) := by
  obtain ⟨i,k,b⟩ := first_track a t
  obtain ⟨x,m⟩ := l.visible i
  refine ⟨⟨x,foot_iff.mpr ⟨i,k,m⟩⟩,?_⟩
  have e : footprint A Z t = ⋃ j : {j : Label w // endsAt t j}, site A Z i ∪ site A Z j.val := by
    apply Subset.antisymm
    · exact iUnion_mono fun _ => subset_union_right
    · exact iUnion_subset fun j => union_subset (fun _ h => foot_iff.mpr ⟨i,k,h⟩)
        (fun _ h => foot_iff.mpr ⟨_,j.property,h⟩)
  rw [e]
  exact isPreconnected_iUnion ⟨x,mem_iInter.mpr fun j => .inl m⟩
    (fun j => (l.local_join i j.val (b _ j.property)).connected)

theorem Stamped.relative (s : Stamped w A) (t : Track w p) :
    (region A all \ Z) ∩ closure (footprint A Z t) ⊆ footprint A Z t := by
  let _ : Finite (Label w) := (List.finite_toSet (edges w)).to_subtype
  let V := ⋃ j : {j : Label w // endsAt t j}, patchAt A j.val
  have cl : IsClosed V := isClosed_iUnion_of_finite fun j => s.closed _
  have sub : footprint A Z t ⊆ V := iUnion_mono fun _ => sdiff_subset
  rintro x ⟨m,h⟩
  obtain ⟨i,b⟩ := mem_iUnion.mp (closure_minimal sub cl h)
  exact mem_iUnion.mpr ⟨i,b,m.2⟩

def Links.cover (l : Links w p A Z) (a : Complete w b₀ p) (s : Stamped w A) :
    TrackCover w p (region A all \ Z) where
  part := footprint A Z
  cover := by
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨h,m⟩
      obtain ⟨i,_,k⟩ := s.read.mp h
      exact ⟨.inl i,foot_iff.mpr ⟨i,rfl,k,m⟩⟩
    · rintro ⟨t,h⟩
      obtain ⟨i,k,b,m⟩ := foot_iff.mp h
      exact ⟨region_sub A _ b,m⟩
  connected := l.connected a
  closed := s.relative
  contacts := by
    intro i j h
    cases h with
    | attached u v r =>
      obtain ⟨x,m⟩ := l.visible u
      exact ⟨x,foot_iff.mpr ⟨u,rfl,m⟩,foot_iff.mpr ⟨u,r,m⟩⟩
  overlaps := by
    rintro t u ⟨x,h,k⟩
    obtain ⟨i,b,m⟩ := foot_iff.mp h
    obtain ⟨j,c,n⟩ := foot_iff.mp k
    exact (on_track b).symm.trans ((l.overlap i j ⟨x,m,n⟩).trans (on_track c))

theorem Links.at_label (l : Links w p A Z) (a : Complete w b₀ p) (s : Stamped w A)
    {i : Label w} (m : x ∈ site A Z i) (h : x ∈ region A all \ Z) :
    (l.cover a s).components (outer p i) = atom h :=
  (l.cover a s).components_at (.inl i) (foot_iff.mpr ⟨i,rfl,m⟩)

end
end JFlat.Disk.Unbounded.Shell

/-! A seam point is approached by the three labels at a boundary
vertex or an actual ridge of a move. These tests use no colors. -/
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
open Spherical.Fixed
variable {A : Tape} {j : ℕ}

variable {Z : Set Space}

def Adjacent (w : Web) (p : Path) (A : Tape) (Z : Set Space) :=
  ∀ x ∈ Z, ∃ v ∈ w ++ p.flatMap seams, ∀ e ∈ labels v,
    ∃ i : Label w, i.val = e ∧ x ∈ closure (site A Z i)

theorem pigment_on_ridge (a : Complete w b₀ p) (t : Tait w (hue c))
    (b : Passes p (hue c)) {u : Vertex} (h : u ∈ w ++ p.flatMap seams) (hk : k < 3) :
    ∃ i ∈ labels u, hue c i = k := by
  have j : Tait (w ++ p.flatMap seams) (hue c) := by
    intro v m
    rcases List.mem_append.mp m with l|l
    · exact t v l
    obtain ⟨z,q,d⟩ := List.mem_flatMap.mp l
    exact (a.propagate t b z q).1 v d
  have r := j u h
  dsimp only at r
  simp [labels]
  omega

namespace Links

variable (l : Links w p A Z) (a : Complete w b₀ p) (s : Stamped w A)
    {g : Components (region A all \ Z) → ℕ}

theorem at_site (h : (l.cover a s).Matches c g) {i : Label w}
    (m : x ∈ region A all \ Z) (b : x ∈ site A Z i) : g (atom m) = hue c i.val := by
  rw [← l.at_label a s b m]
  exact h i

theorem reads (h : (l.cover a s).Matches c g) (m : x ∈ region A all \ Z) (k : ℕ) :
    x ∈ sectionSet A c k ↔ g (atom m) ≠ k := by
  rw [sectionSet,s.read]
  constructor
  · rintro ⟨i,f,b⟩
    rw [l.at_site a s h m (i:=i) ⟨b,m.2⟩]
    exact f
  · intro r
    obtain ⟨i,_,b⟩ := s.read.mp m.1
    refine ⟨i,?_,b⟩
    rwa [l.at_site a s h m (i:=i) ⟨b,m.2⟩] at r

theorem unique (h : (l.cover a s).Matches c g) {f} (q : (l.cover a s).Matches c f) :
    f = g := by
  funext C
  obtain ⟨i,rfl⟩ := (l.cover a s).boundary a C
  exact (q i).trans (h i).symm

theorem valid (t : Tait w (hue c)) (h : (l.cover a s).Matches c g) :
    Passes p (hue c) := ((l.cover a s).extension a t).mpr ⟨g,h,fun _ => l.unique a s h⟩

theorem bounded (t : Tait w (hue c)) (h : (l.cover a s).Matches c g) (C) : g C < 3 := by
  obtain ⟨i,rfl⟩ := (l.cover a s).boundary a C
  rw [h i]
  obtain ⟨u,r,m⟩ := edge_iff.mp i.property
  have k := t u r
  simp [labels] at m
  rcases m with j|j|j <;> rw [j]
  · exact k.1
  · exact k.2.1
  · exact k.2.2.1

theorem near (d : Adjacent w p A Z) (t : Tait w (hue c))
    (h : (l.cover a s).Matches c g) (m : x ∈ Z) (hk : k < 3) :
    x ∈ nearColor g k := by
  obtain ⟨v,r,b⟩ := d x m
  obtain ⟨j,e,q⟩ := pigment_on_ridge a t (l.valid a s t h) r hk
  obtain ⟨i,l',n⟩ := b _ e
  apply closure_mono _ n
  intro y u
  have f : y ∈ region A all \ Z := ⟨region_sub A _ u.1,u.2⟩
  exact ⟨f,(l.at_site a s h f u).trans ((congrArg (hue c) l').trans q)⟩

end Links
end
end JFlat.Disk.Unbounded.Shell
