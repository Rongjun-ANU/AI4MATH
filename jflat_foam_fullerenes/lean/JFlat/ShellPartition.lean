/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellGluing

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
variable {a b c₀ d e f g h n : ℕ} {R : Sketch}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}
open Spherical.Fixed
variable {A : Tape} {j : ℕ}
variable {Z : Set Space}

open Roots
variable {B C V W M : Set Space} {r t : ℝ} {P G : Sketch} {J K : Ink}
variable {N : Tape} {l : List ℕ}

/-- A sequence of planar cuts. Successive drawings use the actual
computed splice, including the names of the identified ports. -/
inductive Route : Web → Bool → Path → Sketch → Set Space → Prop
  | fill {w : Web} {z : Patch} {b : Bool} {R : Sketch} {Q : Board} {V M : Set Space} (zip : (z.r.length == 1) = b) (nz : z.cap ≠ 0)
      (last : Step w z [] [z.cap]) (face : Mosaic w R z Q V M ∅) : Route w b [z] R V
  | add {w v : Web} {z : Patch} {b : Bool} {R : Sketch} {Q : Board} {V W M : Set Space} {p : Path} (zip : (z.r.length == 1) = b) (nc : z.cap = 0)
      (step : Step w z v []) (face : Mosaic w R z Q V M W)
      (tail : Route v false p (push z Q.inner) W) : Route w b (z::p) R V

structure StackProof (w : Web) (b : Bool) (p : Path) (R : Sketch)
    (A : Tape) (V Z : Set Space) : Prop extends Realization w b p R A where
  graph : Strands w R V
  parts : Division w p R A V Z ((p.length : ℝ)+1)

theorem StackProof.last (zip : (z.r.length == 1) = b₀) (nz : z.cap ≠ 0)
    (s : Step w z [] [z.cap]) (d : Curves R) (u : Uses w R) (m : Mosaic w R z Q V M ∅) :
    StackProof w b₀ [z] R (addLevel Q ⟨[],push z Q.inner⟩) V (branch 1 ∅ M V) := by
  have j := m.cut.facts s d
  let G := push z Q.inner
  let T : Tape := ⟨[],G⟩
  have q : ∀ e ∈ G, e.1 = z.cap := by
    intro e a
    obtain ⟨g,k,rfl⟩ := List.mem_map.mp a
    exact j.last u s g k
  have dg := j.curves.push z
  have o : Growth w [] z [] R Q T V M ∅ ∅ 1 :=
    ⟨⟨_,s⟩,d,m,single_cap dg q,TraceLabels.bottom G,by simp [T]⟩
  have f := dg.part all
  have e : Uses w G := fun x h => (q x h).symm ▸ s.labels.2.1 (by simp)
  have k : Stamped w (addLevel Q T) :=
    ⟨dg,e,by simpa [addLevel,T] using m.cut.mark u s d⟩
  refine ⟨⟨.fill zip nz s,d,k,?_,?_⟩,m.graph,?_⟩
  · exact fun I t => j.boundary I (fun _ => o.fused t)
  · refine ⟨rfl,.add (j.drawn.valid j.move.full) (relabel z _ (plain z)) (.empty f.1 f.2),
      j.boundary all (fun _ => plain z),?_⟩
    intro c v k hk
    have y := v z (by simp)
    have a := j.move.computes y hk
    have t := dg.part (retain c k)
    refine ⟨.add (j.drawn.valid a.1) (relabel z _ (y.fused k)) (.empty t.1 t.2),
      j.boundary _ (fun _ => y.fused k),?_⟩
    simp only [addLevel,Tape.core,Tape.levels,arrange,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,a.2,← relabel z Q.inner (y.fused k),last_count j u s y k,
      totalChange,capLabels,beq_iff_eq,nz,↓reduceIte,kept_cons,kept_nil]
    ring
  · simpa only [List.length_singleton,Nat.cast_one] using o.division

theorem StackProof.above (zip : (z.r.length == 1) = b₀) (nc : z.cap = 0)
    (s : Step w z v []) (d : Curves R) (u : Uses w R) (m : Mosaic w R z Q V M W)
    (E : StackProof v false p (push z Q.inner) A W Z) :
    StackProof w b₀ (z::p) R (addLevel Q A) V (branch ((p.length : ℝ)+1) Z M V) := by
  have j := m.cut.facts s d
  have t := E.layers
  have o : Growth w v z p R Q A V M W Z ((p.length : ℝ)+1) :=
    ⟨⟨_,s⟩,d,m,E.parts,E.graph.track E.marked E.path,by rw [t.length]⟩
  refine ⟨⟨.add zip nc s E.path,d,E.marked.add (m.cut.mark u s d) (by simpa using s.labels.2.1),
      fun I k => j.boundary I (fun _ => o.fused k),?_⟩,m.graph,?_⟩
  · refine ⟨by simp [addLevel,t.length],
      .add (j.drawn.valid j.move.full) ((relabel z _ (plain z)).trans t.outer.symm) t.full,
      j.boundary all (fun _ => plain z),?_⟩
    intro c g k hk
    have y := g z (by simp)
    have a := j.move.computes y hk
    obtain ⟨f,b,h⟩ := t.sections c (fun i u => g i (List.mem_cons_of_mem _ u)) k hk
    refine ⟨.add (j.drawn.valid a.1) ((relabel z _ (y.fused k)).trans b.symm) f,
      j.boundary _ (fun _ => y.fused k),?_⟩
    change Sweep.euler (cone (A.core (retain c k))) +
      ((Q.read (retain c k)).gain + ((A.levels (retain c k)).map Beam.gain).sum) = _
    rw [add_left_comm,h,a.2,List.map_cons,List.sum_cons]
    simp [totalChange,capLabels,nc,kept_nil]
  · simpa only [List.length_cons,Nat.cast_add,Nat.cast_one] using o.division

theorem Route.stack (i : Route w b₀ p R V) (d : Curves R) (u : Uses w R) :
    ∃ A Z, StackProof w b₀ p R A V Z := by
  induction i with
  | fill zip nz s m => exact ⟨_,_,StackProof.last zip nz s d u m⟩
  | add zip nc s m _ ih =>
    have j := m.cut.facts s d
    obtain ⟨_,_,E⟩ := ih (j.curves.push _) (j.next u s)
    exact ⟨_,_,StackProof.above zip nc s d u m E⟩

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
variable {a b c₀ d e f g h n : ℕ} {R : Sketch}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}
open Spherical.Fixed
variable {A : Tape} {j : ℕ}
variable {Z : Set Space}

open Roots
variable {B C V W M : Set Space} {r t : ℝ} {P G : Sketch} {J K : Ink}
variable {N : Tape} {l : List ℕ}

def shade (q : Piece w p) : Ink := fun j => ∃ i : Label w, i.val = j ∧ outer p i = q

theorem shade_val {q : Piece w p} (i : Label w) : shade q i.val ↔ outer p i = q := by
  refine ⟨?_,fun m => ⟨i,rfl,m⟩⟩
  rintro ⟨j,b,e⟩
  exact (congrArg (outer p) (show i = j from Subtype.ext b.symm)).trans e

theorem shade_ok (a : Complete w b₀ p) (q : Piece w p) : Respects p (shade q) := by
  obtain ⟨i,rfl⟩ := a.all_outer q
  exact one_class a i

theorem Respects.transport (h : Respects p I) (a : Complete w b₀ p) {i j : Label w}
    (b : outer p i = outer p j) : I i.val ↔ I j.val := by
  let f : Facet w p → Prop := Quot.lift (fun i : Label w => I i.val)
    (fun i j t => propext (h _ t))
  exact iff_of_eq (congrArg (fun x => f (a.project x)) b)

def regularPatch (A : Tape) (Z : Set Space) (q : Piece w p) :=
  region A (shade q) \ Z

namespace StackProof
variable (D : StackProof w b₀ p R A V Z)
include D

theorem visible (i : Label w) : (rimAt R p i \ Z).Nonempty := by
  obtain ⟨x,m,k⟩ := D.graph.present i.val i.property
  exact ⟨_,⟨x,m,rfl⟩,mt (D.parts.rim _ ((D.wires.arc _).2 _ m)).mp k⟩

theorem rim_class (i : Label w) : rimAt R p i ⊆ region A (shade (outer p i)) :=
  fun _ m => D.register.rim D.layers (shade_ok D.path _) (image_mono (show edge R i.val ⊆ showAt (shade (outer p i)) R from
      fun _ u => seen_iff.mpr ⟨_,(shade_val i).mpr rfl,u⟩) m)

theorem inhabited (q : Piece w p) : (regularPatch A Z q).Nonempty := by
  obtain ⟨i,rfl⟩ := D.path.all_outer q
  obtain ⟨x,h,k⟩ := D.visible i
  exact ⟨_,D.rim_class i h,k⟩

theorem pigment_eq (h : Respects p I) {i : Label w} (m : x ∈ site A Z i) :
    x ∈ region A I ↔ I i.val := by
  refine ⟨fun a => by_contra fun b => m.2 (D.parts.apart I h
    ⟨a,D.marked.read.mpr ⟨i,b,m.1⟩⟩),fun b => D.marked.read.mpr ⟨i,b,m.1⟩⟩

theorem location {i : Label w} (m : x ∈ site A Z i) {q : Piece w p} :
    x ∈ regularPatch A Z q ↔ outer p i = q := by
  rw [regularPatch,mem_sdiff,D.pigment_eq (shade_ok D.path _) m,shade_val i]
  exact ⟨And.left,fun a => ⟨a,m.2⟩⟩

theorem locate (h : x ∈ openPart A Z) : ∃ i : Label w, x ∈ site A Z i := by
  obtain ⟨i,_,m⟩ := D.marked.read.mp h.1
  exact ⟨i,m,h.2⟩

theorem dense (h : Respects p I) :
    region A I ⊆ closure (region A I \ Z) := by
  let B := closure (region A I \ Z)
  let C := region A (opposite I)
  have y : B ⊆ region A I := closure_minimal sdiff_subset (D.marked.closed _)
  have s : Splits (openPart A Z) B C := by
    constructor
    · intro x m
      obtain ⟨i,q⟩ := D.locate m
      by_cases k : I i.val
      · exact .inl (subset_closure ⟨(D.pigment_eq h q).mpr k,m.2⟩)
      · exact .inr ((D.pigment_eq h.opposite q).mpr k)
    · exact fun _ m v g => m.2 (D.parts.apart _ h ⟨y v,g⟩)
  obtain ⟨J,l,b,c⟩ := D.parts.partition _ _ isClosed_closure (D.marked.closed _)
    (s.mono inter_subset_left)
  apply Subset.trans _ b
  intro x u
  obtain ⟨i,e,r⟩ := D.marked.read.mp u
  refine D.marked.read.mpr ⟨i,?_,r⟩
  obtain ⟨y,m,k⟩ := D.visible i
  have v {K : Ink} (a : Respects p K) (j : K i.val) : y ∈ region A K :=
    D.register.rim D.layers a (image_mono (show edge R i.val ⊆ showAt K R from
      fun _ t => seen_iff.mpr ⟨_,j,t⟩) m)
  exact by_contra fun n => k (D.parts.apart _ h ⟨v h e,c (v l.opposite n)⟩)
end StackProof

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
variable {a b c₀ d e f g h n : ℕ} {R : Sketch}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}
open Spherical.Fixed
variable {A : Tape} {j : ℕ}
variable {Z : Set Space}

open Roots
variable {B C V W M : Set Space} {r t : ℝ} {P G : Sketch} {J K : Ink}
variable {N : Tape} {l : List ℕ}
namespace StackProof
variable (D : StackProof w b₀ p R A V Z)
include D

theorem connected (q : Piece w p) : IsConnected (regularPatch A Z q) := by
  refine ⟨D.inhabited q,?_⟩
  rw [isPreconnected_closed_iff]
  rintro B C b c h ⟨x,k,g⟩ ⟨y,u,a⟩
  by_contra bad
  let H := region A (opposite (shade q))
  have e := shade_ok D.path q
  have excl {t} (s : t ∈ regularPatch A Z q) : t ∉ H :=
    fun n => s.2 (D.parts.apart _ e ⟨s.1,n⟩)
  have split : Splits (openPart A Z) (B ∪ H) (C ∩ region A (shade q)) := by
    constructor
    · intro t m
      obtain ⟨i,v⟩ := D.locate m
      by_cases l : outer p i = q
      · have z := (D.location v).mpr l
        exact (h z).elim (fun r => .inl (.inl r)) (fun r => .inr ⟨r,z.1⟩)
      · exact .inl (.inr ((D.pigment_eq e.opposite v).mpr (mt (shade_val i).mp l)))
    · rintro t m r ⟨s,p⟩
      have z : t ∈ regularPatch A Z q := ⟨p,m.2⟩
      exact bad ⟨t,z,r.resolve_right (excl z),s⟩
  obtain ⟨I,f,l,r⟩ := D.parts.partition _ _ (b.union (D.marked.closed _))
    (c.inter (D.marked.closed _)) (split.mono inter_subset_left)
  obtain ⟨i,t,d⟩ := D.marked.read.mp k.1
  obtain ⟨j,n,o⟩ := D.marked.read.mp u.1
  have neq : I i.val := by_contra fun m => bad ⟨x,k,g,
    (r (D.marked.read.mpr ⟨i,m,d⟩)).1⟩
  have eq := ((shade_val i).mp t).trans ((shade_val j).mp n).symm
  exact bad ⟨y,u,(l (D.marked.read.mpr ⟨j,(f.transport D.path eq).mp neq,o⟩)).resolve_right
    (excl u),a⟩

def cover (D : StackProof w b₀ p R A V Z) : TrackCover w p (openPart A Z) where
  part i := regularPatch A Z (Quot.mk _ i)
  cover := by
    ext x
    rw [mem_iUnion]
    constructor
    · intro m
      obtain ⟨i,k⟩ := D.locate m
      exact ⟨.inl i,(D.location k).mpr rfl⟩
    · rintro ⟨i,h⟩
      exact ⟨region_sub _ _ h.1,h.2⟩
  connected _ := D.connected _
  closed := by
    rintro i x ⟨m,h⟩
    exact ⟨closure_minimal sdiff_subset (D.marked.closed _) h,m.2⟩
  contacts := by
    intro i j m
    rw [Quot.sound m,inter_self]
    exact D.inhabited _
  overlaps := by
    rintro i j ⟨x,m,h⟩
    obtain ⟨k,b⟩ := D.locate (x:=x) ⟨region_sub _ _ m.1,m.2⟩
    exact ((D.location b).mp m).symm.trans ((D.location b).mp h)

theorem node {i : Label w} (m : x ∈ site A Z i) (q : x ∈ openPart A Z) :
    D.cover.node (.inl i) = atom q := D.cover.node_eq (.inl i) ((D.location m).mpr rfl)

theorem read {g : Components (openPart A Z) → ℕ} (b : D.cover.Matches c g)
    (m : x ∈ openPart A Z) (k : ℕ) :
    x ∈ sectionSet A c k ↔ g (atom m) ≠ k := by
  have t (i : Label w) (d : x ∈ patchAt A i) : g (atom m) = hue c i.val := by
    rw [← D.node (i:=i) ⟨d,m.2⟩ m]
    exact b i
  rw [sectionSet,D.marked.read]
  constructor
  · rintro ⟨i,f,d⟩
    rw [t _ d]
    exact f
  · intro r
    obtain ⟨i,_,d⟩ := D.marked.read.mp m.1
    exact ⟨i,by rw [t _ d] at r; exact r,d⟩

theorem passing {g : Components (openPart A Z) → ℕ} (t : Tait w (hue c))
    (h : D.cover.Matches c g) : Passes p (hue c) := by
  refine (D.cover.extension D.path t).mpr ⟨g,h,?_⟩
  intro f m
  funext C
  obtain ⟨i,rfl⟩ := D.cover.boundary D.path C
  exact (m i).trans (h i).symm

theorem agrees {g : Components (openPart A Z) → ℕ} (t : Tait w (hue c)) :
    Legal w p R A Z c g ↔ D.cover.Matches c g := by
  have y (i : Label w) (x) (r : x ∈ rimAt R p i) (m : x ∈ openPart A Z) :
      D.cover.node (.inl i) = atom m :=
    D.cover.node_eq (.inl i) ⟨D.rim_class i r,m.2⟩
  constructor
  · intro h i
    obtain ⟨x,r,n⟩ := D.visible i
    have m : x ∈ openPart A Z := ⟨region_sub _ _ (D.rim_class i r),n⟩
    rw [y i x r m]
    exact h.2.2 i x r m
  · intro h
    refine ⟨?_,?_,fun i x r m => (congrArg g (y i x r m).symm).trans (h i)⟩
    · intro C
      obtain ⟨i,rfl⟩ := D.cover.boundary D.path C
      rw [h i]
      obtain ⟨u,r,m⟩ := edge_iff.mp i.property
      have k := t u r
      simp [labels] at m
      rcases m with j|j|j <;> rw [j]
      · exact k.1
      · exact k.2.1
      · exact k.2.2.1
    · intro x m k hk
      have a := D.passing t h
      apply closure_mono _ (D.dense (respects_color a k) (D.parts.tricolor x m _ t a k hk))
      rintro y ⟨v,n⟩
      obtain ⟨i,l,b⟩ := D.marked.read.mp v
      have u : y ∈ openPart A Z := ⟨region_sub _ _ b,n⟩
      refine ⟨u,?_⟩
      rw [← D.node (i:=i) ⟨b,n⟩ u,h i]
      exact l

end StackProof

end
end JFlat.Disk.Unbounded.Shell
