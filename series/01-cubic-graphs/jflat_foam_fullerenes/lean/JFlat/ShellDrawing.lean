/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellPolygon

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
variable {D E F X Y H : Set Space}
variable {O : Set Space}

/-- The four stubs are cut out of the initial drawing before the
smoothing. R is the remaining graph, including its four cut ends. -/
def stubs (R : Sketch) (a d b c e : ℕ) (A D B C U : Set Space) : Sketch :=
  (a,A)::(d,D)::(b,B)::(c,C)::(e,U)::R

structure Eye (w : Web) (R : Sketch) (a d b c e : ℕ)
    (A D B C U X Y G H V : Set Space) : Prop extends
    Zip R a d b c X Y (A ∪ D) (B ∪ C) G H U where
  left_wire : Wires X ∧ OnSphere X
  right_wire : Wires Y ∧ OnSphere Y
  left_panel : PL.Polyhedral G ∧ OnSphere G
  right_panel : PL.Polyhedral H ∧ OnSphere H
  meet : G ∩ H ⊆ U
  clear : ∀ i ∈ R, i.1 ≠ e
  stumps : ∀ i ∈ edges w, i ≠ e → (edge R i \ V).Nonempty
  left_stub : (A \ V).Nonempty
  right_stub : (B \ V).Nonempty
  west : DensePiece (G \ showAt all (stubs R a d b c e A D B C U)) G
  east : DensePiece (H \ showAt all (stubs R a d b c e A D B C U)) H

theorem old_edge (A D B C U : Set Space) (a d b c e : ℕ) (R : Sketch) (i : ℕ) :
    edge R i ⊆ edge (stubs R a d b c e A D B C U) i := by
  intro x h
  obtain ⟨j,m,k,p⟩ := shown.mp h
  exact shown.mpr ⟨j,by simp [stubs,m],k,p⟩

theorem stub_core (R : Sketch) (A D B C U : Set Space) (a d b c e : ℕ) :
    U ⊆ edge (stubs R a d b c e A D B C U) e :=
  edge_in (e:=(e,U)) (by simp [stubs]) rfl

namespace Eye
variable {A₀ G₀ : Set Space}


variable (u : Eye w R a d b c₀ e A₀ D B C U X Y G₀ H V)
  (dg : Drawing w (stubs R a d b c₀ e A₀ D B C U) V) (s : Step w (Patch.mk [e] [a,d,b,c₀] n) v l)
include u

theorem cut (n : ℕ) : Cut (stubs R a d b c₀ e A₀ D B C U) ⟨[e],[a,d,b,c₀],n⟩ (wings R a b e X Y (A₀ ∪ D) (B ∪ C) G₀ H U) :=
  .zip u.toZip u.left_wire u.right_wire u.left_panel u.right_panel u.clear

include dg in
theorem stub {i : ℕ} (m : i ∈ edges w) (h : i ≠ e) :
    MeetsOff (V ∪ U) (edge (stubs R a d b c₀ e A₀ D B C U) i) (edge (push (Patch.mk [e] [a,d,b,c₀] n) (wings R a b e X Y (A₀ ∪ D) (B ∪ C) G₀ H U).inner) (rep (strands (Patch.mk [e] [a,d,b,c₀] n)) i)) := by
  obtain ⟨x,y,j⟩ := u.stumps i m h
  have t := old_edge A₀ D B C U a d b c₀ e R i y
  refine ⟨x,fun k => ?_,t,after_push _ _ ?_⟩
  · exact j (dg.simple i e h ⟨t,stub_core _ _ _ _ _ _ _ _ _ _ _ (k.resolve_left j)⟩)
  · obtain ⟨v,p,q,o⟩ := shown.mp y
    exact shown.mpr ⟨v,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ p),q,o⟩

include dg s in
theorem contact_data : Contacts (stubs R a d b c₀ e A₀ D B C U) (wings R a b e X Y (A₀ ∪ D) (B ∪ C) G₀ H U).panel (push (Patch.mk [e] [a,d,b,c₀] n) (wings R a b e X Y (A₀ ∪ D) (B ∪ C) G₀ H U).inner) (V ∪ U) (Patch.mk [e] [a,d,b,c₀] n) := by
  have r := s.labels.1
  have ah (i) (m : i ∈ [a,d,b,c₀]) : i ∈ edges w :=
    r (List.mem_append_right _ m)
  have st (i) (m : i ∈ [a,d,b,c₀]) : i ≠ e := by
    intro h; exact s.apart i m (by simp [h])
  constructor
  · intro i m
    obtain ⟨i,k,rfl⟩ := List.mem_map.mp m
    obtain ⟨j,f⟩ := ((u.cut n).facts s dg.curves).available dg.uses s i k
    obtain ⟨t,b⟩ := rep_safe s j f
    have q := u.stub dg (n:=n) t (by simpa using b)
    rw [rep_idem] at q
    exact q
  · have v (i) (m : i ∈ [a,d,b,c₀]) (T : Set Space) (l : T ⊆ edge (stubs R a d b c₀ e A₀ D B C U) i)
        (tb : (T \ V).Nonempty) : MeetsOff (V ∪ U) (edge (stubs R a d b c₀ e A₀ D B C U) i) T := by
      obtain ⟨x,t,y⟩ := tb
      exact ⟨x,fun z => y (dg.simple i e (st i m)
        ⟨l t,stub_core _ _ _ _ _ _ _ _ _ _ _ (z.resolve_left y)⟩),l t,t⟩
    intro i m
    simp only [wings,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    · obtain ⟨x,k,i,h⟩ := v a (by simp) A₀ (edge_in (e:=(a,A₀)) (by simp [stubs]) rfl) u.left_stub
      exact ⟨x,k,i,u.first (.inl h)⟩
    · obtain ⟨x,k,i,h⟩ := v b (by simp) B (edge_in (e:=(b,B)) (by simp [stubs]) rfl) u.right_stub
      exact ⟨x,k,i,u.second (.inl h)⟩
  · intro j m
    have b' : j ∈ strands (Patch.mk [e] [a,d,b,c₀] n) := m
    have h : j.1 ∈ [a,d,b,c₀] ∧ j.2 ∈ [a,d,b,c₀] := by
      simp [joins] at m
      rcases m with rfl|rfl <;> simp
    refine .inl ⟨_,u.stub dg (n:=n) (ah _ h.1) (st _ h.1),?_⟩
    rw [rep_equal _ j b']
    exact u.stub dg (n:=n) (ah _ h.2) (st _ h.2)
end Eye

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
variable {D E F X Y H : Set Space}
variable {O : Set Space}
namespace Eye
variable {A₀ G₀ : Set Space}


variable (u : Eye w R a d b c₀ e A₀ D B C U X Y G₀ H V)
  (dg : Drawing w (stubs R a d b c₀ e A₀ D B C U) V) (s : Step w (Patch.mk [e] [a,d,b,c₀] n) v l)
include u

theorem trace (m : x ∉ U) (h₁ : I a ↔ I d) (h₂ : I b ↔ I c₀) :
    x ∈ showAt I (waist (stubs R a d b c₀ e A₀ D B C U) (wings R a b e X Y (A₀ ∪ D) (B ∪ C) G₀ H U)) ↔
      x ∈ showAt I R ∨ I a ∧ x ∈ G₀ ∨ I b ∧ x ∈ H := by
  have t : x ∈ A₀ → x ∈ G₀ := fun h => u.first (.inl h)
  have r : x ∈ D → x ∈ G₀ := fun h => u.first (.inr h)
  have l : x ∈ B → x ∈ H := fun h => u.second (.inl h)
  have i : x ∈ C → x ∈ H := fun h => u.second (.inr h)
  have j : x ∈ X → x ∈ G₀ := fun h => u.left_arc h
  have k : x ∈ Y → x ∈ H := fun h => u.right_arc h
  simp only [waist,show_join,stubs,wings,showAt,select,mem_union,mem_ofPred_eq,
    mem_empty_iff_false]
  grind only

theorem left_match (xg : x ∈ G₀) (p : x ∈ showAt I R) (h : I a ↔ I d) : I a := by
  have y := u.left_ports.seen I ⟨p,xg⟩
  simp [showAt,select] at y
  tauto

theorem right_match (xh : x ∈ H) (p : x ∈ showAt I R) (h : I b ↔ I c₀) : I b := by
  have y := u.right_ports.seen I ⟨p,xh⟩
  simp [showAt,select] at y
  tauto

include dg in
theorem separate (n : ℕ) (k : Respects [(Patch.mk [e] [a,d,b,c₀] n)] I) : Separated (waist (stubs R a d b c₀ e A₀ D B C U) (wings R a b e X Y (A₀ ∪ D) (B ∪ C) G₀ H U)) (V ∪ U) I := by
  rintro x ⟨r,l⟩
  by_contra h
  have g : x ∉ U := fun y => h (.inr y)
  have ab : I a ↔ I d := k (a,d) (by simp [joins])
  have cd : I b ↔ I c₀ := k (b,c₀) (by simp [joins])
  rw [u.trace g ab cd] at r
  rw [u.trace g (I:=opposite I) (not_congr ab) (not_congr cd)] at l
  have h₁ (J : Ink) (i : x ∈ showAt J R) : x ∈ showAt J (stubs R a d b c₀ e A₀ D B C U) := by
    obtain ⟨j,aj,bj⟩ := seen_iff.mp i
    exact seen_iff.mpr ⟨j,aj,old_edge _ _ _ _ _ _ _ _ _ _ _ _ bj⟩
  have gh (q : x ∈ G₀) (o : x ∈ H) : False := g (u.meet ⟨q,o⟩)
  rcases r with r|⟨j,o⟩|⟨j,o⟩ <;> rcases l with l|⟨y,q⟩|⟨y,q⟩
  · exact h (.inl (dg.strands.sep I ⟨h₁ I r,h₁ _ l⟩))
  · exact y (u.left_match q r ab)
  · exact y (u.right_match q r cd)
  · exact u.left_match o l (not_congr ab) j
  · exact y j
  · exact gh o q
  · exact u.right_match o l (not_congr cd) j
  · exact gh q o
  · exact y j

include dg s in
theorem mosaic : Mosaic w (stubs R a d b c₀ e A₀ D B C U) (Patch.mk [e] [a,d,b,c₀] n) (wings R a b e X Y (A₀ ∪ D) (B ∪ C) G₀ H U) V (V ∪ U) ∅ := by
  have eu := dg.curves _ (show (e,U) ∈ (stubs R a d b c₀ e A₀ D B C U) from by simp [stubs])
  have sub : V ∪ U ⊆ showAt all (stubs R a d b c₀ e A₀ D B C U) := by
    apply union_subset
    · exact (show V ⊆ railing (stubs R a d b c₀ e A₀ D B C U) (Patch.mk [e] [a,d,b,c₀] n) V from subset_union_left).trans (rail_in dg _)
    · exact (stub_core R A₀ D B C U a d b c₀ e).trans (Shell.sub _ _)
  refine ⟨u.cut _,dg.strands,.join (points_wire dg.finite) eu.1,
    (dg.strands.sphere dg.curves).union eu.2,subset_union_left,empty_subset _,?_,
    u.contact_data dg s,fun _ k => u.separate dg n k,?_⟩
  · intro i q
    simp only [wings,List.mem_cons,List.not_mem_nil,or_false] at q
    rcases q with rfl|rfl
    · exact u.west.enlarge (sdiff_subset_sdiff_right sub) sdiff_subset
    · exact u.east.enlarge (sdiff_subset_sdiff_right sub) sdiff_subset
  · rintro x (m|m)
    · obtain ⟨t,o,v⟩ := dg.strands.vertices _ m
      refine ⟨t,List.mem_append_left _ (List.mem_append_left _ o),?_⟩
      intro i h
      rw [waist,edge_join,edge_join]
      exact .inl (.inl (v i h))
    · refine ⟨(a,b,e),by simp [seams],?_⟩
      intro i h
      rw [waist,edge_join,edge_join]
      simp only [labels,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with h|h|h <;> subst i
      · exact .inl (.inr (edge_in (e:=(a,G₀)) (by simp [wings]) rfl (u.seam m).1))
      · exact .inl (.inr (edge_in (e:=(b,H)) (by simp [wings]) rfl (u.seam m).2))
      · exact .inl (.inl (stub_core _ _ _ _ _ _ _ _ _ _ _ m))

end Eye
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
variable {D E F X Y H : Set Space}
variable {O : Set Space}

/-- The disk can be picked as the closure of the open face of the
complement containing an arbitrary interior sample. -/
def openFace (R : Sketch) (x : Space) :=
  connectedComponentIn ({y | size y = 1} \ showAt all R) x

structure EmptySector (R : Sketch) (V : Set Space) (z : Patch) (x : Space) : Prop where
  cell : FlatPanel (closure (openFace R x))
  rim : ∀ i ∈ z.r, edge R i ⊆ closure (openFace R x)
  meeting : ∀ y ∈ closure (openFace R x), ∀ i, y ∈ edge R i →
    (y ∉ V ∧ i ∈ z.r) ∨
    ∃ u ∈ corners z, ∀ j, y ∈ edge R j ↔ j ∈ labels u

theorem EmptySector.disk (q : EmptySector R V z x) (d : Drawing w R V)
    (s : Step w z v l) (h : z.r.length ≠ 1) :
    FaceDisk R V z (closure (openFace R x)) := by
  have through (y) (m : y ∈ closure (openFace R x)) (i) (a : y ∈ edge R i) :
      (y ∉ V ∧ i ∈ z.r) ∨ (y ∈ V ∧
        ∃ u ∈ corners z, ∀ j, y ∈ edge R j ↔ j ∈ labels u) := by
    rcases q.meeting y m i a with e|⟨u,k,b⟩
    · exact .inl e
    obtain ⟨r,_,j⟩ := (corner_labels k).resolve_right h
    have e : u.1 ≠ u.2.1 := by
      intro p
      exact s.apart _ j (p ▸ r)
    exact .inr ⟨d.simple _ _ e ⟨(b _).mpr (by simp [labels]),(b _).mpr (by simp [labels])⟩,
      u,k,b⟩
  refine ⟨q.cell,q.rim,?_,?_,?_⟩
  · intro y m v i a
    exact ((through _ m _ a).resolve_right (fun e => v e.1)).2
  · rintro y ⟨v,m⟩
    obtain ⟨u,_,e⟩ := d.strands.vertices _ v
    exact ((through _ m _ (e u.1 (by simp [labels]))).resolve_left (fun l => l.1 v)).2
  · have k : openFace R x ⊆ closure (openFace R x) \ showAt all R :=
      fun _ a => ⟨subset_closure a,(connectedComponentIn_subset _ _ a).2⟩
    exact ⟨isPreconnected_connectedComponentIn.subset_closure k sdiff_subset,closure_mono k⟩

inductive Window : Web → Sketch → Set Space → Patch → Board → Prop
  | polygon {w : Web} {R : Sketch} {V : Set Space} {z : Patch} {x : Space}
      (h : z.r.length ≠ 1) (f : EmptySector R V z x) :
      Window w R V z (removeRim R z (closure (openFace R x)))
  | smooth {w : Web} {R : Sketch} {a d b c e n : ℕ} {A D B C U X Y G H V : Set Space}
      (f : Eye w R a d b c e A D B C U X Y G H V) :
      Window w (stubs R a d b c e A D B C U) V ⟨[e],[a,d,b,c],n⟩
        (wings R a b e X Y (A ∪ D) (B ∪ C) G H U)

theorem Window.sheet (j : Window w R V z Q) (s : Step w z v l) (d : Drawing w R V) :
    ∃ M, Mosaic w R z Q V M ∅ := by
  cases j with
  | polygon h f => exact ⟨_,(f.disk d s h).mosaic d s h (empty_subset _)⟩
  | smooth u => exact ⟨_,u.mosaic d s⟩

inductive DiagramPath : Web → Bool → Path → Sketch → Set Space → Prop
  | fill {w : Web} {z : Patch} {b : Bool} {R : Sketch} {Q : Board} {V : Set Space}
      (zip : (z.r.length == 1) = b) (nz : z.cap ≠ 0) (last : Step w z [] [z.cap])
      (loop : Unlooped w) (draw : Drawing w R V) (face : Window w R V z Q) :
      DiagramPath w b [z] R V
  | add {w v : Web} {z : Patch} {b : Bool} {R : Sketch} {Q : Board} {V W : Set Space} {p : Path}
      (zip : (z.r.length == 1) = b) (nc : z.cap = 0) (step : Step w z v [])
      (loop : Unlooped w) (draw : Drawing w R V) (face : Window w R V z Q)
      (tail : DiagramPath v false p (push z Q.inner) W) : DiagramPath w b (z::p) R V

theorem DiagramPath.start (j : DiagramPath w b₀ p R V) :
    Unlooped w ∧ Drawing w R V := by cases j <;> constructor <;> assumption

theorem DiagramPath.route (j : DiagramPath w b₀ p R V) : Route w b₀ p R V := by
  induction j with
  | fill b c s _ d k =>
    obtain ⟨_,m⟩ := k.sheet s d
    exact .fill b c s m
  | add b c s _ d k t ih =>
    obtain ⟨_,m⟩ := k.sheet s d
    exact .add b c s (m.transfer d s t.start.2 t.start.1) ih

theorem DiagramPath.realize (j : DiagramPath w b₀ p R V) :
    ∃ A Z, StackProof w b₀ p R A V Z :=
  j.route.stack j.start.2.curves j.start.2.uses

end
end JFlat.Disk.Unbounded.Shell
