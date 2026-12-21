/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellModels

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
namespace Joint
open Filter
open PL.Cone (tangent conical scaling)
variable {r₀ r₁ α β : ℝ} {v₀ v₁ v₂ : Space}
variable {J₀ : Beam} {L₀ : List Beam}
open Spherical (Link)
open Spherical.Germ (Graph Model)

/-- Local chart data use one sphere at a time. The bottom condition
specifies the final circle. Every other condition concerns directions
on the unit sphere or containment of vertex sets in the local ridge. -/
inductive Sectioned (C : Set Space) : List Beam → Set Space → Set Space → Prop
  | start (cap : Nonempty (PL.Rim ≃ₜ C)) (rays : Upright C ∅) : Sectioned C [] ∅ ∅
  | rise {J : Beam} {L : List Beam} {M V W Z : Set Space}
      (tail : Sectioned C L W Z) (unit : OnSphere M) (vert : OnSphere V)
      (lo : W ⊆ M) (hi : V ⊆ M) (rays : Upright J.outer V)
      (cross : ∀ x ∈ J.inner ∪ J.panel ∪ J.outer, RowsAt J M x) :
      Sectioned C (J::L) V (branch (Beam.height L) Z M V)

theorem Sectioned.top (t : Sectioned C L₀ V Z) : Upright (Beam.boundary C L₀) V := by
  cases t with
  | start _ a => exact a
  | rise _ _ _ _ _ a _ => exact a

theorem Sectioned.height (t : Sectioned C L₀ V Z) (m : x ∈ Z) :
    size x ≤ Beam.height L₀ := by
  induction t with
  | start => exact m.elim
  | @rise J L M V W Z _ u v _ _ _ _ ih =>
    rw [Beam.height_cons]
    rcases m with (m|⟨y,k,rfl⟩)|m
    · exact (ih m).trans (lt_add_one _).le
    · exact (radial (u _ k) (Beam.height_pos _).le).trans_le (lt_add_one _).le
    · exact (bounds v (Beam.height_pos _) m).2

theorem Sectioned.edge (t : Sectioned C L₀ V Z) (u : size x = 1)
    (a : Beam.height L₀ - 1 < r) (b : r ≤ Beam.height L₀) :
    r • x ∈ Z ↔ x ∈ V := by
  cases t with
  | start => simp
  | @rise J L M V W Z k q v _ _ _ _ =>
    rw [Beam.height_cons,add_sub_cancel_right] at a
    rw [Beam.height_cons] at b
    have h := (Beam.height_pos _).trans a
    rw [branch,mem_union,slice v (Beam.height_pos _) u h]
    refine ⟨?_,fun m => .inr ⟨m,a.le,b⟩⟩
    rintro ((m|⟨y,g,e⟩)|m)
    · have d := k.height m
      rw [radial u h.le] at d
      exact (a.not_ge d).elim
    · exact (a.ne ((contact (q _ g) u (Beam.height_pos _) h).mp e).1).elim
    · exact m.1

theorem Sectioned.wall (t : Sectioned C L₀ V Z) (f : Beam.Fit C L₀)
    (m : x ∈ Beam.body C L₀) (p : 0 < size x)
    (a : Beam.height L₀ - 1 < size x) (b : size x < Beam.height L₀) :
    OrdinaryAt (Beam.body C L₀) Z x := by
  obtain ⟨y,k,r,h,rfl⟩ := (skin f a).mp m
  have u := f.result.1.rim y k
  have e := radial u ((show 0 ≤ Beam.height L₀ - 1 by simp [Beam.height]).trans h.1)
  rw [e] at a b p
  exact wall_ordinary f a p b u (t.top y k) (t.edge u a b.le)

theorem Sectioned.layer (t : Sectioned C L₀ V Z) (f : Beam.Fit C L₀)
    (m : x ∈ Beam.body C L₀) (p : 0 < size x) (b : size x < Beam.height L₀) :
    OrdinaryAt (Beam.body C L₀) Z x := by
  induction t with
  | start cap rays => exact (Sectioned.start cap rays).wall f m p (by simpa [Beam.height] using p) b
  | @rise J L M V W Z tail unit vert lo hi rays cross ih =>
    have h := Sectioned.rise tail unit vert lo hi rays cross
    cases f with
    | add valid eq fit =>
      rcases lt_trichotomy (size x) (Beam.height L) with lt|e|gt
      · have n := (cut_near (Beam.height_pos L) valid.sphere valid.top lt).mp m
        have g := ih fit n lt
        refine g.move (Beam.Fit.add valid eq fit).result.1.poly (below_chart valid lt) ?_
        refine ⟨?_,fun z => .inl (.inl z)⟩
        rintro ((j|⟨y,d,rfl⟩)|j)
        · exact j
        · exact (lt.ne (radial (unit _ d) (Beam.height_pos _).le)).elim
        · exact (lt.not_ge (bounds vert (Beam.height_pos _) j).1).elim
      · have a := Beam.height_pos L
        obtain ⟨y,u,r,k⟩ : ∃ y : Space, size y = 1 ∧ Beam.height L • y = x ∧
            y ∈ J.inner ∪ J.panel ∪ J.outer := by
          rcases m with ((m|⟨y,h,rfl⟩)|⟨y,h,r,i,rfl⟩)
          · obtain ⟨y,k,j⟩ := fit.result.1.trace.subset ⟨m,e⟩
            exact ⟨y,fit.result.1.rim _ k,j,.inl (.inl (eq.symm ▸ k))⟩
          · exact ⟨y,valid.sphere _ h,rfl,.inl (.inr h)⟩
          · rw [radial (valid.top _ h) (a.le.trans i.1)] at e
            exact ⟨y,valid.top _ h,by rw [e],.inr h⟩
        subst x
        refine joint_ordinary fit valid eq u (cross y k) ?_
        rw [branch,mem_union,mem_union,tail.edge u (by linarith) le_rfl,
          level_iff a,slice vert a u a]
        exact ⟨fun d => d.elim (fun l => l.elim (fun m => lo m) id) (fun m => hi m.1),
          fun g => .inl (.inr g)⟩
      · exact h.wall (.add valid eq fit) m p (by simpa [Beam.height_cons] using gt) b

end Joint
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
namespace Joint
open Filter
open PL.Cone (tangent conical scaling)
variable {r₀ r₁ α β : ℝ} {v₀ v₁ v₂ : Space}
variable {J₀ : Beam} {L₀ : List Beam}
open Spherical (Link)
open Spherical.Germ (Graph Model)

theorem Sectioned.center (t : Sectioned C L₀ V Z) (f : Beam.Fit C L₀) :
    (∀ x, size x < 1 → (x ∈ Beam.body C L₀ ↔ x ∈ cone C) ∧ x ∉ Z) ∧
    ∃ e : cone C ≃ₜ PL.Cap.Diamond, ∀ x, PL.Cap.radius (e x).val = size x.val := by
  induction t with
  | start cap _ =>
    cases f with
    | empty _ u =>
      obtain ⟨c⟩ := cap
      exact ⟨fun _ _ => ⟨Iff.rfl,notMem_empty _⟩,Fill.disk u c,Fill.radius u c⟩
  | @rise J L M V W Z _ unit vert _ _ _ _ ih =>
    cases f with
    | add v e k =>
      obtain ⟨h,b⟩ := ih k
      refine ⟨?_,b⟩
      intro x m
      have a : size x < Beam.height L := m.trans_le (by simp [Beam.height])
      refine ⟨(cut_near (Beam.height_pos _) v.sphere v.top a).trans (h x m).1,?_⟩
      rintro ((j|⟨y,d,rfl⟩)|j)
      · exact (h x m).2 j
      · exact (a.ne (radial (unit _ d) (Beam.height_pos _).le)).elim
      · exact (a.not_ge (bounds vert (Beam.height_pos _) j).1).elim

def Charted (A : Tape) (V Z : Set Space) := Sectioned (A.core all) (A.levels all) V Z

theorem all_points (t : Charted A V Z) (q : Realization w b₀ p R A) :
    (∀ x, size x < 1 → (x ∈ region A all ↔ x ∈ cone (A.core all)) ∧ x ∉ Z) ∧
    (∃ e : cone (A.core all) ≃ₜ PL.Cap.Diamond,
      ∀ x, PL.Cap.radius (e x).val = size x.val) ∧
    (∀ x ∈ region A all, 0 < size x → size x < (p.length : ℝ)+1 →
      OrdinaryAt (region A all) Z x) ∧
    (∀ x, (p.length : ℝ) < size x →
      (x ∈ region A all ↔ x ∈ sweep (showAt all R) p.length ((p.length : ℝ)+1))) ∧
    (∀ x, size x = 1 → ∀ r : ℝ, (p.length : ℝ) < r → r ≤ (p.length : ℝ)+1 →
      (r • x ∈ Z ↔ x ∈ V)) := by
  have f := q.layers.full
  have e : Beam.height (A.levels all) = (p.length : ℝ)+1 := by
    simp [Beam.height,Tape.levels,arrange,q.layers.length]
  have b : Beam.boundary (A.core all) (A.levels all) = showAt all R := q.layers.outer
  obtain ⟨m,g⟩ := Sectioned.center t f
  refine ⟨m,g,fun x a l k => Sectioned.layer t f a l (by rwa [e]),?_,?_⟩
  · intro x l
    simpa only [region,b,e,add_sub_cancel_right] using skin (y:=x) f (by rwa [e,add_sub_cancel_right])
  · exact fun _ h _ v j => Sectioned.edge t h (by rwa [e,add_sub_cancel_right]) (by rwa [e])

end Joint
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
namespace Joint
open Filter
open PL.Cone (tangent conical scaling)
variable {r₀ r₁ α β : ℝ} {v₀ v₁ v₂ : Space}
variable {J₀ : Beam} {L₀ : List Beam}
open Spherical (Link)
open Spherical.Germ (Graph Model)

/-- A polygon uses the sides traced by its continuing strands.
An initial smoothing uses the single central edge. -/
def ridges (R : Sketch) (V : Set Space) (z : Patch) : Set Space :=
  if z.r.length = 1 then V ∪ edge R (z.r.headD 0) else railing R z V

theorem initial_core {A : Set Space} (m : ∀ i ∈ R, i.1 ≠ e) :
    edge (stubs R a d b c₀ e A D B C U) e = U ∪
      (select (· = e) a A ∪ select (· = e) d D ∪ select (· = e) b B ∪ select (· = e) c₀ C) := by
  have q : showAt (· = e) R = ∅ := by
    ext x
    simp only [shown,mem_empty_iff_false,iff_false]
    exact fun ⟨i,h,k,_⟩ => m i h k
  ext x
  simp only [edge,stubs,showAt,mem_union,q,mem_empty_iff_false,lit (I:=(· = e)) rfl]
  tauto

theorem local_cut (j : Window w R V z Q) (s : Step w z v l) (d : Drawing w R V) :
    Mosaic w R z Q V (ridges R V z) ∅ := by
  cases j with
  | polygon h q =>
    simp only [ridges,h,↓reduceIte]
    exact (q.disk d s h).mosaic d s h (empty_subset _)
  | @smooth R a d₁ b c₀ e n A D B C U X Y G H V q =>
    have h (i) (m : i ∈ [a,d₁,b,c₀]) : i ≠ e := by simpa using s.apart i m
    have g : edge (stubs R a d₁ b c₀ e A D B C U) e = U := by
      rw [initial_core q.clear]
      simp [select,h a (by simp),h d₁ (by simp),h b (by simp),h c₀ (by simp)]
    simp only [ridges,List.length_singleton,↓reduceIte,List.headD_cons,g]
    exact q.mosaic d s

structure PanelRows (Q : Board) (V M : Set Space) : Prop where
  wall : Upright (showAt all Q.outer) V
  faces : ∀ x ∈ showAt all Q.inner ∪ showAt all Q.panel ∪ showAt all Q.outer,
    RowsAt (Q.read all) M x

structure RingRows (z : Patch) (Q : Board) : Prop where
  cap : Nonempty (PL.Rim ≃ₜ showAt all (push z Q.inner))
  wall : Upright (showAt all (push z Q.inner)) ∅

/-- An embedded drawing with local planar coordinates, without a
specified surface, singular graph, or three-dimensional chart. -/
inductive Framed : Web → Bool → Path → Sketch → Set Space → Prop
  | fill {w : Web} {z : Patch} {b : Bool} {R : Sketch} {Q : Board} {V : Set Space}
      (zip : (z.r.length == 1) = b) (nz : z.cap ≠ 0) (last : Step w z [] [z.cap])
      (loop : Unlooped w) (draw : Drawing w R V) (face : Window w R V z Q)
      (rows : PanelRows Q V (ridges R V z)) (circle : RingRows z Q) :
      Framed w b [z] R V
  | add {w v : Web} {z : Patch} {b : Bool} {R : Sketch} {Q : Board} {V W : Set Space} {p : Path}
      (zip : (z.r.length == 1) = b) (nc : z.cap = 0) (step : Step w z v [])
      (loop : Unlooped w) (draw : Drawing w R V) (face : Window w R V z Q)
      (rows : PanelRows Q V (ridges R V z)) (tail : Framed v false p (push z Q.inner) W) :
      Framed w b (z::p) R V

theorem Framed.path (j : Framed w b₀ p R V) : DiagramPath w b₀ p R V := by
  induction j with
  | fill a b c d e f _ _ => exact .fill a b c d e f
  | add a b c d e f _ _ j => exact .add a b c d e f j

theorem Framed.stack (j : Framed w b₀ p R V) :
    ∃ A Z, StackProof w b₀ p R A V Z ∧ Charted A V Z := by
  induction j with
  | @fill w z b R Q V zip nz s _ d k f i =>
    have m := local_cut k s d
    refine ⟨_,_,StackProof.last zip nz s d.curves d.uses m,?_⟩
    have e : Beam.height [] = (1:ℝ) := by simp [Beam.height]
    rw [← e]
    exact .rise (.start i.cap i.wall) m.unit (d.strands.sphere d.curves)
      m.lower m.upper f.wall f.faces
  | @add w v z b R Q V W p zip nc s _ d k f l ih =>
    obtain ⟨A,Z,E,h⟩ := ih
    have m := (local_cut k s d).transfer d s l.path.start.2 l.path.start.1
    refine ⟨_,_,StackProof.above zip nc s d.curves d.uses m E,?_⟩
    have e : Beam.height (A.levels all) = (p.length : ℝ)+1 := by
      simp [Beam.height,Tape.levels,arrange,E.layers.length]
    rw [← e]
    exact .rise h m.unit (d.strands.sphere d.curves) m.lower m.upper f.wall f.faces

end Joint
end
end JFlat.Disk.Unbounded.Shell
