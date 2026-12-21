/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellMount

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
open JFlat.Disk.Unbounded.Shell.Boundary
open PL (atLevel xy)
variable {P₀ P₁ : Set PL.Plane} {L₁ : Camera 1} {q₀ : Path} {b₁ : Bool}

namespace Prescribed
variable {u v : PL.Plane} {α₀ : ℝ} {K₀ : Set PL.Plane}
variable {Pₐ : Diagram}
open Spherical.Fixed (Components atom transfer_at)

variable {K : Type} [Field K]

def mark (a : 0 < α₀) (x : S) : ↥(restore a '' S) :=
  ⟨restore a x.val,mem_image_of_mem _ x.property⟩

theorem mark_inj (a : 0 < α₀) : Function.Injective (mark (S:=S) a) :=
  fun _ _ e => Subtype.ext ((restore a).injective (congrArg Subtype.val e))

theorem value_transport (a : 0 < α₀) [Finite (Components S)]
    (f : Components (restore a '' S) → ℕ)
    (s : Specialization K) (X : List S)
    (v : ∀ k, Covered (Spherical.Fixed.band (f ∘ parts a S) (· ≠ k))) :
    Shell.Boundary.value s (X.map (mark a)) f = Shell.Boundary.value s X (f ∘ parts a S) := by
  have g : (fun k => Sweep.euler (Spherical.Fixed.band f (· ≠ k))) =
      fun k => Sweep.euler (Spherical.Fixed.band (f ∘ parts a S) (· ≠ k)) := by
    funext k
    rw [transport_band,restore_euler _ (v k)]
  have e : (X.map (mark a)).map (fun y => f (atom y.property)) =
      X.map (fun x => (f ∘ parts a S) (atom x.property)) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro x _
    rw [Function.comp_apply,Function.comp_apply,parts_at]
    rfl
  rw [Shell.Boundary.value,Shell.Boundary.value,g,e]

def Positioned.colors (m : Positioned α₀ Pₐ R) (w : Web) (p : Path)
    (A : Tape) (Z : Set Space) (c : Paint) :
    {f // Pigment w Pₐ (restore m.pos '' core p A Z) (restore m.pos '' threads lens p Z) c f} ≃
      {g // Painted w p R A Z (lens.along p) c g} :=
  Equiv.subtypeEquiv ((parts m.pos (core p A Z)).symm.arrowCongr (Equiv.refl _))
    (fun _ => m.paint _)

theorem Positioned.unique (m : Positioned α₀ Pₐ R) (D : StackProof w b₀ p R A V Z)
    (t : Tait w (hue c)) :
    Passes p (hue c) ↔ ∃! f,
      Pigment w Pₐ (restore m.pos '' core p A Z) (restore m.pos '' threads lens p Z) c f := by
  rw [Lift.extension D (m.clear.ready D.toRealization) t]
  exact (Equiv.existsUnique_congr ((parts m.pos (core p A Z)).symm.arrowCongr (Equiv.refl _))
    (fun _ => m.paint _)).symm

theorem Positioned.sum (m : Positioned α₀ Pₐ R) (D : StackProof w b₀ p R A V Z)
    (t : Tait w (hue c)) (s : Specialization K) (X : List (core p A Z))
    [Fintype {f // Pigment w Pₐ (restore m.pos '' core p A Z)
      (restore m.pos '' threads lens p Z) c f}]
    [Fintype {g // Painted w p R A Z (lens.along p) c g}] :
    (∑ f : {f // Pigment w Pₐ (restore m.pos '' core p A Z)
       (restore m.pos '' threads lens p Z) c f}, Shell.Boundary.value s (X.map (mark m.pos)) f.val) =
      ∑ g : {g // Painted w p R A Z (lens.along p) c g}, Shell.Boundary.value s X g.val := by
  have H := m.clear.ready D.toRealization
  let _ : Finite (Components (core p A Z)) := Lift.finite D H
  apply Fintype.sum_equiv (m.colors w p A Z c)
  intro f
  apply value_transport
  intro k
  erw [Lift.retained D H t ((m.paint _).mp f.property) k]
  exact ((lens.along p).collar_euler (covered (D.marked.flat (retain c k)))
    ((region_sub _ _).trans H.inside)).1

end Prescribed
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
open JFlat.Disk.Unbounded.Shell.Boundary
open PL (atLevel xy)
variable {P₀ P₁ : Set PL.Plane} {L₁ : Camera 1} {q₀ : Path} {b₁ : Bool}

namespace Prescribed
variable {u v : PL.Plane} {α₀ : ℝ} {K₀ : Set PL.Plane}
variable {Pₐ : Diagram}
open Spherical.Fixed (Components atom transfer_at)

/-- This assertion refers solely to subsets of three-space, the
prescribed planar web, the word and the pigment tests. -/
def Coordinates (P : Diagram) (w : Web) (p : Path) (S Z U : Set Space) :=
  S \ Z = U ∧ Nonempty (Unbounded.Piece w p ≃ Components U) ∧
    ∀ ds ∈ dots (p.countP fun z => z.r.length == 2),
      ∃ X : List U, X.Nodup ∧ (∀ y ∈ X, 1 ≤ PL.up y.val ∧ PL.up y.val < 3) ∧ X.length = ds.sum ∧
        ∀ f, Tait w f → ∃ c, (∀ i ∈ edges w, hue c i = f i) ∧
          (Passes p f ↔ ∃! g, Pigment w P U Z c g) ∧
          (Passes p f → (Word.mk p ds).deg = 2 * (X.length : ℤ) -
            2 * Sweep.euler S - Sweep.euler Z) ∧
          (∀ g, Pigment w P U Z c g → ∀ k < 3,
            Sweep.euler (Spherical.Fixed.band g (· ≠ k)) = Disk.euler p c k) ∧
          ∃ _ : Fintype {g // Pigment w P U Z c g}, ∀ {K : Type} [Field K] (s : Specialization K),
            let v := ∑ g : {g // Pigment w P U Z c g}, Shell.Boundary.value s X g.val
            v = s.coordinate p c ds ∧
            (Passes p f → v = s.product c p ds) ∧ (¬Passes p f → v = 0)

theorem Positioned.coordinates (m : Positioned α₀ Pₐ R) (D : StackProof w b₀ p R A V Z) :
    Coordinates Pₐ w p (restore m.pos '' half lens p A) (restore m.pos '' threads lens p Z)
      (restore m.pos '' core p A Z) := by
  have H := m.clear.ready D.toRealization
  obtain ⟨_,_,flat,_,_,wires,_,reg,⟨parts₀⟩,result⟩ := m.clear.onTape D
  refine ⟨?_,⟨parts₀.trans (parts m.pos _)⟩,?_⟩
  · rw [← Set.image_sdiff (restore m.pos).injective]
    exact congrArg (fun u => restore m.pos '' u) reg
  intro ds h
  obtain ⟨X,n,k,l,r⟩ := result ds h
  refine ⟨X.map (mark m.pos),n.map (mark_inj m.pos),?_,(List.length_map _).trans l,?_⟩
  · intro y hy
    obtain ⟨z,j,rfl⟩ := List.mem_map.mp hy
    exact k z j
  intro f t
  obtain ⟨c',e,u,g,a,i,y⟩ := r f t
  have tc' : Tait w (hue c') := by
    intro v j
    have d (b : ℕ) (h : b ∈ labels v) := e b (edge_iff.mpr ⟨_,j,h⟩)
    have a := d v.1 (by simp [labels])
    have b := d v.2.1 (by simp [labels])
    have c := d v.2.2 (by simp [labels])
    have k := t v j
    simp only [a,b,c]
    exact k
  let _ := i
  let j₀ := Fintype.ofEquiv _ (m.colors w p A Z c').symm
  refine ⟨c',e,u.trans (Equiv.existsUnique_congr
    ((parts m.pos (core p A Z)).symm.arrowCongr (Equiv.refl _)) (fun _ => m.paint _)).symm,
    ?_,?_,j₀,?_⟩
  · intro h'
    erw [List.length_map,restore_euler m.pos (covered flat),restore_euler m.pos (covered wires.poly)]
    exact g h'
  · intro f j k h'
    let _ : Finite (Components (core p A Z)) := Lift.finite D H
    rw [transport_band]
    have v := (m.paint f).mp j
    have e : Covered (Spherical.Fixed.band (f ∘ parts m.pos _) (· ≠ k)) := by
      erw [Lift.retained D H tc' v k]
      exact ((lens.along p).collar_euler (covered (D.marked.flat (retain c' k)))
        ((region_sub _ _).trans H.inside)).1
    rw [restore_euler _ e]
    exact Sweep.read (a _ v k h').2
  · intro K inst s
    dsimp only
    erw [m.sum D tc' s X]
    exact y s

end Prescribed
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
open JFlat.Disk.Unbounded.Shell.Boundary
open PL (atLevel xy)
variable {P₀ P₁ : Set PL.Plane} {L₁ : Camera 1} {q₀ : Path} {b₁ : Bool}

namespace Prescribed
variable {u v : PL.Plane} {α₀ : ℝ} {K₀ : Set PL.Plane}
variable {Pₐ : Diagram}
open Spherical.Fixed (Components atom transfer_at)

/-- The first three sets are the half, the indicated seams, and
their complement in the half. All collars use the original boundary
coordinates. The fourth set records the vertices in that plane. -/
structure Half (P : Diagram) (w : Web) (p : Path) (S Z U : Set Space) (V : Set PL.Plane) : Prop where
  poly : PL.Polyhedral S
  height : ∀ y ∈ S, 1 ≤ PL.up y
  seams : Wires Z
  subset : Z ⊆ S
  top : Product S (view P all)
  vertices : Product Z V
  dots : Coordinates P w p S Z U
  closure : S ∩ mirror '' S = lid (view P all)
  extension : Classified (Shell.Boundary.joint S S) (Shell.Boundary.joint Z Z)
  collar : ∀ y, 3 ≤ PL.up y → PL.up y ≤ 5 →
    (y ∈ Shell.Boundary.joint S S ↔ xy y ∈ view P all)

theorem Positioned.half (m : Positioned α₀ Pₐ R) (D : StackProof w b₀ p R A V Z)
    (t : Charted A V Z) :
    Half Pₐ w p (restore m.pos '' Joint.half lens p A) (restore m.pos '' threads lens p Z)
      (restore m.pos '' core p A Z) (large α₀ '' lens.diagram V) := by
  obtain ⟨a,b,c⟩ := m.boundary D t D t
  obtain ⟨d,g⟩ := m.products D
  obtain ⟨_,_,r,f,_,z,s,_⟩ := m.clear.onTape D
  refine ⟨restore_poly _ r,?_,restore_wires _ z,image_mono s,d,g,m.coordinates D,a,b,c⟩
  rintro _ ⟨x,h,rfl⟩
  exact (f x h).1

/-- Prepare the given polygonal graph once, before choosing a path.
Subdivision of the lifted sketch is allowed if each label keeps its
own trace. This includes the four stubs of a smoothing. -/
theorem prescribed (d : Plan Pₐ) :
    ∃ k, Positioned k Pₐ (raise k Pₐ) ∧ Curves (raise k Pₐ) ∧
      (∀ I, large k '' lens.diagram (showAt I (raise k Pₐ)) = view Pₐ I) ∧
      ∀ w b p R V, Matches k Pₐ R → Framed w b p R V →
        ∃ S Z U, Half Pₐ w p S Z U (large k '' lens.diagram V) := by
  obtain ⟨k,a,u⟩ := prepare d
  refine ⟨k,a,u,a.exact,?_⟩
  intro w b p R V j r
  have m : Positioned k Pₐ R := ⟨a.pos,a.fits,j⟩
  obtain ⟨A,Z,D,t⟩ := r.stack
  exact ⟨_,_,_,m.half D t⟩

variable {Good : Web → Sketch → Set Space → Prop}

/-- All polygon-only paths on the same registered lift have one
prescribed boundary. Neither the choice of path nor the assignment
of colors and dots enters the coordinate change. -/
theorem all_polygons (m : Positioned α₀ Pₐ R) (d : PlaneLaws Good) (g : Good w R V) :
    ∀ p, History w false p →
      ∃ S Z U, Half Pₐ w p S Z U (large α₀ '' lens.diagram V) := by
  intro p h
  obtain ⟨A,Z,D,j⟩ := (d.polygons h rfl g).stack
  exact ⟨_,_,_,m.half D j⟩

/-- If a fixed zip has a registered lower lift, any number of
different subsequent histories use the same prescribed upper web. -/
theorem after_zip {v : Web} (m : Positioned α₀ Pₐ R) (d : PlaneLaws Good) (w₀ : PlanarWeb w)
    (e : z.r.length = 1) (nc : z.cap = 0) (s : Step w z v [])
    (a : Drawing w R V) (y : Terminal.Smoothing w R V z Q)
    (j : SectorData Q V (ridges R V z) false) (g : Good v (push z Q.inner) W) :
    ∀ p, History v false p →
      ∃ S Z U, Half Pₐ w (z::p) S Z U (large α₀ '' lens.diagram V) := by
  intro p h
  have r : Framed w true (z::p) R V :=
    .add (by simp [e]) nc s w₀.loopless a y.window j.panel (d.polygons h rfl g)
  obtain ⟨A,Z,D,j⟩ := r.stack
  exact ⟨_,_,_,m.half D j⟩

end Prescribed
end Joint
end
end JFlat.Disk.Unbounded.Shell
