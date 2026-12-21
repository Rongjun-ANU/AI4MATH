/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.RadialBoundaryPaint

/-! For a single planar chart fixed from the sketch, place every dot in
the flattened half and evaluate directly on its collared regular locus. -/
namespace JFlat.Disk.Unbounded.Shell.Boundary
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space Plane xy up atLevel)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {x y : Space} {r : ℝ}
open Spherical.Fixed (Components atom)
open Extension (flatten)
variable {R : Sketch} {w : Web} {p : Path} {b : Bool} {A : Tape} {V Z : Set Space}
  {c : Paint} {k : ℕ} {C : Camera (radius p)}

open Roots Exhaust
variable {K : Type} [Field K] {ds : List ℕ} {X : List (openPart A Z)}

def value (s : Specialization K) (Y : List S) (g : Components S → ℕ) :=
  s.surface (fun k => Sweep.euler (Spherical.Fixed.band g (· ≠ k))) *
    ((Y.map (fun y => g (atom y.property))).map s.x).prod

namespace Lift
variable (D : StackProof w b p R A V Z)
  (H : C.Fits (region A all) (rim R p all))
  {f : Components (C.collared (openPart A Z)) → ℕ}

def dot (H : C.Fits (region A all) (rim R p all)) (x : openPart A Z) :
    C.collared (openPart A Z) :=
  ⟨C.map x.val,C.basic (source H Z) x.property⟩

include H in
theorem distinct : Function.Injective (dot (Z := Z) H) := by
  intro x y e
  exact Subtype.ext (C.inj (source H Z x.2) (source H Z y.2) (congrArg Subtype.val e))

include H in
theorem inside {l : List ℕ} (u : Placed w p R A Z l X) :
    ∀ y ∈ X.map (dot H), 1 ≤ PL.up y.val ∧ PL.up y.val < 3 := by
  intro y m
  obtain ⟨x,j,rfl⟩ := List.mem_map.mp m
  have g := source H Z x.property
  have a := C.bounds g
  exact ⟨a.1,lt_of_le_of_ne a.2 fun h => (u.interior x j).ne ((C.top g).mp h).1⟩

include H in
theorem dot_color : (X.map (dot H)).map (fun y => f (atom y.property)) =
    X.map (fun x => pull H f (atom x.property)) := by
  rw [List.map_map]
  exact List.map_congr_left fun x _ => congrArg f (C.base (source H Z) x.property).symm

include D H

theorem invariant (t : Tait w (hue c)) (q : Painted w p R A Z C c f)
    (s : Specialization K) (X : List (openPart A Z)) :
    value s (X.map (dot H)) f = evaluate s X (pull H f) := by
  have read : (fun k => Sweep.euler (Spherical.Fixed.band f (· ≠ k))) =
      (fun k => Sweep.euler (Spherical.Fixed.band (pull H f) (· ≠ k))) := by
    funext k
    rw [retained D H t q,D.retained t (recover D H t q)]
    exact (C.collar_euler (covered (D.marked.flat (retain c k)))
      ((region_sub _ _).trans H.inside)).2
  rw [value,evaluate,read,dot_color]

@[instance_reducible] def fintype (D : StackProof w b p R A V Z)
    (H : C.Fits (region A all) (rim R p all)) (t : Tait w (hue c)) :
    Fintype {f // Painted w p R A Z C c f} :=
  Fintype.ofEquiv _ (identify D H t [])

theorem sum (t : Tait w (hue c)) (u : Placed w p R A Z (dotList p ds) X)
    (s : Specialization K) [Fintype {f // Painted w p R A Z C c f}] :
    (∑ f : {f // Painted w p R A Z C c f}, value s (X.map (dot H)) f.val) =
      s.coordinate p c ds := by
  let _ := D.colors t
  rw [← D.sum t u s]
  apply Fintype.sum_equiv (colors D H t)
  exact fun f => invariant D H t f.property s X

end Lift

/-- The collared spatial result for one path, after fixing the chart
independently of any paint or dot data. -/
def RealizedOn (w : Web) (b : Bool) (p : Path) (R : Sketch) (V : Set Space) (L : Camera 1)
    (A : Tape) (Z : Set Space) :=
  let C := L.along p
  StackProof w b p R A V Z ∧
    C.Fits (region A all) (rim R p all) ∧
    PL.Polyhedral (C.collared (region A all)) ∧
    (∀ y ∈ C.collared (region A all), 1 ≤ PL.up y ∧ PL.up y ≤ 4) ∧
    (∀ z ∈ Icc (3:ℝ) 4, ∀ u, atLevel u z ∈ C.collared (region A all) ↔
      u ∈ L.diagram (showAt all R)) ∧
    Wires (C.collared Z) ∧ C.collared Z ⊆ C.collared (region A all) ∧
    C.collared (region A all) \ C.collared Z = C.collared (openPart A Z) ∧
    Nonempty (Unbounded.Piece w p ≃ Components (C.collared (openPart A Z))) ∧
    ∀ ds ∈ dots (p.countP fun z => z.r.length == 2),
      ∃ X : List (C.collared (openPart A Z)), X.Nodup ∧
        (∀ y ∈ X, 1 ≤ PL.up y.val ∧ PL.up y.val < 3) ∧ X.length = ds.sum ∧
        ∀ f, Tait w f → ∃ c, (∀ i ∈ edges w, hue c i = f i) ∧
          (Passes p f ↔ ∃! g, Painted w p R A Z C c g) ∧
          (Passes p f → (Word.mk p ds).deg = 2 * (X.length : ℤ) -
            2 * Sweep.euler (C.collared (region A all)) - Sweep.euler (C.collared Z)) ∧
          (∀ g, Painted w p R A Z C c g → ∀ k < 3,
            Spherical.Fixed.band g (· ≠ k) = C.collared (sectionSet A c k) ∧
            Measure 3 (char (Spherical.Fixed.band g (· ≠ k))) (Disk.euler p c k)) ∧
          ∃ _ : Fintype {g // Painted w p R A Z C c g}, ∀ {K : Type} [Field K] (s : Specialization K),
            let v := ∑ g : {g // Painted w p R A Z C c g}, value s X g.val
            v = s.coordinate p c ds ∧
            (Passes p f → v = s.product c p ds) ∧ (¬Passes p f → v = 0)

theorem Clear.onTape {L : Camera 1} (h : Clear L R) (D : StackProof w b p R A V Z) :
    RealizedOn w b p R V L A Z := by
  let C := L.along p
  have H := h.ready D.toRealization
  refine ⟨D,H,H.poly,fun _ => C.positive_height H.inside,?_,
    Lift.wires D H,C.mono D.parts.inside,Lift.regular D H,
    ⟨D.cover.components.trans (C.parts (Lift.source H Z))⟩,?_⟩
  · intro z j u
    rw [← L.common R p]
    exact H.product j.1 j.2
  intro ds hd
  obtain ⟨X,m⟩ := D.place _ (dot_support D.path ds)
  have shape : (p.flatMap dotLabels).length = ds.length := by
    rw [Spherical.Schedule.exponents hd,FaceDegree.dot_count,D.path.labels.2.2]
  have n := m.count.trans (expand_length shape)
  refine ⟨X.map (Lift.dot H),m.distinct.map (Lift.distinct H),Lift.inside H m,
    (List.length_map _).trans n,?_⟩
  intro f t
  obtain ⟨c,read,tc,g⟩ := D.path.paint t
  refine ⟨c,read,g.trans (Lift.extension D H tc),?_,?_,Lift.fintype D H tc,?_⟩
  · intro v
    rw [List.length_map,n]
    exact Lift.degree D H tc (g.mp v) ds
  · intro j q k hk
    exact ⟨Lift.retained D H tc q k,Lift.euler D H tc q hk⟩
  · intro K inst s
    let _ := Lift.fintype D H tc
    dsimp only
    rw [Lift.sum D H tc m s]
    exact ⟨rfl,fun v => s.success D.path tc (g.mp v) ds shape,
      fun v => s.failure D.path tc (mt g.mpr v) ds⟩

def Realized (w : Web) (b : Bool) (p : Path) (R : Sketch) (V : Set Space) (L : Camera 1) :=
  ∃ A Z, RealizedOn w b p R V L A Z

theorem Clear.realized {L : Camera 1} (h : Clear L R) (D : StackProof w b p R A V Z) :
    Realized w b p R V L := ⟨A,Z,h.onTape D⟩

/-- One planar drawing works simultaneously for every route on a given
sketch, including different path lengths and all choices of dots. -/
theorem planar_routes (d : Curves R) :
    ∃ L : Camera 1, Clear L R ∧ PL.Polygonal (L.diagram (showAt all R)) ∧
      ∀ w b p V, Route w b p R V → Uses w R → Realized w b p R V L := by
  obtain ⟨L,h⟩ := avoid zero_lt_one (d.part all).1
  refine ⟨L,h,polygon (L.wires (d.part all).1 (fun x m => ((d.part all).2 x m).le)),?_⟩
  intro w b p V i u
  obtain ⟨A,Z,D⟩ := i.stack d u
  exact Clear.realized h D

end
end JFlat.Disk.Unbounded.Shell.Boundary
