/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.RadialBoundaryResult

/-! Trace the singular and regular loci individually through each
collar and at their common reflection plane. -/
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

variable {L : Camera 1} {q : Path} {B : Tape} {W : Set Space} {d : Bool}
  {z : ℝ} {u : Plane}

namespace Clear

variable (h : Clear L R) (D : StackProof w b p R A V Z)
  (E : StackProof w d q R B V W)

include D h

theorem slice (s : S ⊆ region A all) (t : T ⊆ showAt all R)
    (e : ∀ v ∈ showAt all R, radius p • v ∈ S ↔ v ∈ T)
    (a : 3 ≤ z) (b : z ≤ 4) :
    atLevel u z ∈ (L.along p).collared S ↔ u ∈ L.diagram T := by
  have H := h.ready D.toRealization
  rw [Camera.collared,Extension.top a (by linarith)]
  constructor
  · rintro ⟨x,m,g⟩
    obtain ⟨v,j,rfl⟩ := H.iff_top.mpr ⟨s m,congrArg PL.up g⟩
    change (L.grow (Camera.radius_pos p)).map (radius p • v) = _ at g
    rw [L.scaled] at g
    exact ⟨_,⟨_,(e v j).mp m,rfl⟩,congrArg xy g⟩
  · rintro ⟨_,⟨v,j,rfl⟩,rfl⟩
    have k := t j
    have g := (L.top ((D.wires.part all).2 v k).le).mpr
      ⟨(D.wires.part all).2 v k,h v k⟩
    refine ⟨_,(e v k).mpr j,?_⟩
    rw [Camera.along,L.scaled]
    exact Prod.ext rfl (Prod.ext rfl g)

theorem seams (a : 3 ≤ z) (b : z ≤ 4) :
    atLevel u z ∈ (L.along p).collared Z ↔ u ∈ L.diagram V := by
  apply h.slice D D.parts.inside _ _ a b
  · intro v j
    obtain ⟨y,_,r⟩ := D.graph.vertices v j
    exact Shell.sub (· = y.1) R (r y.1 (by simp [JFlat.labels]))
  · intro v j
    exact D.parts.rim v ((D.wires.part all).2 v j)

theorem regular (a : 3 ≤ z) (b : z ≤ 4) :
    atLevel u z ∈ (L.along p).collared (openPart A Z) ↔ u ∈ L.diagram (showAt all R \ V) := by
  apply h.slice D sdiff_subset sdiff_subset _ a b
  intro v j
  have r : radius p • v ∈ region A all := (h.ready D.toRealization).sub ⟨v,j,rfl⟩
  rw [mem_sdiff,mem_sdiff,and_iff_right r,and_iff_right j]
  exact not_congr (D.parts.rim v ((D.wires.part all).2 v j))

include E

theorem contact {U : Set Plane} (s : S ⊆ region A all) (t : T ⊆ region B all)
    (a : ∀ u, atLevel u 4 ∈ (L.along p).collared S ↔ u ∈ U)
    (b : ∀ u, atLevel u 4 ∈ (L.along q).collared T ↔ u ∈ U) :
    (L.along p).collared S ∩ mirror '' (L.along q).collared T = lid U := by
  have fix (v : Plane) : mirror (atLevel v 4) = atLevel v 4 := by
    change atLevel v (8-4) = atLevel v 4
    norm_num
  ext x
  constructor
  · intro k
    have g := (h.glue D.toRealization E.toRealization).contact.subset
      (inter_subset_inter ((L.along p).mono s) (image_mono ((L.along q).mono t)) k)
    obtain ⟨u,_,rfl⟩ := g
    exact ⟨u,(a _).mp k.1,rfl⟩
  · rintro ⟨u,m,rfl⟩
    exact ⟨(a u).mpr m,_,(b u).mpr m,fix u⟩

theorem seam_contact :
    (L.along p).collared Z ∩ mirror '' (L.along q).collared W = lid (L.diagram V) :=
  h.contact D E D.parts.inside E.parts.inside
    (fun _ => h.seams D (by norm_num) le_rfl) (fun _ => h.seams E (by norm_num) le_rfl)

theorem regular_contact :
    (L.along p).collared (openPart A Z) ∩ mirror '' (L.along q).collared (openPart B W) =
      lid (L.diagram (showAt all R \ V)) :=
  h.contact D E sdiff_subset sdiff_subset
    (fun _ => h.regular D (by norm_num) le_rfl) (fun _ => h.regular E (by norm_num) le_rfl)

theorem agree (e : Uses w R)
    {f : Components ((L.along p).collared (openPart A Z)) → ℕ}
    {g : Components ((L.along q).collared (openPart B W)) → ℕ}
    (a : Painted w p R A Z (L.along p) c f)
    (b : Painted w q R B W (L.along q) c g)
    (m : x ∈ (L.along p).collared (openPart A Z))
    (n : y ∈ (L.along q).collared (openPart B W))
    (eq : mirror y = x) : f (atom m) = g (atom n) := by
  have t := (h.regular_contact D E).subset ⟨m,_,n,eq⟩
  obtain ⟨_,⟨_,⟨v,⟨j,_⟩,rfl⟩,rfl⟩,rfl⟩ := t
  have y' : y = atLevel (xy (L.map v)) 4 := by
    apply mirror.injective
    rw [eq]
    change _ = atLevel (xy (L.map v)) (8-4)
    norm_num
  subst y
  obtain ⟨a',ha,_,k⟩ := shown.mp j
  let i : Label w := ⟨a'.1,e a' ha⟩
  have z : xy (L.map v) ∈ L.diagram (edge R i.val) :=
    ⟨_,⟨v,shown.mpr ⟨a',ha,rfl,k⟩,rfl⟩,rfl⟩
  have r (p : Path) : xy (L.map v) ∈ (L.along p).diagram (rimAt R p i) := by
    change xy (L.map v) ∈ (L.along p).diagram (Boundary.rim R p (· = i.val))
    rw [L.common]
    exact z
  exact (a.2.2 i _ (r p) m).trans (b.2.2 i _ (r q) n).symm

end Clear

end
end JFlat.Disk.Unbounded.Shell.Boundary
