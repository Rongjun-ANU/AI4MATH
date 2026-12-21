/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.CollarParts
import JFlat.ProjectedFlat

/-! Start from a compact polyhedral subset of a half-space. Its
intersection with the boundary plane is the prescribed diagram.
The regular part of that slice consists of the open edges. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic
noncomputable section
open Set Topology MarkedInput
open Rays (XYZ)
open scoped Classical
variable {w : Web} {V : View w}

open Extension
open PL (xy atLevel)

theorem polygon_of_support {b : Bool} {e : Expression} (P : Supported w b e) (V : View w) :
    PL.Polygonal V.diagram := by
  obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil e.terms (show e.terms ≠ [] by
    intro h
    have m := (Bool.and_eq_true_iff.mp P.valid).1
    simp [h] at m)
  exact (P.alignment ⟨u,hu⟩).common.polygonal V

structure Half (V : View w) where
  level : ℝ
  positive : 0 < level
  support : Piece
  poly : PL.Polyhedral support
  singular : Piece
  graph : Sweep.Wires singular
  inside : singular ⊆ support
  bounds : ∀ x ∈ support, 0 < PL.up x ∧ PL.up x ≤ level
  lid : ∀ u, atLevel u level ∈ support ↔ u ∈ V.diagram
  edge : ∀ u, atLevel u level ∈ support \ singular ↔ ∃ e ∈ edges w, rim V e u
  dots : List (↥(support \ singular))
  distinct : dots.Nodup
  interior : ∀ x ∈ dots, PL.up x.val < level

namespace Half
variable (A : Half V)

abbrev regular := A.support \ A.singular

theorem below : Below A.level A.support := fun _ h => (A.bounds _ h).2
theorem wires : Below A.level A.singular := fun _ h => A.below _ (A.inside h)
theorem flat : Below A.level A.regular := fun _ h => A.below _ h.1

theorem surface (h : PL.Polygonal V.diagram) :
    PL.Polyhedral (pad A.level A.support) := by
  have col : Extension.column A.level A.support =
      PL.axis A.level 1 '' PL.liftSet atLevel V.diagram := by
    ext y
    constructor
    · rintro ⟨a,b,c⟩
      refine ⟨atLevel (xy y) (PL.up y-A.level),
        ⟨_,(A.lid _).mp c,_,⟨by linarith,by linarith⟩,rfl⟩,?_⟩
      change atLevel (xy y) (A.level+1*(PL.up y-A.level)) = y
      rw [show A.level+1*(PL.up y-A.level) = PL.up y by ring]
      rfl
    · rintro ⟨_,⟨u,c,t,⟨a,b⟩,rfl⟩,rfl⟩
      change A.level ≤ A.level + 1*t ∧ A.level + 1*t ≤ A.level + 1 ∧ atLevel u A.level ∈ A.support
      exact ⟨by linarith,by linarith,(A.lid u).mpr c⟩
  rw [Extension.split A.below,col]
  exact .join A.poly ((PL.prism h).axis_image _ _)

def sites := {u | atLevel u A.level ∈ A.singular}

theorem sites_finite : A.sites.Finite := by
  refine ((knots w).finite_toSet.image
    (fun v => xy (V.project ((64:ℝ) • point v)))).subset ?_
  intro u m
  obtain ⟨_,⟨z,⟨e,he,hz⟩,rfl⟩,rfl⟩ := (A.lid u).mp (A.inside m)
  by_cases h : ∃ v ∈ knots w, z = point v
  · obtain ⟨v,hv,rfl⟩ := h
    exact ⟨v,hv,rfl⟩
  exact False.elim (((A.edge _).mpr ⟨e,he,z,hz,h,rfl⟩).2 m)

theorem columns (U : Set PL.Plane) (h : U.Finite) :
    Sweep.Wires (⋃ u ∈ U, Sweep.Between (atLevel u A.level) (atLevel u (A.level+1))) := by
  induction U, h using Set.Finite.induction_on with
  | empty => simp; exact .nil
  | insert _ _ ih =>
    rw [biUnion_insert]
    exact Sweep.Pieces.cons ⟨_,_,rfl⟩ ih

theorem graph_pad : Sweep.Wires (pad A.level A.singular) := by
  have seg (u : PL.Plane) (t : ℝ) :
      PL.Cone.ray (atLevel u A.level) (atLevel u (A.level+1)) t = atLevel u (A.level+t) := by
    simp [PL.Cone.ray,atLevel]
    constructor
    · ring
    constructor <;> ring
  have e : Extension.column A.level A.singular =
      ⋃ u ∈ A.sites, Sweep.Between (atLevel u A.level) (atLevel u (A.level+1)) := by
    ext y
    simp only [mem_iUnion,Sweep.Between,mem_image]
    constructor
    · rintro ⟨a,b,c⟩
      refine ⟨xy y,c,PL.up y-A.level,⟨by linarith,by linarith⟩,?_⟩
      rw [seg,add_sub_cancel]
      rfl
    · rintro ⟨u,c,t,⟨a,b⟩,rfl⟩
      rw [seg]
      change A.level ≤ A.level+t ∧ A.level+t ≤ A.level+1 ∧ _
      exact ⟨by linarith,by linarith,c⟩
  rw [Extension.split A.wires,e]
  exact A.graph.join (A.columns A.sites A.sites_finite)

def appendDot (x : ↥A.regular) : ↥(pad A.level A.support \ pad A.level A.singular) :=
  ⟨x.val,by rw [Extension.remove]; exact into A.flat x.property⟩

def collar (h : PL.Polygonal V.diagram) : Carrier V where
  level := A.level
  positive := A.positive
  support := pad A.level A.support
  poly := A.surface h
  singular := pad A.level A.singular
  graph := A.graph_pad
  inside := fun _ m => ⟨m.1,A.inside m.2⟩
  bounds x m := ⟨lt_of_lt_of_le (A.bounds _ m.2).1 (min_le_left _ _),m.1⟩
  product u _ a b := (Extension.top a b).trans (A.lid u)
  edge u z a b := by rw [Extension.remove,Extension.top a.le b]; exact A.edge u
  dots := A.dots.map A.appendDot
  distinct := A.distinct.map (fun _ _ k => Subtype.ext (show (A.appendDot _).val = (A.appendDot _).val from congrArg Subtype.val k))
  interior := by
    intro x m
    obtain ⟨y,g,rfl⟩ := List.mem_map.mp m
    exact lt_trans (A.interior y g) (by linarith)

variable (h : PL.Polygonal V.diagram)

theorem padded : (A.collar h).regular = pad A.level A.regular := Extension.remove _ _ _

def parts := extend A.flat (A.padded h)
def degree := 2 * (A.dots.length : ℤ) - 2 * Sweep.euler A.support - Sweep.euler A.singular

theorem grade : (A.collar h).degree = A.degree := by
  simp only [Carrier.degree,collar,degree,List.length_map,
    (preserve (Sweep.covered A.poly) A.below).2,(preserve (Sweep.covered A.graph.poly) A.wires).2]

end Half

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic
