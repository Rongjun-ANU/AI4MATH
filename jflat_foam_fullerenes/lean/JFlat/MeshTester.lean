/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.MeshLinks

/-! Register a collared triangulation without supplying any numerical
data, facet labels, seam triples or extension lists. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular
noncomputable section
open Set Topology Rays MarkedInput Radial Roots
variable {w : Web} {V : View w} {a : Input}

structure Drawing (V : View w) where
  mesh : Mesh
  height : ℝ
  positive : 0 < height
  limits : ∀ x ∈ mesh.support, 0 < PL.up x ∧ PL.up x ≤ height + 1
  links : mesh.OrdinaryAt (height + 1)
  product : ∀ u z, height ≤ z → z ≤ height + 1 →
    (PL.atLevel u z ∈ mesh.support ↔ u ∈ V.diagram)
  openEdge : ∀ u z, height < z → z ≤ height + 1 →
    (PL.atLevel u z ∈ mesh.regular ↔ ∃ e ∈ edges w, rim V e u)
  marks : List (↥mesh.regular)
  distinct : marks.Nodup
  interior : ∀ x ∈ marks, PL.up x.val < height + 1

namespace Drawing
variable (D : Drawing V)

def tester : Tester V where
  height := D.height
  positive := D.positive
  support := D.mesh.support
  compact := D.mesh.compact
  polyhedral := D.mesh.polyhedral
  limits := D.limits
  product := D.product
  regular := D.mesh.regular
  subset := sdiff_subset
  finite := D.mesh.finite
  openEdge := D.openEdge
  marks := D.marks
  distinct := D.distinct
  interior := D.interior
  seams := D.mesh.seams
  cells := D.mesh.cells

abbrev body := D.tester.body

theorem degree :
    D.body.degree = 2 * (D.marks.length : ℤ) - 2 * D.mesh.euler D.mesh.support -
      D.mesh.euler D.mesh.singular := by
  rw [← D.mesh.total,← D.mesh.singular_count]
  rfl

theorem coloring (c : Paint) (f : Components D.mesh.regular → ℕ) :
    D.body.legal c f ↔
      (∀ i, f i < 3) ∧
      (∀ (E : D.mesh.Wire) (A B C : D.mesh.Tile), D.mesh.star E.val = [A,B,C] →
        (f (D.mesh.owner A),f (D.mesh.owner B),f (D.mesh.owner C)) ∈ permutations3) ∧
      ∀ e ∈ edges w, ∀ u, rim V e u → ∀ h : PL.atLevel u (D.height + 1) ∈ D.mesh.regular,
        f (atom h) = hue c e := by
  constructor
  · rintro ⟨ok,k,h⟩
    exact ⟨ok,fun E A B C eq => k _ ⟨E,A,B,C,eq,rfl⟩,h⟩
  · rintro ⟨ok,k,h⟩
    refine ⟨ok,?_,h⟩
    rintro _ ⟨E,A,B,C,eq,rfl⟩
    exact k E A B C eq

theorem count (c : Paint) (f : {f // D.body.legal c f}) (i : ℕ) :
    D.body.count c f i = D.mesh.euler (band f.val (· ≠ i)) :=
  D.mesh.retained_count f.val i f.property.2.1

end Drawing

def all : Selection := ⟨fun {_} {V} T => AtRim V ∧ ∃ D : Drawing V, D.tester = T⟩

theorem enters (G : Geometry a) (h : AtRim V) (D : Drawing V) :
    Registered (G.sources (initial all)) D.body :=
  realize_tester G D.tester ⟨h,D,rfl⟩ h

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular
