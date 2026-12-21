/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ClosedKR

/-! A finite triangulation in three-space. Incidence is containment in
a closure. Only the open simplices occur in the three lists. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular
noncomputable section
open Set Topology Rays
open scoped Classical

abbrev Piece := Set XYZ

def Segment (E : Piece) :=
  ∃ a b : XYZ, a ≠ b ∧ E = {x | ∃ t : ℝ, 0 < t ∧ t < 1 ∧ x = (1-t) • a + t • b} ∧
    closure E = E ∪ {a,b}

def Triangle (A : Piece) :=
  ∃ a b c : XYZ, Sewn.Film.Independent a b c ∧
    A = {x | ∃ r s t : ℝ, 0 < r ∧ 0 < s ∧ 0 < t ∧ r+s+t = 1 ∧ x = Tri.bary a b c r s t} ∧
    closure A = Tri.page a b c

structure Mesh where
  vertices : List Piece
  wires : List Piece
  tiles : List Piece
  unique : (vertices ++ wires ++ tiles).Nodup
  point : ∀ U ∈ vertices, ∃ x, U = {x}
  wire : ∀ E ∈ wires, Segment E
  tile : ∀ A ∈ tiles, Triangle A
  connected : ∀ A ∈ tiles, IsConnected A
  bounded : ∀ A ∈ tiles, IsCompact (closure A)
  separate : ∀ U ∈ vertices ++ wires ++ tiles, ∀ V ∈ vertices ++ wires ++ tiles,
    U ≠ V → Disjoint U V
  partition : ∀ x, (∃ U ∈ vertices ++ wires ++ tiles, x ∈ U) ↔ ∃ A ∈ tiles, x ∈ closure A
  frontier : ∀ U ∈ vertices ++ wires ++ tiles, ∀ V ∈ vertices ++ wires ++ tiles,
    ∀ x ∈ U, x ∈ closure V → U ⊆ closure V
  maximal : ∀ A ∈ tiles, ∀ E ∈ wires, Disjoint A (closure E)
  face : ∀ A ∈ tiles, ∀ B ∈ tiles, ∀ x ∈ A, x ∈ closure B → A = B

namespace Mesh
variable (M : Mesh)

abbrev Tile := {A // A ∈ M.tiles}
abbrev Wire := {E // E ∈ M.wires}
abbrev pieces := M.vertices ++ M.wires ++ M.tiles
def support := {x | ∃ A : M.Tile, x ∈ closure A.val}
def star (U : Piece) := M.tiles.attach.filter fun A => decide (U ⊆ closure A.val)
def singular := {x | ∃ E : M.Wire, (M.star E.val).length = 3 ∧ x ∈ closure E.val}
def regular := M.support \ M.singular

theorem star_iff {U : Piece} {A : M.Tile} : A ∈ M.star U ↔ U ⊆ closure A.val := by
  simp [star]

theorem covered {x : XYZ} : x ∈ M.support ↔ ∃ U ∈ M.pieces, x ∈ U := by
  rw [M.partition x]
  constructor
  · rintro ⟨A,h⟩
    exact ⟨_,A.property,h⟩
  · rintro ⟨A,m,h⟩
    exact ⟨⟨A,m⟩,h⟩

theorem present {U : Piece} (h : U ∈ M.pieces) : U.Nonempty := by
  rcases List.mem_append.mp h with m|m
  · rcases List.mem_append.mp m with p|e
    · obtain ⟨x,rfl⟩ := M.point _ p
      exact ⟨x,rfl⟩
    · obtain ⟨a,b,_,rfl,_⟩ := M.wire _ e
      exact ⟨_,1/2,by norm_num,by norm_num,rfl⟩
  · exact (M.connected _ m).1

theorem compact : IsCompact M.support := by
  have e : M.support = ⋃ A ∈ {A | A ∈ M.tiles}, closure A := by
    ext x
    rw [M.covered,M.partition]
    simp
  rw [e]
  exact M.tiles.finite_toSet.isCompact_biUnion M.bounded

theorem polyhedral : PL.Polyhedral M.support := by
  let _ : Finite M.Tile := M.tiles.finite_toSet
  have e : M.support = ⋃ A : M.Tile, closure A.val := by ext; simp [support]
  rw [e]
  apply Radial.Spatial.finite_union
  intro A
  obtain ⟨a,b,c,_,_,t⟩ := M.tile _ A.property
  rw [t]
  exact Tri.flat _ _ _

theorem tile_regular (A : M.Tile) : A.val ⊆ M.regular := by
  intro x hx
  refine ⟨⟨A,subset_closure hx⟩,?_⟩
  rintro ⟨E,_,m⟩
  exact Set.disjoint_left.mp (M.maximal _ A.property _ E.property) hx m

def owner (A : M.Tile) : Components M.regular :=
  atom (M.tile_regular A (M.connected _ A.property).1.choose_spec)

theorem incident (A : M.Tile) {x : XYZ} (m : x ∈ closure A.val) (h : x ∈ M.regular) :
    M.owner A = atom h := by
  let C := M.regular ∩ closure A.val
  have s : A.val ⊆ C := subset_inter (M.tile_regular A) subset_closure
  have co : IsPreconnected C :=
    (M.connected _ A.property).2.subset_closure s inter_subset_right
  exact Subtype.ext (connectedComponentIn_eq
    (co.subset_connectedComponentIn (s (M.connected _ A.property).1.choose_spec)
      inter_subset_left (show x ∈ C from ⟨h,m⟩)))

theorem onto : Function.Surjective M.owner := by
  intro i
  refine components_induction (P := fun C => ∃ A, M.owner A = C) ?_ i
  intro x hx
  obtain ⟨A,h⟩ := hx.1
  exact ⟨A,M.incident A h hx⟩

theorem finite : Finite (Components M.regular) := by
  let _ : Finite M.Tile := M.tiles.finite_toSet
  exact Finite.of_surjective M.owner M.onto

end Mesh
end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular
