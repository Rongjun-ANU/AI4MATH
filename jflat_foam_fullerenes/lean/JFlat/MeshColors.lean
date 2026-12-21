/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Mesh

/-! Three incident triangles determine the seam condition. Deleting a
pigment gives precisely the union of the closures of the other facets. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh
noncomputable section
open Set Topology Rays
open scoped Classical
variable (M : Mesh) (f : Components M.regular → ℕ) (i : ℕ)

def seams : Set (Components M.regular × Components M.regular × Components M.regular) :=
  {t | ∃ (E : M.Wire) (A B C : M.Tile), M.star E.val = [A,B,C] ∧
    t = (M.owner A,M.owner B,M.owner C)}

def Proper := ∀ t ∈ M.seams, (f t.1,f t.2.1,f t.2.2) ∈ permutations3

def retained := {x | ∃ A : M.Tile, f (M.owner A) ≠ i ∧ x ∈ closure A.val}

theorem closed : IsClosed (M.retained f i) := by
  let _ : Finite M.Tile := M.tiles.finite_toSet
  have e : M.retained f i = ⋃ A : {A : M.Tile // f (M.owner A) ≠ i}, closure A.val.val := by
    ext x
    simp [retained]
  rw [e]
  exact isClosed_iUnion_of_finite fun _ => isClosed_closure

theorem regular_iff {x : XYZ} (h : x ∈ M.regular) :
    x ∈ M.retained f i ↔ f (atom h) ≠ i := by
  constructor
  · rintro ⟨A,n,k⟩
    rwa [M.incident A k h] at n
  · intro n
    obtain ⟨A,k⟩ := h.1
    exact ⟨A,by rwa [M.incident A k h],k⟩

theorem singular_in (p : M.Proper f) : M.singular ⊆ M.retained f i := by
  rintro x ⟨E,n,h⟩
  obtain ⟨A,B,C,e⟩ := List.length_eq_three.mp n
  have l : (f (M.owner A),f (M.owner B),f (M.owner C)) ∈ permutations3 :=
    p _ ⟨E,A,B,C,e,rfl⟩
  have ne : f (M.owner A) ≠ f (M.owner B) := by
    simp [permutations3] at l
    omega
  have a : E.val ⊆ closure A.val := (M.star_iff).mp (by rw [e]; simp)
  have b : E.val ⊆ closure B.val := (M.star_iff).mp (by rw [e]; simp)
  by_cases eq : f (M.owner A) = i
  · exact ⟨B,fun k => ne (eq.trans k.symm),closure_minimal b isClosed_closure h⟩
  · exact ⟨A,eq,closure_minimal a isClosed_closure h⟩

theorem surface : M.retained f i = band f (· ≠ i) := by
  ext x
  constructor
  · rintro ⟨A,n,k⟩
    have sub : A.val ⊆ (M.owner A).val := by
      intro y hy
      rw [M.incident A (subset_closure hy) (M.tile_regular A hy)]
      exact mem_connectedComponentIn (M.tile_regular A hy)
    exact mem_iUnion.mpr ⟨⟨_,n⟩,closure_mono sub k⟩
  · intro m
    obtain ⟨⟨⟨_,z,hz,rfl⟩,n⟩,h⟩ := mem_iUnion.mp m
    refine closure_minimal ?_ (M.closed f i) h
    intro y hy
    have k : y ∈ M.regular := connectedComponentIn_subset _ _ hy
    have eq : atom hz = atom k := Subtype.ext (connectedComponentIn_eq hy)
    exact (M.regular_iff f i k).mpr (eq ▸ (show f (atom hz) ≠ i from n))

theorem constant {U : Piece} (u : U ∈ M.pieces) (x : XYZ) (hx : x ∈ U)
    (h : x ∈ M.regular) : ∀ y ∈ U, ∃ k : y ∈ M.regular, atom h = atom k := by
  intro y hy
  have k : y ∈ M.regular := by
    refine ⟨M.covered.mpr ⟨U,u,hy⟩,?_⟩
    rintro ⟨E,l,m⟩
    have r : E.val ∈ M.pieces := by simp [pieces,E.property]
    exact h.2 ⟨E,l,M.frontier U u _ r y hy m hx⟩
  obtain ⟨A,m⟩ := h.1
  have r : A.val ∈ M.pieces := by simp [pieces,A.property]
  exact ⟨k,(M.incident A m h).symm.trans (M.incident A (M.frontier U u _ r x hx m hy) k)⟩

def label (U : Piece) : Option (Components M.regular) :=
  if h : ∃ x ∈ U, x ∈ M.regular then some (atom h.choose_spec.2) else none

theorem labelled {U : Piece} (u : U ∈ M.pieces) (p : M.Proper f) :
    Tester.leftIn f i (M.label U) = true ↔ U ⊆ M.retained f i := by
  unfold label
  split
  · rename_i h
    have hx := h.choose_spec.1
    have k := h.choose_spec.2
    simp only [Tester.leftIn,bne_iff_ne]
    constructor
    · intro n y hy
      obtain ⟨a,e⟩ := M.constant u _ hx k y hy
      exact (M.regular_iff f i a).mpr (by rwa [← e])
    · intro s
      exact (M.regular_iff f i k).mp (s hx)
  · rename_i h
    refine ⟨fun _ y hy => M.singular_in f i p ?_, fun _ => rfl⟩
    by_contra n
    exact h ⟨y,hy,M.covered.mpr ⟨U,u,hy⟩,n⟩

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh
