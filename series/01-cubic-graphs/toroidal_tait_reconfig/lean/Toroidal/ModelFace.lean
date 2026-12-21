import Toroidal.DevelopedBoundary
import Toroidal.MarkedGluing

/-! Marked parameter hexagon above a standard lattice face. The indices
start at A(0,0) along the up-colored edge and follow the positive rotation. -/
namespace Toroidal.ModelFace
open Dir TorusCover FlatHexagons EmbeddedHoneycomb HexagonWalls DevelopedBoundary TopologicalGraph Set Topology
noncomputable section
abbrev Hex := MarkedGluing.Hex
abbrev Wall := {p : Plane // FlatHexagons.gauge p=1}

def source : Fin 6 → Grid := ![0,(1,0),(1,0),(0,1),(0,1),0]
def color : Fin 6 → Dir := ![.up,.flat,.left,.up,.flat,.left]
def backward : Fin 6 → Bool := ![false,true,false,true,false,true]
def clock (i : Fin 6) (t : unitInterval) := if backward i then unitInterval.symm t else t
def side (i : Fin 6) (t : unitInterval) := HexagonWalls.edge (source i) (color i) (clock i t).val
def corner (i : Fin 6) := side i 0

private theorem side_coords (i : Fin 6) (t : unitInterval) : side i t=
    (![ ((-1+2*t.val)/3,(-1-t.val)/3),((1+t.val)/3,(-2+t.val)/3),
        ((2-t.val)/3,(-1+2*t.val)/3),((1-2*t.val)/3,(1+t.val)/3),
        ((-1-t.val)/3,(2-t.val)/3),((-2+t.val)/3,(1-2*t.val)/3)] : Fin 6 → Plane) i := by
  fin_cases i <;> apply Prod.ext <;>
    norm_num [side,source,color,clock,backward,HexagonWalls.edge,standardA,standardB,
      HexagonCover.generator,integerGrid,unitInterval.coe_symm_eq] <;> ring

private theorem joined (i : Fin 6) : side i 1=corner (i+1) := by
  fin_cases i <;> norm_num [corner,side_coords]
private def path (i : Fin 6) : Path (corner i) (corner (i+1)) :=
  ⟨⟨side i,by fin_cases i <;> unfold side clock HexagonWalls.edge <;> simp [backward] <;> constructor <;> fun_prop⟩,rfl,joined i⟩

theorem on_face (i : Fin 6) (t : unitInterval) : FlatHexagons.gauge (side i t)=1 := by
  have z := t.property.1; have o := t.property.2
  have eq : ∀ x y z : ℝ, max |x| (max |y| |z|)=1 ↔
      (|x|≤1 ∧ |y|≤1 ∧ |z|≤1) ∧ (1≤|x| ∨ 1≤|y| ∨ 1≤|z|) := by
    intro x y z; rw [le_antisymm_iff,max_le_iff,max_le_iff,le_max_iff,le_max_iff]
  fin_cases i <;> rw [side_coords] <;> norm_num [FlatHexagons.gauge,eq,abs_le,le_abs] <;> grind

theorem all_sides (p : Wall) : ∃ i t, side i t=p.val := by
  obtain ⟨⟨x,y⟩,hp⟩ := p
  have bound := hp.le
  simp [FlatHexagons.gauge,max_le_iff,abs_le] at bound
  have line : |2*x+y|=1 ∨ |x+2*y|=1 ∨ |x-y|=1 := by
    change max _ (max _ _)=1 at hp
    rcases le_total |2*x+y| (max |x+2*y| |x-y|) with low|high
    · rw [max_eq_right low] at hp
      rcases le_total |x+2*y| |x-y| with l|h
      · exact Or.inr (Or.inr ((max_eq_right l).symm.trans hp))
      · exact Or.inr (Or.inl ((max_eq_left h).symm.trans hp))
    · exact Or.inl ((max_eq_left high).symm.trans hp)
  have test {n : ℝ} (h : |n|=1) : n=1 ∨ n= -1 := (abs_eq (by norm_num)).1 h
  rcases line with h|h|h <;> rcases test h with h|h
  · refine ⟨2,⟨2-3*x,by constructor <;> linarith⟩,?_⟩
    rw [side_coords]; apply Prod.ext <;> norm_num <;> linarith
  · refine ⟨5,⟨3*x+2,by constructor <;> linarith⟩,?_⟩
    rw [side_coords]; apply Prod.ext <;> norm_num <;> linarith
  · refine ⟨3,⟨(1-3*x)/2,by constructor <;> linarith⟩,?_⟩
    rw [side_coords]; apply Prod.ext <;> norm_num <;> linarith
  · refine ⟨0,⟨(3*x+1)/2,by constructor <;> linarith⟩,?_⟩
    rw [side_coords]; apply Prod.ext <;> norm_num <;> linarith
  · refine ⟨1,⟨3*x-1,by constructor <;> linarith⟩,?_⟩
    rw [side_coords]; apply Prod.ext <;> norm_num <;> linarith
  · refine ⟨4,⟨-3*x-1,by constructor <;> linarith⟩,?_⟩
    rw [side_coords]; apply Prod.ext <;> norm_num <;> linarith

private def draw := realize cycleEnds corner path

private theorem simple : IsEmbedding draw := by
  apply TopologicalGraph.embedding
  · intro i j eq; fin_cases i <;> fin_cases j <;> first | rfl | norm_num [corner,side_coords,Prod.ext_iff] at eq
  · intro i t z o j eq
    have lo : 0<t.val := lt_of_le_of_ne t.property.1 (fun h => z (Subtype.ext h.symm))
    have hi : t.val<1 := lt_of_le_of_ne t.property.2 (fun h => o (Subtype.ext h))
    change side i t=side j 0 at eq
    fin_cases i <;> fin_cases j <;> norm_num [side_coords,Prod.ext_iff] at eq <;> grind
  · intro i t z o j s eq
    have lo : 0<t.val := lt_of_le_of_ne t.property.1 (fun h => z (Subtype.ext h.symm))
    have hi : t.val<1 := lt_of_le_of_ne t.property.2 (fun h => o (Subtype.ext h))
    have s₀ := s.property.1; have s₁ := s.property.2
    change side i t=side j s at eq
    fin_cases i <;> fin_cases j <;> norm_num [side_coords,Prod.ext_iff] at eq ⊢ <;>
      first | exact Subtype.ext (by linarith) | grind

private theorem image : range draw={p | FlatHexagons.gauge p=1} := by
  rw [draw,realize_range]; ext x; constructor
  · rintro (⟨i,rfl⟩|h)
    · exact on_face i 0
    · obtain ⟨i,t,rfl⟩ := mem_iUnion.mp h; exact on_face i t
  · intro h
    obtain ⟨i,t,eq⟩ := all_sides ⟨x,h⟩
    exact Or.inr (mem_iUnion.mpr ⟨i,t,eq⟩)

def chart : Space cycleEnds ≃ₜ Wall := simple.toHomeomorph.trans (Homeomorph.setCongr image)
theorem chart_edge (i : Fin 6) (t : unitInterval) : (chart (TopologicalGraph.edge cycleEnds i t)).val=side i t := rfl

end
end Toroidal.ModelFace
