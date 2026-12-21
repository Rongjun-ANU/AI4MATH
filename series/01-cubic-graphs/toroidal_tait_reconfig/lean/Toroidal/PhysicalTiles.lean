import Toroidal.HexagonWalls
import Toroidal.RegionDevelopment

namespace Toroidal.PhysicalTiles
open Dir TorusCover FlatHexagons EmbeddedHoneycomb
noncomputable section

/-- The closed physical hexagon with the specified integral center. -/
def hex (z : Grid) : Set Plane := {p |
  |2*(p.1-z.1)-(p.2-z.2)| ≤ 1 ∧ |2*(p.2-z.2)-(p.1-z.1)| ≤ 1 ∧ |(p.1-z.1)+(p.2-z.2)| ≤ 1}

theorem covers (p : Plane) : ∃ z : Grid, p ∈ hex z := by
  obtain ⟨⟨i,j⟩,ht⟩ := HexagonWalls.tiles_cover (-p.1,p.2)
  refine ⟨(-i,j),?_⟩
  simp [gauge,integerGrid,max_le_iff,abs_le] at ht
  simp [hex,abs_le]
  constructor
  · constructor <;> linarith
  · constructor <;> constructor <;> linarith

theorem compact_hex (z : Grid) : IsCompact (hex z) := by
  have closed : IsClosed (hex z) := by
    let band (f : Plane → ℝ) (hf : Continuous f) := isClosed_le hf (continuous_const (y := (1:ℝ)))
    exact (band (fun p => |2*(p.1-z.1)-(p.2-z.2)|) (by fun_prop)).inter
      ((band (fun p => |2*(p.2-z.2)-(p.1-z.1)|) (by fun_prop)).inter
        (band (fun p => |(p.1-z.1)+(p.2-z.2)|) (by fun_prop)))
  apply (isCompact_Icc (a := ((z.1 : ℝ)-2,(z.2 : ℝ)-2)) (b := ((z.1 : ℝ)+2,(z.2 : ℝ)+2))).of_isClosed_subset closed
  intro p hp
  simp [hex,abs_le] at hp
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem translated (z i : Grid) (p : Plane) :
    p + integerGrid i ∈ hex (z+i) ↔ p ∈ hex z := by
  simp [hex,integerGrid,add_sub_add_right_eq_sub]

/-- For two adjacent centers, the lower center and the physical side direction
uniquely specify which original edge separates them. -/
def neighborCenter (z : Grid) : Dir → Grid
  | flat => z+(1,1)
  | left => z+(0,1)
  | up => z+(1,0)

def anchor (z : Grid) : Dir → Grid
  | flat | left => z
  | up => z-(0,1)

def line (x : Grid) (d : Dir) (t : Time) : Plane :=
  integerGrid x + (physA+t.val • (physB+integerGrid (offset d)-physA))

theorem line_projects {a b : ℤ} (x : Grid) (d : Dir) (t : Time) :
    QuotientAddGroup.mk' ((lattice a b).map integerGrid) (line x d t) =
      edgePath (project a b x) d t := by
  unfold line edgePath EmbeddedHoneycomb.segment; rw [map_add]; rfl

/-- Only the six lattice neighbors can share a point with a different closed hexagon. -/
theorem neighbors {p : Plane} {z w : Grid} (hz : p ∈ hex z) (hw : p ∈ hex w) :
    z=w ∨ (∃ d, w=neighborCenter z d) ∨ (∃ d, z=neighborCenter w d) := by
  simp only [hex, Set.mem_ofPred_eq, abs_le] at hz hw
  let i := w.1-z.1
  let j := w.2-z.2
  have a : (-2 : ℤ) ≤ 2*i-j ∧ 2*i-j ≤ 2 := by
    have bounds : (-2 : ℝ) ≤ 2*(i:ℝ)-(j:ℝ) ∧ 2*(i:ℝ)-(j:ℝ) ≤ 2 := by
      dsimp [i,j]; push_cast; constructor <;> linarith
    exact_mod_cast bounds
  have b : (-2 : ℤ) ≤ 2*j-i ∧ 2*j-i ≤ 2 := by
    have bounds : (-2 : ℝ) ≤ 2*(j:ℝ)-(i:ℝ) ∧ 2*(j:ℝ)-(i:ℝ) ≤ 2 := by
      dsimp [i,j]; push_cast; constructor <;> linarith
    exact_mod_cast bounds
  have c : (-2 : ℤ) ≤ i+j ∧ i+j ≤ 2 := by
    have bounds : (-2 : ℝ) ≤ (i:ℝ)+(j:ℝ) ∧ (i:ℝ)+(j:ℝ) ≤ 2 := by
      dsimp [i,j]; push_cast; constructor <;> linarith
    exact_mod_cast bounds
  have opts : (i=0 ∧ j=0) ∨ (i=1 ∧ j=1) ∨ (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) ∨
      (i= -1 ∧ j= -1) ∨ (i=0 ∧ j= -1) ∨ (i= -1 ∧ j=0) := by omega
  dsimp only [i,j] at opts
  rcases opts with h|h|h|h|h|h|h
  · left; ext <;> omega
  · right; left; use flat; ext <;> dsimp [neighborCenter] <;> omega
  · right; left; use left; ext <;> dsimp [neighborCenter] <;> omega
  · right; left; use up; ext <;> dsimp [neighborCenter] <;> omega
  · right; right; use flat; ext <;> dsimp [neighborCenter] <;> omega
  · right; right; use left; ext <;> dsimp [neighborCenter] <;> omega
  · right; right; use up; ext <;> dsimp [neighborCenter] <;> omega

theorem common_side (z : Grid) (d : Dir) {p : Plane} (hz : p ∈ hex z)
    (hw : p ∈ hex (neighborCenter z d)) : ∃ t : Time, p = line (anchor z d) d t := by
  let t := if d=left then 2-3*(p.2-z.2) else 3*(p.1-z.1)-1
  have bounds : 0 ≤ t ∧ t ≤ 1 := by
    cases d <;> norm_num [t,neighborCenter,hex,abs_le] at * <;> constructor <;> linarith
  refine ⟨⟨t,bounds⟩,?_⟩
  cases d <;> apply Prod.ext <;>
    norm_num [line,anchor,physA,physB,integerGrid,offset,t,neighborCenter,hex,abs_le] at * <;> linarith

/-- The edge and its two physical face labels in the quotient agree with the
left/right incidence used by the combinatorial proof, including the flat-side reversal. -/
theorem incidence {a b : ℤ} (z : Grid) (d : Dir) :
    let e := (project a b (anchor z d),d)
    let l := (HoneycombEuler.mesh a b).left e
    let r := (HoneycombEuler.mesh a b).right e
    (l=project a b z ∧ r=project a b (neighborCenter z d) ∧ RegionDevelopment.delta d=z-neighborCenter z d) ∨
    (r=project a b z ∧ l=project a b (neighborCenter z d) ∧ RegionDevelopment.delta d=neighborCenter z d-z) := by
  have hv : project a b ((1,1) : Grid) = HoneycombEuler.h a b + HoneycombEuler.v a b := by
    change project a b (((1,0):Grid)+(0,1)) = _; rw [map_add]; rfl
  cases d
  · left; simp [anchor,neighborCenter,HoneycombEuler.mesh,map_add,hv,add_assoc,RegionDevelopment.delta]
  · right; simp [anchor,neighborCenter,HoneycombEuler.mesh,map_add,HoneycombEuler.v,RegionDevelopment.delta]
  · right
    simp [anchor,neighborCenter,HoneycombEuler.mesh,map_add,map_sub,HoneycombEuler.h,HoneycombEuler.v,
      RegionDevelopment.delta]
    abel

end
end Toroidal.PhysicalTiles
