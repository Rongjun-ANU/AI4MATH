import Toroidal.ClosedPhysicalFaces
import Toroidal.PhysicalEdgeEmbedding

/-! Exact fibers on the boundary of a developed face. The original torus
can identify two sides or several corners of the same parameter disk. -/
namespace Toroidal.FaceOccurrences
open Dir TorusCover FlatHexagons EmbeddedHoneycomb HoneycombEuler PhysicalTiles PhysicalCellPaths
open PlanarComplement RegionDevelopment RegionRows DevelopedHeights Set Topology
noncomputable section
variable {a b : ℤ}

def domain (c : Labels a b) (P : X a b → Grid) (r : Region c) : Set Plane :=
  ⋃ z : centers c P r, hex z.val

def occurrence (P : X a b → Grid) (z : Grid) (p : Plane) : Plane :=
  p+integerGrid (P (project a b z)-z)

private theorem period (P : X a b → Grid) (lifted : ∀ x, project a b (P x)=x) (z : Grid) :
    P (project a b z)-z∈lattice a b :=
  (QuotientAddGroup.eq_zero_iff _).1 (show project a b (_-_) = 0 by rw [map_sub,lifted,sub_self])

theorem projects (P : X a b → Grid) (lifted : ∀ x, project a b (P x)=x) (z : Grid) (p : Plane) :
    Q a b (occurrence P z p)=Q a b p := by
  unfold occurrence; rw [map_add]; apply add_eq_left.mpr
  exact (QuotientAddGroup.eq_zero_iff _).2 ⟨_,period P lifted z,rfl⟩

/-- The preimages of any point in a developed closed face are exactly its
incidences with the original hexagons belonging to that face. -/
theorem fiber_iff (c : Labels a b) (P : X a b → Grid) (lifted : ∀ x, project a b (P x)=x)
    (r : Region c) (p q : Plane) : q∈domain c P r ∧ Q a b q=Q a b p ↔
      ∃ z : Grid, p∈hex z ∧ region c (project a b z)=r ∧ q=occurrence P z p := by
  constructor
  · rintro ⟨h,eq⟩; obtain ⟨z,hz⟩ := mem_iUnion.mp h
    obtain ⟨i,hi,shift⟩ := fiber eq
    let w := z.val-i
    have back : w+i=z.val := sub_add_cancel _ _
    have zero : project a b i=0 := (QuotientAddGroup.eq_zero_iff _).2 hi
    have same : project a b w=project a b z.val := by change project a b (z.val-i)=_; rw [map_sub,zero,sub_zero]
    have hw : p∈hex w := (translated w i p).1 (by rw [back,←shift]; exact hz)
    refine ⟨w,hw,same ▸ z.property.2,?_⟩
    unfold occurrence; rw [shift,same,z.property.1,show z.val-w=i by dsimp [w]; abel]
  · rintro ⟨z,hz,hr,rfl⟩
    have c₀ : P (project a b z)∈centers c P r := by constructor <;> rw [lifted]; exact hr
    refine ⟨mem_iUnion.mpr ⟨⟨_,c₀⟩,?_⟩,projects P lifted _ _⟩
    have t := (translated z (P (project a b z)-z) p).2 hz
    rwa [show z+(P (project a b z)-z)=P (project a b z) by abel] at t

private theorem omitted_step (c : Labels a b) (P : X a b → Grid)
    (across : ∀ e : RegionEuler.Mesh.Omitted (keep c), P ((mesh a b).left e)-P ((mesh a b).right e)=delta e.val.2)
    (z : Grid) (d : Dir) (h : c (project a b (anchor z d)) d=d) :
    P (project a b (neighborCenter z d))-P (project a b z)=neighborCenter z d-z := by
  let e := (project a b (anchor z d),d)
  have om : keep c e=false := decide_eq_false (not_not.mpr h)
  have eq := across ⟨e,om⟩
  rcases incidence (a:=a) (b:=b) z d with ⟨l,r,dx⟩|⟨r,l,dx⟩
  · rw [l,r,dx] at eq; simpa using congrArg Neg.neg eq
  · rwa [l,r,dx] at eq

private theorem neighbor_shift (z i : Grid) (d : Dir) : neighborCenter (z+i) d=neighborCenter z d+i := by
  cases d <;> apply add_right_comm

private theorem anchor_shift (z i : Grid) (d : Dir) : anchor (z+i) d=anchor z d+i := by
  cases d <;> simp [anchor] <;> abel

/-- Two adjacent incident tiles in one face give the same lifted occurrence
exactly when their shared edge was omitted. This applies at vertices as
well as in the relative interior of an edge. -/
theorem same_occurrence (c : Labels a b) (P : X a b → Grid) (lifted : ∀ x, project a b (P x)=x)
    (across : ∀ e : RegionEuler.Mesh.Omitted (keep c), P ((mesh a b).left e)-P ((mesh a b).right e)=delta e.val.2)
    (r : Region c)
    (rows : ∀ z d, z∈centers c P r → neighborCenter z d∈centers c P r → c (project a b (anchor z d)) d=d)
    (p : Plane) (z : Grid) (d : Dir) (first : region c (project a b z)=r)
    (second : region c (project a b (neighborCenter z d))=r) :
    occurrence P z p=occurrence P (neighborCenter z d) p ↔ c (project a b (anchor z d)) d=d := by
  let w := neighborCenter z d
  let i := P (project a b z)-z
  have zi : z+i=P (project a b z) := by dsimp [i]; abel
  have zero : project a b i=0 := (QuotientAddGroup.eq_zero_iff _).2 (period P lifted z)
  constructor
  · intro eq
    have shifts := grid_embedding.injective (add_left_cancel eq)
    change i=P (project a b w)-w at shifts
    have wi : w+i=P (project a b w) := by rw [shifts]; abel
    have here : z+i∈centers c P r := by
      change _=z+i ∧ _=r; rw [map_add,zero,add_zero,zi]; exact ⟨rfl,first⟩
    have there : neighborCenter (z+i) d∈centers c P r := by
      rw [neighbor_shift]; change P (project a b (w+i))=w+i ∧ region c (project a b (w+i))=r
      rw [map_add,zero,add_zero,wi]; exact ⟨rfl,second⟩
    simpa only [anchor_shift,map_add,zero,add_zero] using rows _ _ here there
  · intro h
    have eq := omitted_step c P across z d h
    unfold occurrence; congr 2; abel_nf at eq ⊢; linear_combination -eq

/-- All incident tile pairs, including a pair meeting at a trivalent corner,
are accounted for by the adjacency criterion. -/
theorem incidence_iff [Fintype (X a b)] (c : Labels a b) (hc : Proper c) (cop : IsCoprime a b)
    (pos : 0<nBranch c) :
    ∃ P : X a b → Grid, (∀ x, project a b (P x)=x) ∧
      ∀ (r : Region c) (p : Plane),
        (∀ q, q∈domain c P r ∧ Q a b q=Q a b p ↔
          ∃ z, p∈hex z ∧ region c (project a b z)=r ∧ q=occurrence P z p) ∧
        ∀ z w, p∈hex z → p∈hex w → region c (project a b z)=r → region c (project a b w)=r →
          (occurrence P z p=occurrence P w p ↔ z=w ∨
            (∃ d, w=neighborCenter z d ∧ c (project a b (anchor z d)) d=d) ∨
             ∃ d, z=neighborCenter w d ∧ c (project a b (anchor w d)) d=d) := by
  obtain ⟨P,hP,across,rows⟩ := row_convex c hc cop pos
  refine ⟨P,hP,fun r p => ⟨fiber_iff c P hP r p,?_⟩⟩
  have localRow (z d) (hz : z∈centers c P r) (hw : neighborCenter z d∈centers c P r) :
      c (project a b (anchor z d)) d=d := by
    have one : advance d z 1=neighborCenter z d := by rw [show 1=0+1 by rfl,advance_succ]; simp [advance]
    exact (by simpa [advance] using (rows r z d 1 hz (one.symm ▸ hw)).2 0 (by decide))
  intro z w hz hw h₁ h₂
  constructor
  · intro eq; rcases neighbors hz hw with eq'|⟨d,rfl⟩|⟨d,rfl⟩
    · exact Or.inl eq'
    · exact Or.inr (Or.inl ⟨d,rfl,(same_occurrence c P hP across r localRow p _ d h₁ h₂).1 eq⟩)
    · exact Or.inr (Or.inr ⟨d,rfl,(same_occurrence c P hP across r localRow p _ d h₂ h₁).1 eq.symm⟩)
  · rintro (rfl|⟨d,rfl,out⟩|⟨d,rfl,out⟩)
    · rfl
    · exact (same_occurrence c P hP across r localRow p _ d h₁ h₂).2 out
    · exact ((same_occurrence c P hP across r localRow p _ d h₂ h₁).2 out).symm

end
end Toroidal.FaceOccurrences
