/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.GlobalPL
import JFlat.PathColor

/-! Flatness of the actual real placements. The rectangular pages and
the six triangular pages of the tetrahedral cone are affine faces in
the sense of PL.Polyhedral, before routing into the exterior collar. -/
namespace JFlat.PL.Templates
noncomputable section
open Set Topology Disk.Cells

theorem union_finite {ι : Type} [Finite ι] {P : ι → Set Space}
    (h : ∀ i, Polyhedral (P i)) : Polyhedral (⋃ i, P i) := by
  classical
  have aux (s : Set ι) (f : s.Finite) : Polyhedral (⋃ i ∈ s, P i) := by
    induction s, f using Set.Finite.induction_on with
    | empty => simpa using Polyhedral.empty
    | @insert i s _ _ ih =>
      rw [biUnion_insert]
      exact .join (h i) ih
  simpa using aux univ (finite_univ : (univ : Set ι).Finite)

def rectangle (g : ℝ → ℝ → Space) := {p | ∃ s t, unit s ∧ unit t ∧ g s t = p}

theorem rectangle_flat (g : ℝ → ℝ → Space)
    (h : ∀ s t, g s t = affinePoint (g 0 0) (g 1 0 - g 0 0) (g 0 1 - g 0 0) s t) :
    Polyhedral (rectangle g) := by
  have eq : rectangle g = face (g 0 0) (g 1 0 - g 0 0) (g 0 1 - g 0 0) false := by
    ext p
    constructor
    · rintro ⟨s,t,hs,ht,rfl⟩
      exact ⟨s,t,hs,ht,by simp,(h s t).symm⟩
    · rintro ⟨s,t,hs,ht,_,rfl⟩
      exact ⟨s,t,hs,ht,h s t⟩
  rw [eq]
  exact .page _ _ _ _

theorem disk_flat : Polyhedral (range (simple (K:=ℝ))) := by
  have eq : range (simple (K:=ℝ)) = rectangle disk := by
    ext p
    constructor
    · rintro ⟨⟨s,t⟩,rfl⟩
      exact ⟨_,_,s.property,t.property,rfl⟩
    · rintro ⟨s,t,hs,ht,rfl⟩
      exact ⟨(⟨s,hs⟩,⟨t,ht⟩),rfl⟩
  rw [eq]
  apply rectangle_flat
  intro s t
  simp [disk,affinePoint]
  ring

theorem triod_flat : Polyhedral (range (triodPlacement (K:=ℝ))) := by
  have eq : range (triodPlacement (K:=ℝ)) = ⋃ i, rectangle (theta i) := by
    ext p
    constructor
    · rintro ⟨x,rfl⟩
      induction x using Quot.inductionOn with
      | _ x => exact mem_iUnion.mpr ⟨x.1,_,_,x.2.1.property,x.2.2.property,rfl⟩
    · intro h
      obtain ⟨i,s,t,hs,ht,rfl⟩ := mem_iUnion.mp h
      exact ⟨Quot.mk _ (i,⟨s,hs⟩,⟨t,ht⟩),rfl⟩
  rw [eq]
  apply union_finite
  intro i
  apply rectangle_flat
  intro s t
  cases i <;> simp [theta,affinePoint]

theorem double_flat : Polyhedral (range (doublePlacement (K:=ℝ))) := by
  have eq : range (doublePlacement (K:=ℝ)) = ⋃ i, rectangle (square i) := by
    ext p
    constructor
    · rintro ⟨x,rfl⟩
      induction x using Quot.inductionOn with
      | _ x => exact mem_iUnion.mpr ⟨x.1,_,_,x.2.1.property,x.2.2.property,rfl⟩
    · intro h
      obtain ⟨i,s,t,hs,ht,rfl⟩ := mem_iUnion.mp h
      exact ⟨Quot.mk _ (i,⟨s,hs⟩,⟨t,ht⟩),rfl⟩
  rw [eq]
  apply union_finite
  intro i
  apply rectangle_flat
  intro s t
  cases i <;> simp [square,affinePoint] <;> ring

open Tetra
def bary (i j : Corner) (s t : ℝ) : Coord ℝ :=
  fun k => if k = i then s-t else if k = j then t else 0

def tip (i : Corner) : Coord ℝ := fun k => if k = i then 1 else 0
def center : Space := (1/4,1/4,1/4)

variable {i j : Corner}

theorem bary_support (i j : Corner) (s t : ℝ) : Tetra.supported {i,j} (bary i j s t) := by
  intro k h
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at h
  simp [bary,h.1,h.2]

theorem mass {p : Coord ℝ} (h : i ≠ j) (u : Tetra.supported {i,j} p) :
    ∑ k, p k = p i + p j := by
  have eq : ∑ k ∈ ({i,j} : Finset Corner), p k = ∑ k, p k :=
    Finset.sum_subset (Finset.subset_univ _) (fun k _ h => u k h)
  rw [← eq]
  simp [h]

theorem bary_total (h : i ≠ j) (s t : ℝ) : ∑ k, bary i j s t k = s := by
  rw [mass h (bary_support i j s t)]
  simp [bary,h.symm]

theorem bary_point (h : i ≠ j) (s t : ℝ) :
    xyz (cone (bary i j s t)) =
    affinePoint center (xyz (tip i) - center) (xyz (tip j) - xyz (tip i)) s t := by
  have co (k : Corner) :
      cone (bary i j s t) k = 1/4 + s * (tip i k - 1/4) + t * (tip j k - tip i k) := by
    unfold cone depth
    rw [bary_total h]
    unfold bary tip
    split_ifs <;> grind
  simp [xyz,affinePoint,center,co]

def triangle (i j : Corner) :=
  face center (xyz (tip i) - center) (xyz (tip j) - xyz (tip i)) true

theorem on_triangle (h : i ≠ j) (x : Space) :
    x ∈ triangle i j ↔ ∃ p, Tetra.valid p ∧ Tetra.supported {i,j} p ∧ xyz (cone p) = x := by
  constructor
  · rintro ⟨s,t,hs,ht,r,rfl⟩
    refine ⟨bary i j s t,⟨?_,by rw [bary_total h]; exact hs.2⟩,
      bary_support _ _ _ _,bary_point h s t⟩
    intro k
    unfold bary
    split_ifs <;> linarith [r rfl,ht.1]
  · rintro ⟨p,⟨l,u⟩,hp,rfl⟩
    rw [mass h hp] at u
    have e : bary i j (p i + p j) (p j) = p := by
      funext k
      by_cases s : k = i
      · simp [bary,s]
      by_cases t : k = j
      · simp [bary,t,h.symm]
      simp [bary,s,t,hp k (by simp [s,t])]
    refine ⟨p i+p j,p j,⟨add_nonneg (l _) (l _),u⟩,⟨l _,by linarith [l i]⟩,
      fun _ => by linarith [l i],?_⟩
    rw [← bary_point h,e]

theorem tetra_flat : Polyhedral (range (Tetra.place (K:=ℝ))) := by
  let Edge := {ij : Corner × Corner // ij.1 ≠ ij.2}
  have eq : range (Tetra.place (K:=ℝ)) =
      ⋃ d : Edge, triangle d.val.1 d.val.2 := by
    ext x
    constructor
    · rintro ⟨⟨p,h,i,j,d,u⟩,rfl⟩
      exact mem_iUnion.mpr ⟨⟨(i,j),d⟩,(on_triangle d _).mpr ⟨p,h,u,rfl⟩⟩
    · intro h
      obtain ⟨d,k⟩ := mem_iUnion.mp h
      obtain ⟨p,hp,u,rfl⟩ := (on_triangle d.property _).mp k
      exact ⟨⟨p,hp,d.val.1,d.val.2,d.property,u⟩,rfl⟩
  rw [eq]
  exact union_finite (fun _ => Polyhedral.page _ _ _ _)

theorem template_flat (t : Tile) : Polyhedral (range (placement (K:=ℝ) t)) := by
  cases t with
  | disk => exact disk_flat
  | triod => exact triod_flat
  | double => exact double_flat
  | tetra => exact tetra_flat

end
end JFlat.PL.Templates

namespace JFlat.Disk.Unbounded
open PL Topology Cells

theorem Complete.flat_patches {w : Web} {b : Bool} {p : Path} (a : Complete w b p) :
    ∀ z ∈ p, ∃ q, model z = some q ∧ q.tile.pages ⊆ edges w ∧
      IsClosedEmbedding (PL.placement (K:=ℝ) q.tile) ∧
      Polyhedral (Set.range (PL.placement (K:=ℝ) q.tile)) ∧
      ∀ x, unit (PL.placement (K:=ℝ) q.tile x).2.2 := by
  intro z hz
  obtain ⟨q,m,h,_⟩ := a.placement ℝ z hz
  exact ⟨q,m,h,template_embedding _,PL.Templates.template_flat _,placement_height _⟩

end JFlat.Disk.Unbounded
