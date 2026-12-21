/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellPLBand

/-! Gluing the two subrectangles along the marked diameter realizes
a ribbon, including the complete boundary of its support. -/

namespace JFlat.Disk.Unbounded.Shell.Joint.Splice
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.BallMap (size)
open PL.Cone (ray)
open Exhaust Cells
open scoped Classical

namespace Atlas
variable {S T D V M E : Set Space} {x y : Space}


open PL (Plane)
open Ports (Line Stub Wing Band Ribbon zip)
open Terminal (Ends)
variable {w : Web} {R : Sketch} {f : Plane → Space}
  {α δ β γ ε : ℕ} {Q : Board} {X Y : Set Space}

def top (f : Plane → Space) := f '' box 0 1
def bottom (f : Plane → Space) := f '' box (-1) 0
def sides (f : Plane → Space) :=
  (vertical f 0 0 1 ∪ vertical f 1 0 1) ∪ (vertical f 0 (-1) 0 ∪ vertical f 1 (-1) 0)
def ends (f : Plane → Space) := horizontal f 1 ∪ horizontal f (-1)

theorem full_box (f : Plane → Space) : top f ∪ bottom f = f '' box (-1) 1 := by
  unfold top bottom
  rw [← image_union]
  congr 1
  ext ⟨u,t⟩
  simp only [box,mem_union,mem_prod,mem_Icc]
  grind

theorem full_border (f : Plane → Space) :
    sides f ∪ ends f = f '' border (-1) 1 := by
  have e (u) : vertical f u (-1) 1 = vertical f u 0 1 ∪ vertical f u (-1) 0 := by
    unfold vertical
    rw [← image_union]
    congr 1
    ext t
    simp only [mem_union,mem_Icc]
    grind
  rw [edges_of_box _ (by norm_num),e,e]
  unfold sides ends
  ext v
  simp only [mem_union]
  tauto

theorem midline (p : Rectangle f) : top f ∩ bottom f = horizontal f 0 := by
  ext v
  constructor
  · rintro ⟨⟨⟨u,t⟩,i,rfl⟩,⟨q,j,e⟩⟩
    cases p.inj (box_mono le_rfl (by norm_num) j) (box_mono (by norm_num) le_rfl i) e
    have k : t = 0 := le_antisymm j.2.2 i.2.1
    exact ⟨u,i.1,by rw [k]⟩
  exact fun h => ⟨row_in (left_mem_Icc.mpr zero_le_one) h,
    row_in (right_mem_Icc.mpr (by norm_num)) h⟩

theorem disjoint_columns (p : Rectangle f) :
    Disjoint (vertical f 0 0 1 ∪ vertical f 0 (-1) 0)
      (vertical f 1 0 1 ∪ vertical f 1 (-1) 0) := by
  have k (u : ℝ) : vertical f u 0 1 ∪ vertical f u (-1) 0 ⊆ vertical f u (-1) 1 := by
    rintro _ (⟨v,m,rfl⟩|⟨v,m,rfl⟩)
    · exact ⟨v,Icc_subset_Icc (by norm_num) le_rfl m,rfl⟩
    exact ⟨v,Icc_subset_Icc le_rfl (by norm_num) m,rfl⟩
  apply Disjoint.mono (k _) (k _)
  apply disjoint_left.mpr
  rintro _ ⟨u,h,rfl⟩ ⟨v,j,e⟩
  exact one_ne_zero (congrArg Prod.fst (p.inj (in_box (right_mem_Icc.mpr zero_le_one) j)
    (in_box (left_mem_Icc.mpr zero_le_one) h) e))

theorem make_ribbon (n : ℕ) (d : Disks)
    (p : Adapted f (showAt all R) V (edge R ε) (edge R α) (edge R β) (edge R γ) (edge R δ) x y)
    (m : x ∈ V) (k : y ∈ V) (e : Ends V R ε x y)
    (i : At R x (ε,α,β)) (j : At R y (ε,γ,δ)) (ab : α ≠ β) (dc : δ ≠ γ) :
    ∃ Q E D X Y, Ribbon.Shape w R V (zip α δ β γ ε n) Q E D X Y ∧ DiskLinks D (X ∪ Y) := by
  let F := fun r : ℕ => fun q : Space =>
    if q = x then (if r = α then vertical f 0 0 1 else vertical f 0 (-1) 0)
    else (if r = δ then vertical f 1 0 1 else vertical f 1 (-1) 0)
  have ne := (ends_of_strand e.1).2.2
  have a : F α x = vertical f 0 0 1 := by simp [F]
  have b : F β x = vertical f 0 (-1) 0 := by simp [F,ab.symm]
  have g : F γ y = vertical f 1 (-1) 0 := by simp [F,ne.symm,dc.symm]
  have z : F δ y = vertical f 1 0 1 := by simp [F,ne.symm]
  have j' : At R y (ε,δ,γ) := by
    intro r
    rw [j r]
    simp [labels,or_comm]
  have u : Band R V α δ β γ ε x y (f (0,1)) (f (1,1)) (f (0,-1)) (f (1,-1))
      F (horizontal f 1) (horizontal f (-1)) (top f) (bottom f) := by
    refine ⟨e,i,j',?_,?_,(midline p.toRectangle).trans p.center,?_⟩
    · rw [a,z]
      exact p.wing m k d (by norm_num) zero_lt_one le_rfl (.inl ⟨rfl,rfl⟩) p.tl p.tr
    · rw [b,g]
      exact p.wing m k d le_rfl (by norm_num) zero_le_one (.inr ⟨rfl,rfl⟩) p.bl p.br
    rw [a,b,z,g]
    exact disjoint_columns p.toRectangle
  refine ⟨_,_,_,_,_,.placed u,?_⟩
  rw [a,b,z,g,full_box]
  change DiskLinks _ (sides f ∪ ends f)
  rw [full_border]
  exact d.link _ _ (p.toRectangle.tile le_rfl (by norm_num) le_rfl)

end Atlas
end
end JFlat.Disk.Unbounded.Shell.Joint.Splice
