/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.PageSelection
import JFlat.IntegralResults
import JFlat.PerspectiveCount

/-! Every retained projected disk has exactly the Euler integral
given by the distinct-cell formula. The result holds for arbitrary
page colors, including the empty selection. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount
noncomputable section
open Set Topology Rays Radial
open scoped Classical
variable {w : Web} {a : Table} {ts : Web} {d : Grid} {s : Soup} {n : ℕ}
  {b e : Block} {H : Common w a ts d s n} {V : View w} {x : Coeff}

theorem law (H : Common w a ts d s n) (V : View w) : Law H V := by
  intro b g
  obtain ⟨i,p,t⟩ := shape (V:=V) g
  rw [project,image_comp]
  exact perspective_count V i p t

def unionClosed (H : Common w a ts d s n) (V : View w) (L : List Block) :=
  {y | ∃ b ∈ L, y ∈ project H V '' Radial.Closed a b}

theorem covered (H : Common w a ts d s n) (V : View w) (L : List Block) (g : Valid H L) :
    Sweep.Covered (unionClosed H V L) := by
  induction L with
  | nil =>
    rw [show unionClosed H V [] = ∅ by ext; simp [unionClosed]]
    exact .nil
  | cons b L ih =>
    have eq : unionClosed H V (b::L) =
        project H V '' Radial.Closed a b ∪ unionClosed H V L := by
      ext; simp [unionClosed,or_and_right,exists_or]
    rw [eq]
    exact (law H V b (g b List.mem_cons_self).1).1.join
      (ih (fun _ m => g _ (List.mem_cons_of_mem _ m)))

theorem cells (V : View w) {L : List Block} (g : Valid H L) :
    unionClosed H V L = unionOf H V (all L) := by
  ext y
  constructor
  · rintro ⟨b,m,x,h,rfl⟩
    obtain ⟨q,t⟩ := g b m
    rcases face_parts q t h with j|⟨e,i,j⟩
    · exact ⟨b,Finset.mem_union.mpr (.inr (List.mem_toFinset.mpr m)),x,j,rfl⟩
    refine ⟨e,Finset.mem_union.mpr (.inl (Finset.mem_union.mpr ?_)),x,j,rfl⟩
    rcases Finset.mem_union.mp i with r|r
    · exact .inl (vertices_mem.mpr ⟨b,m,r⟩)
    exact .inr (edges_mem.mpr ⟨b,m,r⟩)
  · rintro ⟨e,m,x,h,rfl⟩
    rcases Finset.mem_union.mp m with r|r
    · rcases Finset.mem_union.mp r with v|v
      · obtain ⟨b,p,q⟩ := vertices_mem.mp v
        exact ⟨b,p,x,mono (point_in q (g b p).1.ready.2.1).1 h.1,rfl⟩
      · obtain ⟨b,p,q⟩ := edges_mem.mp v
        exact ⟨b,p,x,mono (line_in q (g b p).1.ready.2.1).1 h.1,rfl⟩
    exact ⟨e,List.mem_toFinset.mp r,x,h.1,rfl⟩

def translate (z : ℝ) : XYZ ≃ₜ XYZ where
  toFun := PL.axis z 1
  invFun := PL.axis (-z) 1
  left_inv x := by simp [PL.axis,PL.xy,PL.atLevel,PL.up]
  right_inv x := by simp [PL.axis,PL.xy,PL.atLevel,PL.up]
  continuous_toFun := by unfold PL.axis PL.xy PL.atLevel PL.up; fun_prop
  continuous_invFun := by unfold PL.axis PL.xy PL.atLevel PL.up; fun_prop

variable {p : Path} {A : Atlas w p}

theorem retained (h : Aligned A) (V : View w) (f : ℕ → ℕ) (k : ℕ) :
    h.keepPages V f k = unionClosed h.common V (chosen A.grid f k) := by
  ext y
  constructor
  · intro m
    obtain ⟨⟨i,n⟩,x,q,rfl⟩ := mem_iUnion.mp m
    exact ⟨face i,selection.mpr ⟨i,n,rfl⟩,x.val,q,rfl⟩
  · rintro ⟨b,m,x,q,rfl⟩
    obtain ⟨i,t,rfl⟩ := selection.mp m
    exact mem_iUnion.mpr ⟨⟨i,t⟩,⟨x,mem_iUnion.mpr ⟨i,q⟩⟩,q,rfl⟩

theorem page_euler (h : Aligned A) (V : View w) (f : ℕ → ℕ) (k : ℕ) :
    Value (pages h V f k) (Retain.pageEuler A.grid f k) := by
  have g := valid_selection h.common f k
  have v : Value (h.keepPages V f k) (Retain.pageEuler A.grid f k) := by
    rw [retained]
    exact ⟨covered _ _ _ g,by rw [cells V g]; exact count (law h.common V) f k⟩
  exact v.axis (translate (h.common.baseHeight V)) ⟨_,1,rfl⟩

theorem page_formula : PageFormula := by
  intro w b e P u V c F k _
  exact page_euler (P.alignment u) V F.property.1.choose k

theorem disk_euler : Disks := disks_of_pages page_formula

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount
