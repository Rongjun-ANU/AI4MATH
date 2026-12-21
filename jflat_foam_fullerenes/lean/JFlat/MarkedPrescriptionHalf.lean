/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.MarkedPrescription
import JFlat.ShellEulerTop
import JFlat.ExposedTests

/-! A representative in the unit slab gives a half with the same
regular components and marked points. The top slice reads the labels
of the projected drawing. The Tait condition supplies the three rim
colors, so the two tests give the same sum after adding the collar. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary
noncomputable section
open Set Unbounded Unbounded.Shell Unbounded.Shell.Joint
open Cellular.Intrinsic
open JFlat.PL (Space atLevel)
open scoped Classical
variable {w : Web} {b : Bool} {s : ℤ} {r : Spherical.Ring} {V : View w}
  (h : (w,b) ∈ Disk.marked) (d : Drawing V s r)
  (A : Standard.Representative (prescription V) (vertexSet V))

theorem toHalf_top (u : PL.Plane) :
    (atLevel u 1 ∈ A.support ↔ u ∈ V.diagram) ∧
    (atLevel u 1 ∈ A.seams ↔ u ∈ vertexSet V) := by
  obtain ⟨F,G,k⟩ := A.extension
  have top : PL.up (atLevel u 1) ∈ Ioo (3/4:ℝ) (5/4) := by
    change (1:ℝ) ∈ Ioo (3/4:ℝ) (5/4)
    norm_num [Set.mem_Ioo]
  have m : atLevel u 1 ∈ Standard.slab := ⟨zero_le_one,le_rfl⟩
  rw [← k.body,← k.cut,← prescription_view V]
  exact ⟨(and_iff_left m).trans (k.upper _ top),(and_iff_left m).trans (k.ends _ top)⟩

include h d in
theorem toHalf_edges (u : PL.Plane) :
    atLevel u 1 ∈ A.support \ A.seams ↔ ∃ e ∈ edges w, rim V e u := by
  rw [Set.mem_sdiff,(toHalf_top A u).1,(toHalf_top A u).2,whole]
  constructor
  · rintro ⟨⟨e,he,t⟩,n⟩
    exact ⟨e,he,(prescription_rim h d he).mp ⟨(prescription_edge V he).symm.subset t,n⟩⟩
  · rintro ⟨e,he,t⟩
    obtain ⟨v,n⟩ := (prescription_rim h d he).mpr t
    exact ⟨⟨e,he,(prescription_edge V he).subset v⟩,n⟩

def halfMark (x : A.regular) : ↥(A.support \ A.seams) :=
  ⟨x.val,A.parts.symm.subset x.property⟩

def toHalf (h : (w,b) ∈ Disk.marked) (d : Drawing V s r)
    (A : Standard.Representative (prescription V) (vertexSet V)) : Half V where
  level := 1
  positive := zero_lt_one
  support := A.support
  poly := (Standard.Slab.Scene.actual A).flat
  singular := A.seams
  graph := (Standard.Slab.Scene.actual A).wires
  inside := (Standard.Slab.Scene.actual A).internal
  bounds := by
    intro x m
    obtain ⟨F,G,k⟩ := A.extension
    rw [← k.body] at m
    refine ⟨lt_of_le_of_ne m.2.1 ?_,m.2.2⟩
    intro e
    exact k.bottom x (by rw [← e]; norm_num [Set.mem_Ioo]) m.1
  lid u := (toHalf_top A u).1
  edge := toHalf_edges (h:=h) (d:=d) (A:=A)
  dots := A.marks.map (halfMark A)
  distinct := A.distinct.map fun x y e => Subtype.ext
    (show (halfMark A x).val = (halfMark A y).val from congrArg Subtype.val e)
  interior := by
    intro x m
    obtain ⟨i,l,rfl⟩ := List.mem_map.mp m
    exact (A.middle i l).2

theorem toHalf_degree :
    (toHalf h d A).degree = Standard.Slab.Scene.degree (Standard.Slab.scene A) := by
  simp only [Half.degree,Standard.Slab.Scene.degree,Standard.Slab.scene,toHalf,List.length_map]

variable {c : Paint} {K : Type} [Field K]

theorem toHalf_legal (o : AtRim V) (t : Exhaust.Tait w (hue c))
    (f : Components (toHalf h d A).regular → ℕ) :
    (toHalf h d A).Legal c f ↔
    Standard.Color w (prescription V) (toHalf h d A).regular A.seams c f := by
  constructor
  · rintro ⟨l,z,_,read⟩
    refine ⟨l,z,?_⟩
    intro i u j m
    have n : u ∉ vertexSet V := (toHalf_top A u).2.not.mp m.2
    exact read i.val i.property u ((prescription_rim h d i.property).mp ⟨j,n⟩) m
  · rintro ⟨l,z,read⟩
    have g : (toHalf h d A).EdgeColors c f := by
      intro e he u v m
      exact read ⟨e,he⟩ u ((prescription_rim h d he).mpr v).1 m
    exact ⟨l,z,(toHalf h d A).colors_at_rim d o t g,g⟩

variable {P : Prescribed.Diagram} {Z U T : Set Space}

def castPainting (e : U = T) :
    {f // Standard.Color w P U Z c f} ≃ {f // Standard.Color w P T Z c f} := by
  subst T
  exact Equiv.refl _

def toHalf_colors (o : AtRim V) (t : Exhaust.Tait w (hue c)) :
    {f // (toHalf h d A).Legal c f} ≃ A.Painting w c :=
  (Equiv.subtypeEquivRight (toHalf_legal h d A o t)).trans (castPainting A.parts)

theorem castPainting_value (e : U = T) (Y : List T)
    (f : {f // Standard.Color w P U Z c f}) (z : Specialization K) :
    Unbounded.Shell.Boundary.value z
      (Y.map (fun x => (⟨x.val,e.symm.subset x.property⟩ : ↥U))) f.val =
    Unbounded.Shell.Boundary.value z Y (castPainting e f).val := by
  subst T
  change Unbounded.Shell.Boundary.value z (Y.map id) f.val = Unbounded.Shell.Boundary.value z Y f.val
  rw [List.map_id]

theorem toHalf_value (o : AtRim V) (t : Exhaust.Tait w (hue c)) (z : Specialization K)
    (f : {f // (toHalf h d A).Legal c f}) :
    Unbounded.Shell.Boundary.value z (toHalf h d A).dots f.val =
    Unbounded.Shell.Boundary.value z A.marks (toHalf_colors h d A o t f).val :=
  castPainting_value A.parts A.marks
    (⟨f.val,(toHalf_legal h d A o t f.val).mp f.property⟩ :
      {g // Standard.Color w (prescription V) (A.support \ A.seams) A.seams c g}) z

theorem collar_contribution (B : Half V) (q : PL.Polygonal V.diagram) (R : Roots K)
    (f : (B.collar q).body.Color c) :
    R.contribution ((B.collar q).body.term f) =
    Unbounded.Shell.Boundary.value (atCube R) B.dots (B.colors q c f).val := by
  have g : R.w ^ (2:ℕ) = R.w + 1 := by rw [pow_two,R.square]
  rw [Body.term,B.count q f,B.count q f,B.count q f,B.groups q f]
  simp only [Roots.contribution,Roots.dotsValue,Unbounded.Shell.Boundary.value,atCube,
    Specialization.surface,List.map_map,Function.comp_def,g,pow_zero,pow_one,one_zpow,one_mul]

theorem toHalf_over (o : AtRim V) (q : PL.Polygonal V.diagram) (R : Roots K)
    (hc : c ∈ (enumerate w).toList) :
    R.total (((toHalf h d A).collar q).body.over c hc) = A.value w c (atCube R) := by
  let B := toHalf h d A
  let D := (B.collar q).body
  let _ := A.enumeration w c
  have t := o.2.2.sound c hc
  rw [Roots.total,Body.over,List.map_ofFn,List.sum_ofFn,A.formula]
  apply Fintype.sum_equiv (((D.labels c hc).2.trans (B.colors q c)).trans (toHalf_colors h d A o t))
  intro i
  exact (collar_contribution B q R ((D.labels c hc).2 i)).trans
    (toHalf_value h d A o t (atCube R) (B.colors q c ((D.labels c hc).2 i)))

theorem toHalf_entries (o : AtRim V) (q : PL.Polygonal V.diagram)
    (R : Roots K) (i : ℕ) (hi : i < (enumerate w).size) :
    R.entriesOf ((toHalf h d A).collar q).body.entries i =
    A.value w (enumerate w)[i]! (Unbounded.atCube R) := by
  rw [Roots.entriesOf,Body.entries,dite_eq_left hi]
  apply toHalf_over h d A o q R

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary
