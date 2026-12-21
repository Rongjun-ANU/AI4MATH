/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.StripScene

/-! Rescaling leaves the labelled planar traces unchanged. The open
parts of the edges are exactly the regular parts of the end collars. -/
namespace JFlat.Disk.MarkedInput.CutTests
noncomputable section
open Set Topology
open Spherical.Fixed Spherical.Fixed.Ordinary Spherical.Fixed.Ordinary.Sewn
open Unbounded Unbounded.Shell Unbounded.Shell.Joint
open Standard Standard.Slab Standard.Slab.WebObject
open Cellular Cellular.Intrinsic Film.Boundary
open PL (Space Plane atLevel xy)
open scoped Classical

namespace Stage

theorem smooth_ends {w : Web} {b : Bool} {V : View w} {m : (w,b) ∈ Disk.marked}
    (S : Site V m) (x : PL.Plane) :
    (∃ e ∈ edges w, rim V e x) ↔
      x ∈ S.web.support ∧ x ∉ S.web.vertices := by
  rw [S.drawing,prescription_view,whole]
  constructor
  · rintro ⟨e,he,y⟩
    obtain ⟨v,k⟩ := (prescription_rim m S.draw he).mpr y
    exact ⟨⟨e,he,(prescription_edge V he).subset v⟩,k⟩
  · rintro ⟨⟨e,he,v⟩,k⟩
    exact ⟨e,he,(prescription_rim m S.draw he).mp ⟨(prescription_edge V he).symm.subset v,k⟩⟩

variable {a : Input} {j : ℕ} {V : View a.web[j]!} {W : View a.web[(j+1)%4]!}
  {b c : Bool} {m : (a.web[j]!,b) ∈ Disk.marked} {n : (a.web[(j+1)%4]!,c) ∈ Disk.marked}

variable (P : Strip a j V W)

theorem slice {o : Bool} {x : Space} (h : x ∈ Standard.slab)
    (i : Scene.depth o x ≤ 1/3) :
    (x ∈ (slabFilm P).body ↔ xy x ∈ (Sewn.diagram (a:=a) (j:=j) V W o).diagram) ∧
    (x ∈ (slabFilm P).seam ↔ xy x ∈ (Sewn.diagram (a:=a) (j:=j) V W o).diagram ∧
      ¬ ∃ e ∈ edges (Sewn.graph a j o), rim (Sewn.diagram (a:=a) (j:=j) V W o) e (xy x)) := by
  let t := 3 * Scene.depth o x
  have u : 0 ≤ t := by
    change PL.up x ∈ Icc (0:ℝ) 1 at h
    cases o <;> simp only [t,Scene.depth,ite_true,Bool.false_eq_true,ite_false] <;> linarith [h.1,h.2]
  have v : t ≤ 1 := by dsimp [t]; linarith
  have r : third (atLevel (xy x) (Sewn.level o t)) = x := by
    change atLevel (xy x) (Sewn.level o t/3) = x
    suffices Sewn.level o t/3 = PL.up x by rw [this]; rfl
    cases o <;> simp [Sewn.level,t,Scene.depth]; ring
  have eq (U : Set Space) : x ∈ third '' U ↔ atLevel (xy x) (Sewn.level o t) ∈ U :=
    (show x ∈ third '' U ↔ third (atLevel (xy x) (Sewn.level o t)) ∈ third '' U from by rw [r]).trans
      third.injective.mem_set_image
  change (x ∈ third '' P.support ↔ _) ∧ (x ∈ third '' (P.support \ P.regular) ↔ _)
  rw [eq,eq,mem_sdiff,P.collar _ _ _ u v,P.openEdge _ _ _ u v]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem ends {o : Bool} {d : Bool} {k : (Sewn.graph a j o,d) ∈ Disk.marked}
    (S : Site (Sewn.diagram (a:=a) (j:=j) V W o) k) :
    Scene.EdgeAt o (slabFilm P) S.web.forget.val := by
  refine ⟨1/3,by norm_num,by norm_num,?_,?_⟩
  · intro x h i
    exact (slice P h i).1.trans (by change _ ↔ xy x ∈ S.web.support; rw [S.drawing,prescription_view])
  intro x h i
  change x ∈ (slabFilm P).seam ↔ xy x ∈ S.web.vertices
  rw [(slice P h i).2,smooth_ends S,← prescription_view,← S.drawing]
  exact ⟨fun z => Classical.byContradiction fun k => z.2 ⟨z.1,k⟩,
    fun k => ⟨S.web.trivalent.part k,fun z => z.2 k⟩⟩

variable (S : Site V m) (T : Site W n)

def Collared := Scene.Foam (slabFilm P) ∧
  Scene.EdgeAt false (slabFilm P) S.web.forget.val ∧
  Scene.EdgeAt true (slabFilm P) T.web.forget.val

theorem collared (B : Film.Triangulated P) (l : Models P) : Collared P S T :=
  ⟨foam P B l,ends (o:=false) (k:=m) P S,ends (o:=true) (k:=n) P T⟩

theorem actual (r : Collared P S T) (u : Admits S.web) :
    Actual S.web T.web (slabFilm P) := by
  let A : WebObject.Arrow S.web T.web :=
    ⟨Scene.arrow _ _ (slabFilm P) r.1 r.2.1 r.2.2⟩
  have z : Arrow.Represents (slabFilm P) A := ⟨r.1,r.2.1,r.2.2,rfl⟩
  exact (closed_iff z).mpr u

end Stage

end
end JFlat.Disk.MarkedInput.CutTests
