/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.StripContact
import JFlat.CutSquare

/-! Insertion of the product cylinder leaves the incoming cut class
unchanged. The resulting representative compares to the registered glue. -/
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

theorem evaluate {w : Web} {b : Bool} {V : View w} {m : (w,b) ∈ Disk.marked}
    (S : Site V m) (x : S.Tests) {a : Scene}
    (h : Arrow.Represents a (Cut.forget (Cut.identify empty S.web x)))
    {K : Type} [Field K] (c : Paint) (s : Specialization K) :
    Cut.genericCoordinate S.drawing w c s x =
      (Raw.onScene h.1).value (prescription V) w c s := by
  obtain ⟨A,rfl⟩ := S.onto x
  rw [Site.cut,Cut.genericHalf,Equiv.trans_apply,Equiv.apply_symm_apply,
    Cut.forget_half] at h
  have u := WebObject.classes_mk S.web S.drawing A
  have k := Scene.exact_iff.mp (h.2.2.2.trans u.2.2.2.symm)
  exact (Cut.on_half S.drawing w c s A).trans (Raw.value_at h.1 A k w c s).symm

variable {a : Input} {j : ℕ} {V : View a.web[j]!} {W : View a.web[(j+1)%4]!}
  {b c : Bool} {m : (a.web[j]!,b) ∈ Disk.marked} {n : (a.web[(j+1)%4]!,c) ∈ Disk.marked}
variable (P : Strip a j V W) (S : Site V m) (T : Site W n)

def applyCut (p : Actual S.web T.web (slabFilm P)) (x : S.Tests) : T.Tests :=
  (Cut.identify empty T.web).symm (Cut.comp (Cut.mk p) (Cut.identify empty S.web x))

theorem stacked (z : Collared P S T) (p : Actual S.web T.web (slabFilm P)) (A : Rep V) :
    Arrow.Represents (extended P S A)
      (Cut.forget (Cut.identify empty T.web (applyCut P S T p (S.cut A)))) := by
  have v : Arrow.Represents (slabFilm P) (Cut.forget (Cut.mk p)) :=
    ⟨z.1,z.2.1,z.2.2,(Cut.raw p).symm⟩
  have k := Arrow.stack v (Arrow.stack (Arrow.cylinder S.web)
    (WebObject.classes_mk S.web S.drawing A))
  rw [Arrow.identity_comp] at k
  rw [applyCut,Equiv.apply_symm_apply,Cut.forget_comp,Site.cut,Cut.genericHalf,
    Equiv.trans_apply,Equiv.apply_symm_apply,Cut.forget_half]
  exact k

variable {G : Geometry a} {K : Type} [Field K] {R : Roots K}

theorem composed_state (z : Collared P S T) (p : Actual S.web T.web (slabFilm P))
    (L : (familyAt G W n).ClosedLaw R) (q : Physical (familyAt G W n))
    (A : Rep V) (Y : (familyAt G W n).Generator) (e : Y.val = result P S A) :
    L.boundary.classOf (L.boundary.gen Y) =
      L.boundary.classOf (L.boundary.gen (T.pick G (applyCut P S T p (S.cut A)))) := by
  have u := stacked P S T z p A
  have h := (align P S A u.1).some
  rw [← e] at h
  obtain ⟨l,k⟩ := q.1 Y
  have t := (familyAt G W n).trace Y.val Y.property
  apply same_state L
  · intro i hi
    rw [T.pick_entries G _ R _ hi,evaluate T _ u]
    exact h.entries T t l k R i hi
  rw [T.pick_degree, Cut.degree,WebObject.degree_mk u]
  exact h.grading l k T t ((familyAt G W n).graded _ Y.property) R

end Stage

end
end JFlat.Disk.MarkedInput.CutTests
