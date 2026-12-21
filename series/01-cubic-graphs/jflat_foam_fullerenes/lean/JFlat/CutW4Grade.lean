/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.CutW4Data

/-! Two elementary restrictions at the marked corner. A triple of
dots acts by zero after specialization. A settled neighboring basis
with no entry in degree minus six rules out that whole degree. -/
namespace JFlat.Disk.MarkedInput.CutTests
noncomputable section
open Spherical.Fixed Spherical.Fixed.Ordinary Spherical.Fixed.Ordinary.Sewn
open Unbounded Unbounded.Shell Unbounded.Shell.Joint Unbounded.Shell.Joint.Tables
open Standard Standard.Slab Standard.Slab.WebObject
open Cellular.Intrinsic JFlat.Boundary.Restriction
variable {t : Frame} {G : Geometry t.input} {l : Corners t.input}
namespace Oblique
open W4Index
variable {s e : Frame}
variable {A : Boundary} {j n : ℕ} {u : Fin n → A.Free}

theorem span_le (surj : Function.Surjective (A.sample u)) (L : Submodule F A.State)
    (a : ∀ i, A.classOf (u i) ∈ L) (v : A.State) : v ∈ L := by
  have eq : L.mkQ.comp (A.sample u) = 0 := by
    apply (Pi.basisFun F (Fin n)).ext
    intro i
    rw [LinearMap.comp_apply,A.sample_apply,LinearMap.zero_apply]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (a i)
  obtain ⟨y,rfl⟩ := surj v
  exact (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.congr_fun eq y)

def Missing {w : Web} {V : View w} {C : Ordinary.Family V}
    (P : Points.Expansion C) :=
  ∀ a : C.Generator, a.val.degree = -6 → P.law.boundary.classOf (P.law.boundary.gen a) = 0

theorem missing {X : View t.input.web[j]!} {C : Ordinary.Family X}
    (P : Points.Expansion C) (U : Rows t j n) (z : Family.ClosedLaw.Contains C U)
    (p : t.prepared j n false = true) (cap : P.law.Rank (enumerate t.input.web[j]!).size)
    (card : t.input.colors[j]!.size = n) {B : Mat n n}
    (g : U.closedGram Scalar64.roots B) (rank : Matrix.rank B = n)
    (gap : ∀ i : Fin n, (t.v j i.val).degree ≠ -6) : Missing P := by
  let L := P.law
  let wt := StateDegree.ofLaw L
  have l : (L.place U z).Lifts := fun i hi => False.elim (undivided p i hi)
  have bound : L.boundary.Bound n :=
    reduced_bound (L.bound (by rw [← card,U.colors]; exact cap))
  have surj := (L.boundary.saturation bound ((L.place U z).gram l g) rank).1.2
  have all (v) := span_le surj (LinearMap.ker (wt.project (-6)))
    (fun i => LinearMap.mem_ker.mpr ((wt.projection _ (StateDegree.placed L U z l i)).trans
      (ite_eq_right (gap i)))) v
  intro a ha
  have h : L.boundary.classOf (L.boundary.gen a) ∈ wt.piece (-6) :=
    Submodule.subset_span ⟨⟨a,ha⟩,rfl⟩
  exact ((wt.projection (-6) h).trans (ite_eq_left rfl)).symm.trans
    (LinearMap.mem_ker.mp (all _))

variable {a : Input} {J : Geometry a} {w : Web} {b : Bool} {V : View w} {m : (w,b) ∈ Disk.marked}

theorem triple (P : Points.Expansion (familyAt J V m))
    {D : Body V} (d : Registered (J.sources (start chosen.extend)) D) (R : D.Track) :
    P.law.boundary.classOf (P.law.boundary.gen
      (⟨R.add,Registered.mark d R⟩ : (familyAt J V m).Generator)) = 0 := by
  classical
  let C := familyAt J V m
  let x : C.Generator := ⟨D,d⟩
  let tr : ∀ z : C.Generator, Body.Track z.val :=
    Function.update ((J.sources (start chosen.extend)).rail (hw:=m)) x R
  let N : TripleDots.Marking (P.law.form rfl) := {
    add := fun z : C.Generator => (⟨_,Registered.mark z.property (tr z)⟩ : C.Generator)
    cards := by
      intro z i _
      obtain ⟨l,u,v⟩ := (tr z).cards (Registered.properties (S:=J.sources (start chosen.extend))
        (z : C.Generator).property).1 i
      exact ⟨l,.of_eq u,.of_eq v⟩
  }
  have pos : N.add x = (⟨R.add,Registered.mark d R⟩ : C.Generator) := by
    apply Subtype.ext (p:=C.included)
    change (tr x).add = R.add
    rw [show tr x = R from Function.update_self ..]
  rw [← pos,← map_zero P.law.boundary.classOf]
  apply (P.law.boundary.class_eq _ _).mpr
  intro y
  have k := N.zero (TripleDots.regular_fromClosed (P.law.cuts rfl) (P.law.weights rfl)) x y
  rw [Form.zero,inspect_test,JFlat.Boundary.inspect_class] at k
  rw [map_zero]
  exact k

end Oblique

end
end JFlat.Disk.MarkedInput.CutTests
