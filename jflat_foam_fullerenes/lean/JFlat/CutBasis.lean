/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.CutSpan

/-! Test the Gram and image matrices on generic cuts of the selected
words in frame order. The source is the column and the target tester
is the row. -/
namespace JFlat.Disk.MarkedInput.CutTests
noncomputable section
open Spherical.Fixed Spherical.Fixed.Ordinary Spherical.Fixed.Ordinary.Sewn
open Unbounded Unbounded.Shell Unbounded.Shell.Joint Unbounded.Shell.Joint.Tables
open Standard Standard.Slab Standard.Slab.WebObject
open Cellular.Intrinsic Film.Boundary
variable {w : Web} {b : Bool} {V : View w} {m : (w,b) ∈ Disk.marked}
open JFlat.Boundary.Restriction
variable {n r : ℕ} {A B : Boundary} {U Z : Type}
  {i : U → A.Foam} {j : Z → B.Foam} {s : Fin n → A.Free} {t : Fin r → B.Free}
  {x : Fin n → U} {y : Fin r → Z}

def Matches (i : U → A.Foam) (s : Fin n → A.Free) (x : Fin n → U) :=
  ∀ k, A.classOf (s k) = A.classOf (A.gen (i (x k)))

theorem Matches.gram (u : Matches i s x) (h : Full i) {D : Mat n n} (a : A.Gram s D) :
    ∀ l k, (A.restrictTo i).closed (x k) (x l) = D l k := by
  intro l k
  rw [← a l k,u k,← JFlat.Boundary.swap_test h.symm,u l,A.testing_single,h.symm]

def ImageEntries {A B : Boundary} (f : A.State →ₗ[F] B.State)
    (x : Fin n → A.Foam) (y : Fin r → B.Foam) (D : Mat r n) :=
  ∀ l k, B.inspect (f (A.classOf (A.gen (x k)))) (y l) = D l k

theorem Matches.images (u : Matches i s x) (v : Matches j t y)
    (h : Full i) (k : Full j) {D : Mat r n} {f : Saddle A B} (a : f.Images s t D) :
    ImageEntries (JFlat.Boundary.Restriction.middle h k f) x y D := by
  intro l m
  rw [middle_test,← a l m,← f.induced_class,u m,f.induced_class]
  have eq : f.onFree (A.gen (i (x m))) = B.gen (f.glue (i (x m))) := by
    simp [Saddle.onFree,Boundary.gen,Finsupp.linearCombination_single]
  rw [eq,← JFlat.Boundary.swap_test k.symm,v l,B.testing_single,k.symm]

theorem Matches.basis (u : Matches i s x) (h : Full i)
    (span : Function.Bijective (A.sample s)) :
    Function.Bijective ((A.restrictTo i).sample (fun l => (A.restrictTo i).gen (x l))) := by
  have eq : (A.restrictTo i).sample (fun l => (A.restrictTo i).gen (x l)) =
      (equiv h).symm.toLinearMap.comp (A.sample s) := by
    apply (Pi.basisFun F (Fin n)).ext
    intro m
    apply (equiv h).injective
    rw [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.apply_symm_apply,
      JFlat.Boundary.sample_apply,entry,JFlat.Boundary.sample_apply,u]
  rw [eq]
  exact (equiv h).symm.bijective.comp span

namespace Site
variable {t : Frame} {j : ℕ} {G : Geometry t.input} {X : View t.input.web[j]!}
  {M : Active t.input j} (S : Site X M.marked) (P : Points.Expansion (familyAt G X M.marked))

def Ordered (x : Fin n → S.Tests) :=
  ∀ k, ∃ (u : Supported.Index (t.original j (k : Fin n).val)) (A : Rep X),
    u.val ∈ decorated t.input.web[j]! (j == 0) ∧ Reads A t.input.web[j]! u.val ∧ S.cut A = x k

theorem samples (r : Site.Realizes (V:=X) (b:=j == 0))
    (U : Rows t j n) (p : t.prepared j n false = true)
    (l : (P.law.place U (contains M U)).Lifts) :
    ∃ x : Fin n → S.Tests, S.Ordered (M:=M) x ∧ Matches (A:=P.law.boundary) (S.pick G)
      ((P.law.place U (contains M U)).reps l) x := by
  let Z := P.law.place U (contains M U)
  choose u e using single_row Z l p
  choose A rA hA using fun k =>
    S.supported P.law r (U.supported k) (u k) (Z.part k (u k)) rfl
  exact ⟨fun k => S.cut (A k),fun k =>
    ⟨u k,A k,Tables.selected (U.supported k) (u k),rA k,rfl⟩,fun k => (e k).trans (hA k)⟩

end Site

end
end JFlat.Disk.MarkedInput.CutTests
