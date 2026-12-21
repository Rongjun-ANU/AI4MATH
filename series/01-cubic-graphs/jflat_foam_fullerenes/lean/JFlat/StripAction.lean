/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.StripCompose

/-! The induced linear map agrees with generic-cut composition on
every incoming class. One realized word supplies the initial filling. -/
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

open JFlat.Boundary.Restriction
variable {a : Input} {j : ℕ} {V : View a.web[j]!} {W : View a.web[(j+1)%4]!}
  {b c : Bool} {m : (a.web[j]!,b) ∈ Disk.marked} {n : (a.web[(j+1)%4]!,c) ∈ Disk.marked}
variable (P : Strip a j V W) (S : Site V m) (T : Site W n)

variable {G : Geometry a} (L : Points.Expansion (familyAt G V m))
  (M : Points.Expansion (familyAt G W n))

def Acts (d : (S.space L).State →ₗ[F] (T.space M).State) :=
  ∃ p : Actual S.web T.web (slabFilm P), ∀ x : S.Tests,
    d ((S.space L).classOf ((S.space L).gen x)) =
      (T.space M).classOf ((T.space M).gen (applyCut P S T p x))

theorem acts (z : Collared P S T) (u : Admits S.web) (q : Physical (familyAt G W n))
    (h : Full (A:=L.law.boundary) (S.pick G))
    (k : Full (A:=M.law.boundary) (T.pick G))
    (f : Saddle L.law.boundary M.law.boundary)
    (e : ∀ A : Rep V, ((f.glue (S.enter G A)) : (familyAt G W n).Generator).val = result P S A) :
    Acts P S T L M (JFlat.Boundary.Restriction.middle h k f) := by
  have p := actual P S T z u
  refine ⟨p,fun x => ?_⟩
  have v := composed_state P S T z p M.law q (S.rep x) _ (e (S.rep x))
  rw [S.represent] at v
  apply (T.space M).inspect_injective
  funext y
  refine (middle_test h k f x y).trans ?_
  rw [Boundary.inspect_class,Boundary.close_gen]
  exact replace_left (A:=M.law.boundary) v _

theorem onward (z : Collared P S T) (u : Admits S.web) : Admits T.web :=
  u.next (Cut.forget (Cut.mk (actual P S T z u)))

theorem initial {t : Frame} {d : ℕ} {X : View t.input.web[0]!}
    {l : (t.input.web[0]!,true) ∈ Disk.marked} (S : Site X l) (row : Rows t 0 d)
    (pos : 0 < d) (r : Site.Realizes (V:=X) (b:=true)) : Admits S.web := by
  let U := row.supported ⟨0,pos⟩
  obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil (t.original 0 0).terms (by
    intro h
    have v := (Bool.and_eq_true_iff.mp U.valid).1
    simp [h] at v)
  obtain ⟨A,_⟩ := r _ (Tables.selected U ⟨u,hu⟩)
  exact ⟨Cut.forget (Cut.identify empty S.web (S.cut A))⟩

end Stage

end
end JFlat.Disk.MarkedInput.CutTests
