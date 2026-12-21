/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellSlab

/-! A locally finite family of closed convex domains suffices. Clip the
domains against the support so no ambient subdivision is retained. -/
namespace JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab
noncomputable section
open Set Topology Filter
open JFlat.PL (Space Plane atLevel xy)
open JFlat.Disk.Spherical.Fixed (Components atom transfer transfer_at)
open JFlat.Disk.Spherical.Fixed.Ordinary.Cellular
open Sweep
open scoped Classical
variable {S Z U : Set Space} {P : Prescribed.Diagram} {W : Set Plane}
  {A B : Representative P W} {K : Type} [Field K]

open JFlat.PL.Cone (ray)

def LinearOn (f : Space → Space) (S : Set Space) :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ t ∈ Icc (0:ℝ) 1, f (ray x y t) = ray (f x) (f y) t

def Domain (f : Space → Space) (S : Set Space) :=
  IsClosed S ∧ Straight S ∧ LinearOn f S

def Piecewise (f : Space → Space) (S : Set Space) :=
  ∃ U : Set (Set Space), U.Finite ∧ S ⊆ ⋃₀ U ∧ ∀ T ∈ U, Domain f T

variable {f : Space → Space} {h : Space ≃ₜ Space}

theorem locally_finite {ι : Type*} (cells : ι → Set Space) (l : LocallyFinite cells)
    (p : IsCompact S) (k : S ⊆ ⋃ i, cells i) (d : ∀ i, Domain f (cells i)) :
    Piecewise f S := by
  let I := {i | (cells i ∩ S).Nonempty}
  have m : I.Finite := l.finite_nonempty_inter_compact p
  refine ⟨cells '' I,m.image _,?_,?_⟩
  · intro x hx
    obtain ⟨i,t⟩ := mem_iUnion.mp (k hx)
    exact mem_sUnion.mpr ⟨_,⟨i,⟨x,t,hx⟩,rfl⟩,t⟩
  · rintro _ ⟨i,_,rfl⟩
    exact d i

private theorem clip_one (a : Domain f Z) (s : Covered S) (e : EqOn f h S) :
    Charts h (S ∩ Z) := by
  induction s with
  | nil => rw [empty_inter]; exact .nil
  | cons k _ ih =>
    rw [union_inter_distrib_right]
    refine Pieces.cons ⟨⟨k.1.inter_right a.1,k.2.inter a.2.1⟩,?_⟩
      (ih (e.mono subset_union_right))
    intro x u y v t l
    rw [← e (.inl (k.2 x u.1 y v.1 t l)),← e (.inl u.1),← e (.inl v.1)]
    exact a.2.2 x u.2 y v.2 t l

theorem charts (a : Piecewise f S) (s : Covered S) (e : EqOn f h S) : Charts h S := by
  obtain ⟨U,u,k,d⟩ := a
  suffices Charts h (S ∩ ⋃₀ U) by rwa [inter_eq_self_of_subset_left k] at this
  clear k
  induction U, u using Set.Finite.induction_on with
  | empty => rw [sUnion_empty,inter_empty]; exact .nil
  | @insert T U _ _ ih =>
    rw [sUnion_insert,inter_union_distrib_left]
    exact Pieces.join (clip_one (d T (mem_insert _ _)) s e)
      (ih (fun _ i => d _ (mem_insert_of_mem _ i)))

theorem piecewise (a : Charts h S) (e : EqOn f h S) : Piecewise f S := by
  induction a with
  | nil => exact ⟨∅,finite_empty,empty_subset _,by simp⟩
  | @cons A B k _ ih =>
    obtain ⟨U,u,t,d⟩ := ih (e.mono subset_union_right)
    refine ⟨insert A U,u.insert _,?_,?_⟩
    · rw [sUnion_insert]
      exact union_subset_union Subset.rfl t
    intro T g
    rcases mem_insert_iff.mp g with rfl|l
    · refine ⟨k.1.1.isClosed,k.1.2,?_⟩
      intro x u y v t l
      rw [e (.inl (k.1.2 x u y v t l)),e (.inl u),e (.inl v)]
      exact k.2 x u y v t l
    exact d _ l

structure Motion (A B : Representative P W) extends Isotopy where
  support : toIsotopy.finish '' A.support = B.support
  seams : toIsotopy.finish '' A.seams = B.seams
  linear : Piecewise toIsotopy.finish A.support

namespace Motion
variable (D : Motion A B)

def transport : Transport A B where
  map := D.lift 1
  charts := by
    obtain ⟨_,_,h⟩ := A.extension
    exact charts D.linear (covered h.shape) (D.lift_finish.symm.mono (support_inside A))
  support := (D.lift_finish.mono (support_inside A)).image_eq.trans D.support
  seams := (D.lift_finish.mono (seams_inside A)).image_eq.trans D.seams
  top _ := D.lift_fixed 1 (.inr rfl)

theorem endpoint : EqOn D.finish D.transport.map A.support :=
  D.lift_finish.symm.mono (support_inside A)

def restrict (h : Transport A B) (m : RelativeMotion h) : Motion A B where
  toIsotopy := Restrict.motion m
  support := ((Restrict.finish m).mono (support_inside A)).image_eq.trans h.support
  seams := ((Restrict.finish m).mono (seams_inside A)).image_eq.trans h.seams
  linear := piecewise h.charts ((Restrict.finish m).mono (support_inside A))

end Motion
end
end JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab
