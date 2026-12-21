/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.HalfValue
import JFlat.IntrinsicQuotient

/-! A homeomorphism of the lower half-space relative to the boundary
extends by the identity over the cylinder. Only its restriction to the
half-space matters. Locally finite affine domains suffice. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Extension
noncomputable section
open Set Topology
open Rays (XYZ)
open Sweep (Covered Block Straight)
open PL (xy atLevel)
open scoped Classical
variable {S T : Piece} {x : XYZ} {l : ℝ}


def half (l : ℝ) := {x : XYZ | PL.up x ≤ l}

structure Relative (l : ℝ) where
  f : XYZ → XYZ
  g : XYZ → XYZ
  continuous : ContinuousOn f (half l)
  inverse : ContinuousOn g (half l)
  forward : MapsTo f (half l) (half l)
  backward : MapsTo g (half l) (half l)
  left : LeftInvOn g f (half l)
  right : RightInvOn g f (half l)
  lid : ∀ u, f (atLevel u l) = atLevel u l

namespace Relative
variable (r : Relative l)

theorem low : Continuous PL.up := by unfold PL.up; fun_prop

theorem lid_f (x : XYZ) (p : PL.up x = l) : r.f x = x := by
  have e : atLevel (xy x) l = x := by rw [← p]; rfl
  exact e ▸ r.lid (xy x)

theorem lid_g (x : XYZ) (p : PL.up x = l) : r.g x = x := by
  have h := r.left (show x ∈ half l from p.le)
  rwa [r.lid_f x p] at h

def paste : XYZ ≃ₜ XYZ where
  toFun x := if PL.up x ≤ l then r.f x else x
  invFun x := if PL.up x ≤ l then r.g x else x
  left_inv x := by
    by_cases h : PL.up x ≤ l
    · dsimp only
      rw [ite_eq_left h,ite_eq_left (show PL.up (r.f x) ≤ l from r.forward h)]
      exact r.left h
    · simp [h]
  right_inv x := by
    by_cases h : PL.up x ≤ l
    · dsimp only
      rw [ite_eq_left h,ite_eq_left (show PL.up (r.g x) ≤ l from r.backward h)]
      exact r.right h
    · simp [h]
  continuous_toFun := continuous_if_le low continuous_const r.continuous
    continuous_id.continuousOn r.lid_f
  continuous_invFun := continuous_if_le low continuous_const r.inverse
    continuous_id.continuousOn r.lid_g

theorem lower (m : PL.up x ≤ l) : r.paste x = r.f x := ite_eq_left m
theorem upper (m : l ≤ PL.up x) : r.paste x = x := by
  rcases m.eq_or_lt with e|u
  · exact (r.lower e.ge).trans (r.lid_f _ e.symm)
  exact ite_eq_right (not_le.mpr u)

theorem padded (p : Below l S) (q : Below l T) (a : r.f '' S = T) :
    r.paste '' pad l S = pad l T := by
  have e : r.paste '' S = T := (image_congr (fun _ m => r.lower (p _ m))).trans a
  have u : column l S = column l T := by
    ext x
    have m := r.paste.injective.mem_set_image (s:=S) (a:=atLevel (xy x) l)
    rw [e,r.upper (show l ≤ PL.up (atLevel (xy x) l) from le_rfl)] at m
    simp only [column,mem_ofPred_eq,m]
  rw [split p,split q,image_union,e,u]
  have d : r.paste '' column l T = column l T :=
    (image_congr (show EqOn r.paste id (column l T) from fun _ h => r.upper h.1)).trans (image_id _)
  rw [d]

structure Domains (r : Relative l) (S : Piece) where
  ι : Type
  cells : ι → Piece
  finite : LocallyFinite cells
  cover : S ⊆ ⋃ i, cells i
  block : ∀ i, Block (cells i)
  below : ∀ i, Below l (cells i)
  affine : ∀ i, ∀ x ∈ cells i, ∀ y ∈ cells i, ∀ t ∈ Icc (0:ℝ) 1,
    r.f (PL.Cone.ray x y t) = PL.Cone.ray (r.f x) (r.f y) t

theorem charts (d : r.Domains S) (c : IsCompact S) : ∃ U, S ⊆ U ∧ Sweep.Charts r.paste U := by
  let I := {i | (d.cells i ∩ S).Nonempty}
  have k : I.Finite := d.finite.finite_nonempty_inter_compact c
  refine ⟨⋃ i ∈ I, d.cells i,?_,?_⟩
  · intro x hx
    obtain ⟨i,m⟩ := mem_iUnion.mp (d.cover hx)
    exact mem_biUnion ⟨x,m,hx⟩ m
  clear_value I
  induction I, k using Set.Finite.induction_on with
  | empty => simp; exact .nil
  | @insert i J _ _ ih =>
    rw [biUnion_insert]
    refine Sweep.Pieces.cons ⟨d.block i,?_⟩ ih
    intro x hx y hy t ht
    rw [r.lower (d.below i _ ((d.block i).2 _ hx _ hy _ ht)),
      r.lower (d.below i _ hx),r.lower (d.below i _ hy)]
    exact d.affine i x hx y hy t ht

theorem above (c : Covered S) (p : ∀ x ∈ S, l ≤ PL.up x) : Sweep.Charts r.paste S := by
  induction c with
  | nil => exact .nil
  | cons h _ ih =>
    refine Sweep.Pieces.cons ⟨h,?_⟩ (ih fun x m => p x (.inr m))
    intro x hx y hy t ht
    rw [r.upper (p _ (.inl (h.2 _ hx _ hy _ ht))),r.upper (p _ (.inl hx)),
      r.upper (p _ (.inl hy))]

theorem collar_charts (d : r.Domains S) (c : IsCompact S) (p : Below l S)
    (q : Covered (pad l S)) : ∃ U, pad l S ⊆ U ∧ Sweep.Charts r.paste U := by
  obtain ⟨U,k,v⟩ := r.charts d c
  have eq : column l S = pad l S ∩ {x | l ≤ PL.up x} := by
    ext x
    constructor
    · intro m
      exact ⟨(split p).symm ▸ (show x ∈ S ∪ column l S from .inr m),m.1⟩
    · rintro ⟨⟨a,b⟩,h⟩
      exact ⟨h,a,by rwa [flatten,min_eq_right h] at b⟩
  have col : Covered (column l S) := by
    rw [eq]
    refine q.restrict fun _ z => ⟨z.1.inter_right (isClosed_le continuous_const low),z.2.inter ?_⟩
    intro x hx y hy t ht
    change l ≤ PL.up x at hx
    change l ≤ PL.up y at hy
    change l ≤ (1-t)*PL.up x+t*PL.up y
    linarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht.2),mul_le_mul_of_nonneg_left hy ht.1]
  rw [split p]
  exact ⟨_,union_subset_union k subset_rfl,v.join (r.above col fun _ m => m.1)⟩

end Relative
end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Extension
