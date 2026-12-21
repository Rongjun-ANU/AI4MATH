/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.SourcePairing

/-! Source-only bounds for the actual W4 histories. The image of a
single graded family is finite because x has just 180 coordinates in
a finite field and the complementary tests separate its classes. -/
namespace JFlat.Disk.MarkedInput
noncomputable section
open Spherical.Fixed Spherical.Fixed.Ordinary Points Matrix Submodule Module

theorem finite_image {α β γ : Type} [Finite γ] (f : α → β) (g : α → γ)
    (k : ∀ a b, g a = g b → f a = f b) : (Set.range f).Finite := by
  let L : Set.range f → γ := fun z => g z.property.choose
  apply Finite.of_injective L
  intro a b h
  exact Subtype.ext (a.property.choose_spec.symm.trans ((k _ _ h).trans b.property.choose_spec))

variable {t u v : Frame} (p : wFrames = some (t,u,v))
  (H : Cellular.Foam.FormulaAt (w_geometry p) (w_geometry p).x)

abbrev sourceDegree :=
  Cellular.Foam.graded (w_corners p).x.marked (w_realized p) (w_corners p) H

theorem degree_finite (d : ℤ) : FiniteDimensional F ((sourceDegree p H).piece d) := by
  let G := w_geometry p
  let m := (w_corners p).x.marked
  let C := (Cellular.sources G).family G.x m
  let L := sourceDegree p H
  let B := Cellular.Foam.boundary G G.x (Exhaust.all_eight m)
  let _ : Finite K := Finite.of_injective Scalar64.code (by rintro ⟨a⟩ ⟨b⟩ h; exact congrArg _ h)
  let φ := fun a : IncomingAt p d => Expansion.observe C x (a.val.forget m)
  refine Module.Finite.span_of_finite F (finite_image (L.raw d) φ ?_)
  intro a b eq
  have same : L.asState d a = L.asState d b := by
    apply L.separate d
    intro y
    change B.close (B.gen a.val) y.val = B.close (B.gen b.val) y.val
    rw [B.close_gen,B.close_gen]
    apply bits.injective
    have ha : a.val.body.degree = d := a.property
    have hb : b.val.body.degree = d := b.property
    have hy : y.val.body.degree = -d := y.property
    have h := ordinary_points p H
    exact (h a.val y.val (by rw [ha,hy]; omega) x (.inl rfl)).symm.trans
      ((congrArg (fun z => dotProduct z (Expansion.observe C x (y.val.forget m))) eq).trans
        (h b.val y.val (by rw [hb,hy]; omega) x (.inl rfl)))
  exact congrArg Subtype.val same

include H in
theorem source_upper {I J : Type} [Fintype I] [Fintype J]
    (a : J → IncomingAt p (-1)) (b : I → IncomingAt p 1) :
    (binaryMatrix p a b).rank ≤ 19 := by
  let G := w_geometry p
  let m := (w_corners p).x.marked
  let C := (Cellular.sources G).family G.x m
  let R := Cellular.Foam.expansion m (w_realized p) (w_corners p) H
  have inc : Includes C true := fun A u => Registered.disk A u
  let T : I → C.Generator := fun i => (b i).val.forget m
  have hi := Source.limit R (Points.actual p) inc T (fun i => (b i).property)
  rw [← (agreement p a b (ordinary_points p H)).2.2.1,rank_eq_finrank_span_cols]
  refine (Submodule.finrank_mono ?_).trans hi
  apply span_le.mpr
  rintro _ ⟨j,rfl⟩
  have neg : (a j).val.forget m ∈ Source.negative C := by
    change (a j).val.body.degree < 0 ∧ (a j).val.body.degree % 2 = 1
    rw [(a j).property]
    decide
  exact ⟨_,subset_span ⟨⟨_,neg⟩,rfl⟩,rfl⟩

theorem source_dimension_le :
    finrank F ((sourceDegree p H).piece (-1)) ≤ 19 := by
  let _ := degree_finite p H (-1)
  obtain ⟨a,b,r⟩ := (sourceDegree p H).sample_rank (-1) _ rfl
  exact r ▸ source_upper p H a b

end
end JFlat.Disk.MarkedInput
