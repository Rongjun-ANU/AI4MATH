/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.HalfRim

/-! The padded generator reads the Euler characteristics of the
original retained surfaces. Each dot contributes in its original
component. There are no input counts, grading or extension lists. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic
noncomputable section
open Set Topology MarkedInput
open Rays (XYZ)
open scoped Classical
variable {w : Web} {V : View w}

open Extension
open PL (xy atLevel)

theorem in_band {S T : Piece} (p : PL.Polyhedral S) (q : Sweep.Wires T)
    {f : Components (S \ T) → ℕ} (a : ∀ y ∈ T, ∀ k < 3, y ∈ nearColor f k)
    (k : ℕ) (x : XYZ) :
    x ∈ band f (· ≠ k) ↔ x ∈ S ∧ ∀ m : x ∈ S \ T, f (atom m) ≠ k := by
  let _ := Sweep.facets (Sweep.away p q)
  constructor
  · intro h
    refine ⟨band_inside f k sdiff_subset (PL.Cone.uniform p 0).1.isClosed h,fun m => ?_⟩
    obtain ⟨_,e⟩ := (mem_band m inter_subset_left f (· ≠ k)).mp h
    exact e
  · rintro ⟨s,e⟩
    by_cases t : x ∈ T
    · exact Sweep.singular_in (a x t) k
    exact (mem_band (show x ∈ S \ T from ⟨s,t⟩) inter_subset_left _ _).mpr ⟨_,e ⟨s,t⟩⟩

namespace Half
variable (A : Half V) (h : PL.Polygonal V.diagram) {c : Paint}
  (f : (A.collar h).body.Color c)

theorem retained (k : ℕ) :
    band f.val (· ≠ k) = pad A.level (band (A.colors h c f).val (· ≠ k)) := by
  have t : (A.collar h).Legal c f.val := f.property
  have s := (A.colors h c f).property.2.1
  ext x
  erw [in_band (A.collar h).poly (A.collar h).graph t.2.1]
  change _ ↔ PL.up x ≤ A.level+1 ∧ flatten A.level x ∈ band _ _
  erw [in_band A.poly A.graph s]
  constructor
  · rintro ⟨m,e⟩
    refine ⟨m.1,m.2,fun n => ?_⟩
    have r : x ∈ (A.collar h).regular := by rw [A.padded]; exact ⟨m.1,n⟩
    exact fun a => e r ((A.same h f.val r n).symm.trans a)
  · rintro ⟨u,v,e⟩
    refine ⟨⟨u,v⟩,fun r => ?_⟩
    have n := (show x ∈ pad A.level A.regular by rw [← A.padded]; exact r).2
    exact fun a => e n ((A.same h f.val r n).trans a)

theorem count (k : ℕ) : (A.collar h).body.count c f k =
    Sweep.euler (band (A.colors h c f).val (· ≠ k)) := by
  let _ := Sweep.facets (Sweep.away A.poly A.graph)
  have b := band_inside (A.colors h c f).val k sdiff_subset (PL.Cone.uniform A.poly 0).1.isClosed
  change Sweep.euler (band f.val (· ≠ k)) = _
  rw [A.retained h f k]
  exact (preserve (Sweep.retained A.poly A.graph _ k) (fun _ m => A.below _ (b m))).2

theorem groups : (A.collar h).body.groups f.val =
    A.dots.map fun x => ((A.colors h c f).val (atom x.property),1) := by
  change (A.dots.map A.appendDot).map (fun x => (f.val (atom x.property),1)) = _
  rw [List.map_map]
  refine List.map_congr_left fun x _ => ?_
  exact congrArg (fun j => (f.val j,(1:ℕ)))
    (extend_at A.flat (A.padded h) x.property (A.appendDot x).property).symm

theorem normalized :
    (A.collar h).body.degree = A.degree ∧
    ∀ (c : Paint) (g : (A.collar h).body.Color c),
      ((A.collar h).body.groups g.val =
        A.dots.map fun x => ((A.colors h c g).val (atom x.property),1)) ∧
      ∀ k, (A.collar h).body.count c g k = Sweep.euler (band (A.colors h c g).val (· ≠ k)) :=
  ⟨A.grade h,fun _ g => ⟨A.groups h g,A.count h g⟩⟩

end Half

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic
