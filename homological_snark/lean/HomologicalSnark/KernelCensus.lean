import HomologicalSnark.MaskRotations
import HomologicalSnark.BlanusaEmbedding
import HomologicalSnark.PolygonGenus
import HomologicalSnark.VerifiedTable

/-! A kernel-only proof of the orientable census, via the exact number of
graph cycles killed in ambient singular homology.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open CategoryTheory
open scoped Classical
noncomputable section
namespace HomologicalSnark.RotationMasks
open Singular Singular.OrientedPolygons Singular.Rotation Singular.EmbeddingFaces
open BlanusaCensus RotationCensus CutElimination PolygonGenus
open TraceGenus (triples rootPaths TurnFree SupportsRotation)
open RotationGenus (genus)

theorem size_from_surface {G : Presentation 27} {c : Chart} {z : X} (h : FullChart G c z)
    (J : EdgeIncidence G) (ι : Fin G.stars.length ≃ Vertex)
    (which : G = blanusaOne ∨ G = blanusaTwo)
    (frame : triples (vertices J ι) ∧ ∃ d, rootPaths (vertices J ι) d)
    (conn : Fan.ConnectedEdges J.ends) (stars : Stars J ι)
    {t : Order} (ok : Regular (vertices J ι) t) (i : Bits) :
    (codewords c z).countP (test (vertices J ι) t i) = 2^(10-2*genus (spin ok i)) := by
  let p := spin ok i
  let P := polygonsOf p
  have turn : localTurn P = p := turns_of p
  have valid : TraceGenus.Cubic (vertices J ι) (localTurn P) := by
    rw [turn]
    exact spin_valid ok i
  have corners : Fan.Corners J.ends P := by
    intro s
    apply ι.injective
    have step := valid.1 (TraceGenus.rev s)
    change vertices J ι (successor P (TraceGenus.rev (TraceGenus.rev s))) = _ at step
    rw [TraceGenus.rev_rev,TraceGenus.rev_at] at step
    exact step
  have pos : ∀ f, 0 < P.length f := fun f => Fan.permutation_pos _ _ _ _ f
  letI : Nonempty (Fin G.stars.length) := ⟨ι.symm 0⟩
  have R := Fan.realization J.ends P conn corners pos
  let Y := Fan.surface J.ends P
  let g := Fan.embedGraph J.ends P
  letI : ChartedSpace Plane Y := Fan.charted (Edmonds.loopless J) corners pos (stars P valid)
  letI := R.compactSpace
  letI := R.connectedSpace
  letI := R.t2Space
  let idY := CategoryTheory.Iso.refl Y
  obtain ⟨fin,rank⟩ := rank_turn J P idY ι which frame conn corners pos
  rw [turn] at rank
  have gen := blanusa_generates which J g R.embedding.isEmbedding.injective
    (fun t => (R.disks t).some)
  refine h.fibre_count add_self_mod_two _ gen (factorClass_add _) _ ?_ _ ?_ ?_
  · intro x
    rw [spin_cut ok]
    have eq := cut J P idY pos x
    rw [turn] at eq
    change factorClass ((graphDrawing J).map (g ≫ 𝟙 Y)) x = 0 ↔ _ at eq
    rw [Category.comp_id] at eq
    exact eq.symm
  · have card := Nat.card_congr (Module.finBasis F₂ (H₁ Y)).equivFun.toEquiv
    rw [Nat.card_fun,Nat.card_fin,Nat.card_zmod,rank] at card
    exact card
  · have := (any_genus ok frame i).2
    omega

theorem one_size (i : Bits) :
    (codewords BlanusaCensus.first 0x98c).countP (test originOne firstNext i) =
      2^(10-2*genus (spin one_regular i)) :=
  size_from_surface fullOne firstIncidence (Equiv.refl _) (.inl rfl)
    TraceGenus.first_frame first_connected (fun P => cubic_stars _ P TraceGenus.first_frame.1)
    one_regular i

theorem first_census :
    [1,2,3,4,5].map (byGenus one_regular blanusaOne) =
      [(0,0),(432,0),(17296,24),(85696,9872),(27648,27648)] :=
  (rows_exact one_regular TraceGenus.first_frame one_size fullOne).symm.trans left_table

theorem first_spectrum (g : Nat) :
    SupportsRotation blanusaOne TraceGenus.firstAt g ↔ g = 3 ∨ g = 4 ∨ g = 5 := by
  have eq := spectrum one_regular TraceGenus.first_frame one_size fullOne g _ _ _ _ _ left_table left_sphere
  change SupportsRotation blanusaOne originOne g ↔ _
  simpa using eq

theorem first_polygonal (g : Nat) :
    SupportsPolygon firstIncidence g ↔ g = 3 ∨ g = 4 ∨ g = 5 :=
  (first_correspondence _).trans (first_spectrum g)

theorem first_normalize (p : TraceGenus.Turn) (c : TraceGenus.Cubic TraceGenus.firstAt p) :
    ∃! i, spin one_regular i = p ∨ spin one_regular i = p⁻¹ :=
  all_spins one_regular TraceGenus.first_frame.1 p c

theorem two_size (i : Bits) :
    (codewords BlanusaCensus.second 0xf8).countP (test originTwo secondNext i) =
      2^(10-2*genus (spin two_regular i)) :=
  size_from_surface fullTwo secondIncidence (Equiv.refl _) (.inr rfl)
    TraceGenus.second_frame second_connected (fun P => cubic_stars _ P TraceGenus.second_frame.1)
    two_regular i

theorem second_census :
    [1,2,3,4,5].map (byGenus two_regular blanusaTwo) =
      [(4,0),(588,0),(18608,0),(85760,11506),(26112,26112)] :=
  (rows_exact two_regular TraceGenus.second_frame two_size fullTwo).symm.trans right_table

theorem second_spectrum (g : Nat) :
    SupportsRotation blanusaTwo TraceGenus.secondAt g ↔ g = 4 ∨ g = 5 := by
  have eq := spectrum two_regular TraceGenus.second_frame two_size fullTwo g _ _ _ _ _ right_table right_sphere
  change SupportsRotation blanusaTwo originTwo g ↔ _
  simpa using eq

theorem second_polygonal (g : Nat) :
    SupportsPolygon secondIncidence g ↔ g = 4 ∨ g = 5 :=
  (second_correspondence _).trans (second_spectrum g)

theorem second_normalize (p : TraceGenus.Turn) (c : TraceGenus.Cubic TraceGenus.secondAt p) :
    ∃! i, spin two_regular i = p ∨ spin two_regular i = p⁻¹ :=
  all_spins two_regular TraceGenus.second_frame.1 p c

theorem first_minimum_orbits (i : Bits) :
    (∃ orbit ∈ RotationOrbits.classes, i ∈ orbit) ↔
    genus (spin one_regular i) = 3 ∧ TurnFree blanusaOne (spin one_regular i) := by
  simpa only [List.mem_flatten] using bit_exact one_regular TraceGenus.first_frame
    one_size fullOne (g := 3) (by decide) RotationOrbits.classes.flatten left_minimum i

end HomologicalSnark.RotationMasks
end
