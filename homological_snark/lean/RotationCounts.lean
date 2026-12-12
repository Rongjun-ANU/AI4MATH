import HomologicalSnark.RotationTable
import HomologicalSnark.RotationOrbits
import HomologicalSnark.RotationSingular
import HomologicalSnark.TraceGenus
import HomologicalSnark.PolygonGenus
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! Compiler-backed finite evaluation of the two full rotation censuses.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.RotationCounts
open RotationCensus

set_option Elab.async false

def firstTable : Census := ⟨true, #[(0,0),(27648,27648),(0,0),(85696,9872),(0,0),
  (17296,24),(0,0),(432,0),(0,0),(0,0)], (RotationOrbits.classes.flatten.map BitVec.toNat).mergeSort⟩

def secondTable : Census := ⟨true, #[(0,0),(26112,26112),(0,0),(85760,11506),(0,0),
  (18608,0),(0,0),(588,0),(0,0),(4,0)], []⟩

theorem first_full_census : census (blanusaEdges 7 9) certificateOne.factors = firstTable := by
  native_decide

theorem second_full_census : census (blanusaEdges 2 3) certificateTwo.factors = secondTable := by
  native_decide

theorem first_every_trace (b : Bits) : (trace (moves (blanusaEdges 7 9)) b).Traces (blanusaEdges 7 9) :=
  all_rotations_traced (fs := certificateOne.factors) (congrArg Census.valid first_full_census) b

theorem second_every_trace (b : Bits) : (trace (moves (blanusaEdges 2 3)) b).Traces (blanusaEdges 2 3) :=
  all_rotations_traced (fs := certificateTwo.factors) (congrArg Census.valid second_full_census) b

theorem first_supported_faces (f : Nat) :
    Supports (blanusaEdges 7 9) blanusaOne f ↔ f = 1 ∨ f = 3 ∨ f = 5 :=
  supports_from_table blanusaOne_factors first_full_census rfl (fun j => j = 1 ∨ j = 3 ∨ j = 5)
    (by decide) (by intros; omega) f

theorem second_supported_faces (f : Nat) :
    Supports (blanusaEdges 2 3) blanusaTwo f ↔ f = 1 ∨ f = 3 :=
  supports_from_table blanusaTwo_factors second_full_census rfl (fun j => j = 1 ∨ j = 3)
    (by decide) (by intros; omega) f

theorem first_genus_spectrum (g : Nat) :
    SupportsGenus (blanusaEdges 7 9) blanusaOne g ↔ g = 3 ∨ g = 4 ∨ g = 5 := by
  simp only [SupportsGenus,first_supported_faces]
  constructor
  · rintro ⟨f,e,h⟩; omega
  · intro h; exact ⟨11-2*g,by omega,by omega⟩

theorem second_genus_spectrum (g : Nat) :
    SupportsGenus (blanusaEdges 2 3) blanusaTwo g ↔ g = 4 ∨ g = 5 := by
  simp only [SupportsGenus,second_supported_faces]
  constructor
  · rintro ⟨f,e,h⟩; omega
  · intro h; exact ⟨11-2*g,by omega,by omega⟩

theorem first_five_face_classification (b : Bits) :
    (∃ orbit ∈ RotationOrbits.classes, b ∈ orbit) ↔
      (trace (moves (blanusaEdges 7 9)) b).faces.length = 5 ∧
      (trace (moves (blanusaEdges 7 9)) b).Avoids blanusaOne := by
  rw [← favourable_five_iff blanusaOne_factors b,first_full_census]
  change _ ↔ b.toNat ∈ (RotationOrbits.classes.flatten.map BitVec.toNat).mergeSort
  simp only [List.mem_mergeSort,List.mem_map,List.mem_flatten]
  constructor
  · intro h; exact ⟨b,h,rfl⟩
  · rintro ⟨t,h,e⟩; exact BitVec.eq_of_toNat_eq e ▸ h

open Singular.Rotation in
theorem first_singular_table (f : Nat) (lt : f < 10) :
    firstTable.rows[f]? = some ((assignments 17).countP (atFaces (moves (blanusaEdges 7 9)) f),
      (assignments 17).countP (successAt firstIncidence _ rfl first_every_trace f)) := by
  rw [← first_full_census]
  exact singular_census_row _ _ rfl first_every_trace _ blanusaOne_factors f lt

open Singular.Rotation in
theorem second_singular_table (f : Nat) (lt : f < 10) :
    secondTable.rows[f]? = some ((assignments 17).countP (atFaces (moves (blanusaEdges 2 3)) f),
      (assignments 17).countP (successAt secondIncidence _ rfl second_every_trace f)) := by
  rw [← second_full_census]
  exact singular_census_row _ _ rfl second_every_trace _ blanusaTwo_factors f lt

open Singular.Rotation in
theorem first_singular_spectrum (g : Nat) :
    (∃ f, 2*g+f = 11 ∧ SupportsFaces firstIncidence _ rfl first_every_trace f) ↔
      g = 3 ∨ g = 4 ∨ g = 5 := by
  exact (exists_congr fun f => and_congr_right fun _ =>
    supports_faces_iff firstIncidence _ rfl first_every_trace f).trans (first_genus_spectrum g)

open Singular.Rotation in
theorem second_singular_spectrum (g : Nat) :
    (∃ f, 2*g+f = 11 ∧ SupportsFaces secondIncidence _ rfl second_every_trace f) ↔
      g = 4 ∨ g = 5 := by
  exact (exists_congr fun f => and_congr_right fun _ =>
    supports_faces_iff secondIncidence _ rfl second_every_trace f).trans (second_genus_spectrum g)

theorem first_five_face_singular_orbits (b : Bits) :
    (∃ orbit ∈ RotationOrbits.classes, b ∈ orbit) ↔
      (trace (moves (blanusaEdges 7 9)) b).faces.length = 5 ∧
      Singular.Rotation.SumFree firstIncidence _ rfl (first_every_trace b) := by
  exact (first_five_face_classification b).trans <| and_congr_right fun _ =>
    ((Singular.Rotation.sum_free_iff firstIncidence _ rfl (first_every_trace b)).trans
      (rotation_sum_free_iff _ _)).symm

open TraceGenus

theorem first_cellular_table (g : Nat) (low : 1 ≤ g) (high : g ≤ 5) :
    firstTable.rows[11-2*g]? = some
      ((assignments 17).countP (atGenus rfl first_every_trace g),
       (assignments 17).countP (goodGenus firstIncidence rfl first_every_trace g)) := by
  rw [genus_row _ _ _ (fun b => (first_count _ (first_every_trace b)).1) g (11-2*g) (by omega)]
  exact first_singular_table _ (by omega)

theorem first_cellular_spectrum (g : Nat) :
    realized firstIncidence rfl first_every_trace g ↔ g = 3 ∨ g = 4 ∨ g = 5 :=
  (genus_iff _ _ _ (fun b => (first_count _ (first_every_trace b)).1) g).trans (first_singular_spectrum g)

theorem first_all_turns (t : Turn) (c : Cubic firstAt t) :
    ∃! b, (tabTurn rfl first_every_trace b = t ∨ tabTurn rfl first_every_trace b = t⁻¹) ∧
      RotationGenus.genus (tabTurn rfl first_every_trace b) = RotationGenus.genus t := by
  obtain ⟨b,h,u⟩ := first_exhaust first_every_trace t c
  refine ⟨b,⟨h,?_⟩,fun x hx => u x hx.1⟩
  rcases h with h|h
  · rw [h]
  rw [h,genus_inverse first_frame c]

theorem second_cellular_table (g : Nat) (low : 1 ≤ g) (high : g ≤ 5) :
    secondTable.rows[11-2*g]? = some
      ((assignments 17).countP (atGenus rfl second_every_trace g),
       (assignments 17).countP (goodGenus secondIncidence rfl second_every_trace g)) := by
  rw [genus_row _ _ _ (fun b => (second_count _ (second_every_trace b)).1) g (11-2*g) (by omega)]
  exact second_singular_table _ (by omega)

theorem second_cellular_spectrum (g : Nat) :
    realized secondIncidence rfl second_every_trace g ↔ g = 4 ∨ g = 5 :=
  (genus_iff _ _ _ (fun b => (second_count _ (second_every_trace b)).1) g).trans (second_singular_spectrum g)

theorem second_all_turns (t : Turn) (c : Cubic secondAt t) :
    ∃! b, (tabTurn rfl second_every_trace b = t ∨ tabTurn rfl second_every_trace b = t⁻¹) ∧
      RotationGenus.genus (tabTurn rfl second_every_trace b) = RotationGenus.genus t := by
  obtain ⟨b,h,u⟩ := second_exhaust second_every_trace t c
  refine ⟨b,⟨h,?_⟩,fun x hx => u x hx.1⟩
  rcases h with h|h
  · rw [h]
  rw [h,genus_inverse second_frame c]

theorem first_rotation_spectrum (g : Nat) :
    SupportsRotation blanusaOne firstAt g ↔ g = 3 ∨ g = 4 ∨ g = 5 :=
  (all_iff firstIncidence rfl first_every_trace first_frame first_rule
    (fun b => first_cubic _ (first_every_trace b)) g).trans (first_cellular_spectrum g)

theorem second_rotation_spectrum (g : Nat) :
    SupportsRotation blanusaTwo secondAt g ↔ g = 4 ∨ g = 5 :=
  (all_iff secondIncidence rfl second_every_trace second_frame second_rule
    (fun b => second_cubic _ (second_every_trace b)) g).trans (second_cellular_spectrum g)

theorem first_polygon_spectrum (g : Nat) :
    PolygonGenus.SupportsPolygon firstIncidence g ↔ g = 3 ∨ g = 4 ∨ g = 5 :=
  (PolygonGenus.first_correspondence g).trans (first_rotation_spectrum g)

theorem second_polygon_spectrum (g : Nat) :
    PolygonGenus.SupportsPolygon secondIncidence g ↔ g = 4 ∨ g = 5 :=
  (PolygonGenus.second_correspondence g).trans (second_rotation_spectrum g)

#print axioms first_polygon_spectrum
#print axioms second_polygon_spectrum
#print axioms first_rotation_spectrum
#print axioms second_rotation_spectrum

#print axioms first_cellular_table
#print axioms first_cellular_spectrum
#print axioms first_all_turns
#print axioms second_cellular_table
#print axioms second_cellular_spectrum
#print axioms second_all_turns
#print axioms first_full_census
#print axioms second_full_census
#print axioms first_genus_spectrum
#print axioms second_genus_spectrum
#print axioms first_five_face_classification
#print axioms first_singular_table
#print axioms second_singular_table
#print axioms first_singular_spectrum
#print axioms second_singular_spectrum
#print axioms first_five_face_singular_orbits

open Lean Elab Command in
run_cmd do
  let basic := #[`propext, `Classical.choice, `Quot.sound]
  let groups := #[
    (``first_full_census, #[``first_singular_table, ``first_singular_spectrum, ``first_five_face_singular_orbits,
      ``first_cellular_table, ``first_cellular_spectrum, ``first_all_turns, ``first_rotation_spectrum, ``first_polygon_spectrum]),
    (``second_full_census, #[``second_singular_table, ``second_singular_spectrum,
      ``second_cellular_table, ``second_cellular_spectrum, ``second_all_turns, ``second_rotation_spectrum, ``second_polygon_spectrum])]
  for (base, results) in groups do
    let extra := (← collectAxioms base).filter (fun a => !basic.contains a)
    unless extra.size == 1 && extra[0]!.getPrefix == (base ++ `_native.native_decide) do
      throwError "Unexpected axioms in {base}: {extra}"
    for result in results do
      let actual := (← collectAxioms result).filter (fun a => !basic.contains a)
      unless actual == extra do throwError "Unexpected axioms in {result}: {actual}"
  logInfo "Both singular rotation tables and spectra use precisely their own graph's native census axiom."

end HomologicalSnark.RotationCounts
