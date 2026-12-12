-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import SnarkCovers
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean Elab Command

-- Audit declarations by defining module, including private helpers.
set_option maxHeartbeats 0 in
run_cmd do
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let header := (← getEnv).header
  let mut used : Array Name := #[]
  let mut total : Nat := 0
  let mut proofs : Nat := 0
  let mut modules : Nat := 0
  for modName in header.moduleNames, data in header.moduleData do
    if (`SnarkCovers).isPrefixOf modName then
      modules := modules + 1
      let mut num : Nat := 0
      for ci in data.constants do
        total := total + 1
        if let .axiomInfo _ := ci then throwError "Project axiom {ci.name}"
        if let .thmInfo _ := ci then
          proofs := proofs + 1
          num := num + 1
        for ax in ← collectAxioms ci.name do
          unless allowed.contains ax do throwError "{ci.name} depends on {ax}"
          unless used.contains ax do used := used.push ax
      logInfo m!"{modName} has {num} theorem declarations."
  unless modules == 21 && proofs > 0 do throwError "Unexpected project module or theorem count."
  logInfo m!"Checked {modules} modules, {total} declarations, {proofs} theorems. Axioms used {used}."

open SnarkCovers
#print axioms Turns.four_form
#print axioms Turns.six_form
#print axioms Turns.pair_invariant
#print axioms Turns.flip_invariant
#print axioms Rails.criterion
#print axioms Four.branch_check
#print axioms Four.masks_nodup
#print axioms Four.base
#print axioms Four.lower
#print axioms Four.collapse
#print axioms Six.check_rows
#print axioms Six.collapse
#print axioms Transfer.four_spec
#print axioms Transfer.mixed_spec
#print axioms Transfer.all_spec
#print axioms Transfer.four_count
#print axioms Transfer.mixed_criterion
#print axioms Transfer.mixed_count
#print axioms Transfer.six_count
#print axioms Deficit.upper_phi
#print axioms Deficit.lower_phi
#print axioms Flower.graph_matching
#print axioms Flower.matching_card
#print axioms Flower.graph_iff
#print axioms Flower.nondisjoint
#print axioms Flower.raw_iff
#print axioms Flower.doubled_edges
#print axioms Flower.rotation_four
#print axioms Flower.rotation_six
#print axioms Flower.pair_mult
#print axioms Flower.flip_changes
#print axioms Flower.lemma21_four
#print axioms Flower.lemma21_six
#print axioms Flower.example5
#print axioms Flower.closure
#print axioms Flower.contact
#print axioms Flower.theorem31
#print axioms Flower.fixed_direction
#print axioms Flower.fibre_words
#print axioms Flower.many
#print axioms Flower.theorem32_sharp
#print axioms Flower.union_components
#print axioms Flower.fibre_components
#print axioms Flower.pair_components
#print axioms Flower.distinct
#print axioms Flower.unlabel
#print axioms Flower.theorem41
#print axioms Flower.sixClosed
#print axioms Flower.six_possible
#print axioms Flower.six_word_formula
#print axioms Flower.theorem42_total
#print axioms Flower.six_components
#print axioms Flower.singleton_frozen
#print axioms Flower.vertex_degree
#print axioms Flower.difference_degree
#print axioms Flower.twice_unique
#print axioms Flower.raw31
#print axioms Flower.rawSix_iff
#print axioms Flower.raw42
#print axioms Flower.raw42_criterion
#print axioms Flower.flower_totals
#print axioms Flower.slot_incident
#print axioms Flower.slots_exhaust
#print axioms Flower.slots_injective
#print axioms Flower.slot_value
#print axioms Flower.physical_iff
#print axioms Flower.physical_cycle
#print axioms Flower.used_cut
#print axioms Flower.cut_used
#print axioms Flower.cut_perfect
#print axioms Flower.physical_family
#print axioms Flower.physical_pair
#print axioms Completion.opposite
#print axioms Completion.undo
#print axioms Completion.orient
#print axioms Completion.exactly_one
#print axioms Completion.local_splice
#print axioms Completion.preserves
#print axioms Completion.splice_flip
#print axioms Completion.decreases
#print axioms Completion.to_target
#print axioms Completion.same_component
#print axioms Completion.path
#print axioms Completion.reductions
#print axioms Completion.fifth_iff
#print axioms Completion.fifth_path
#print axioms Flower.label_rule
#print axioms Flower.split_codes
#print axioms Flower.series_four
#print axioms Flower.series_mixed
#print axioms Flower.sharp_five
#print axioms Flower.max_missing_five
#print axioms Flower.all_directions
#print axioms Flower.word_census
#print axioms Census.consistency
#print axioms Census.table_numbers
#print axioms Flower.contact_closes
#print axioms Flower.normalization
