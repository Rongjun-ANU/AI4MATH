-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC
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
    if (`FiveCDC).isPrefixOf modName then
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
  unless modules == 113 && proofs > 0 do throwError "Unexpected project module or theorem count."
  logInfo m!"Checked {modules} modules, {total} declarations, {proofs} theorems. Axioms used {used}."

open FiveCDC
#print axioms local_link
#print axioms flow_step
#print axioms no_four_iff
#print axioms Graph.four_tait
#print axioms Graph.euler_formula
#print axioms Graph.component_iff
#print axioms Graph.theorem21a
#print axioms Graph.theorem21b
#print axioms simple
#print axioms connected_iff
#print axioms Move.trivial_iff
#print axioms P.exhaustive
#print axioms P.noFour
#print axioms P.theorem31
#print axioms P.simple_edges
#print axioms P.subdivision
#print axioms P.ordered
#print axioms P.raw_count
#print axioms P.signatures
#print axioms P.coherent_iff
#print axioms P.switches_change_coherence
#print axioms P.systems
#print axioms P.face_counts
#print axioms P.eight_cycle
#print axioms P.joint
#print axioms P.shared
#print axioms P.degree_check
#print axioms P.automorphism_count
#print axioms P.equiv_mul
#print axioms P.all_words
#print axioms P.edges_act
#print axioms P.parity_unique
#print axioms P.pentagon_action
#print axioms P.euler
#print axioms Graph.theorem41
#print axioms Graph.triangle_face
#print axioms split_size
#print axioms frequency_step
#print axioms Graph.petersen_family
#print axioms J.twelve
#print axioms J.four_isolated
#print axioms flower_arithmetic
#print axioms next_flower
#print axioms flower_euler
#print axioms Census.totals
#print axioms Census.order_twenty
#print axioms Graph.exact_cover
#print axioms Graph.no_repeats
#print axioms Graph.total_length
#print axioms J.cubic

#print axioms Graph.face_links
#print axioms Graph.matching_criterion
#print axioms Parallel.upper
#print axioms Parallel.Checked.equiv
#print axioms Parallel.Processed.criterion
#print axioms Parallel.partition
#print axioms Parallel.big_edges
#print axioms Parallel.small_edges
#print axioms Q.regression
#print axioms Bipartite.two_empty
#print axioms Bipartite.empty_count
#print axioms Bipartite.all_frozen
#print axioms Construction.petersen
#print axioms Construction.expansions
#print axioms Construction.blanusa
#print axioms Construction.twenty
#print axioms P.nonorientable
#print axioms J.nonorientable
#print axioms J.all_isolated
#print axioms J.isolated_orbit
#print axioms J.orbit_size
#print axioms B1.satellite
#print axioms B1.classification
#print axioms S5.odd_kappa
#print axioms blanusa_distinct
#print axioms twenty_pairwise
#print axioms K4.verifiedRow
#print axioms Prism.verifiedRow
#print axioms Bipartite.verifiedRow
#print axioms Q.verifiedRow
#print axioms Outer.verifiedRow
#print axioms FirstCut.verifiedRow
#print axioms NextCut.verifiedRow
#print axioms B1.verifiedRow
#print axioms B2.verifiedRow
#print axioms J.verifiedRow
#print axioms S1.verifiedRow
#print axioms S2.verifiedRow
#print axioms S3.verifiedRow
#print axioms S4.verifiedRow
#print axioms S5.verifiedRow
#print axioms B1.snark
#print axioms B1.matchings
#print axioms B1.odd_cycle
#print axioms B1.allAutos
#print axioms B2.snark
#print axioms B2.matchings
#print axioms B2.odd_cycle
#print axioms B2.allAutos
#print axioms J.snark
#print axioms J.matchings
#print axioms J.odd_cycle
#print axioms J.allAutos
#print axioms S1.snark
#print axioms S1.matchings
#print axioms S1.odd_cycle
#print axioms S1.allAutos
#print axioms S2.snark
#print axioms S2.matchings
#print axioms S2.odd_cycle
#print axioms S2.allAutos
#print axioms S3.snark
#print axioms S3.matchings
#print axioms S3.odd_cycle
#print axioms S3.allAutos
#print axioms S4.snark
#print axioms S4.matchings
#print axioms S4.odd_cycle
#print axioms S4.allAutos
#print axioms S5.snark
#print axioms S5.matchings
#print axioms S5.odd_cycle
#print axioms S5.allAutos
