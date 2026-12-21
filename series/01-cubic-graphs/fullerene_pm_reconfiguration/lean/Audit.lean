-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import Fullerene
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
    if (`Fullerene).isPrefixOf modName then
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
  unless modules == 26 && proofs > 0 do throwError "Unexpected project module or theorem count."
  logInfo m!"Checked {modules} modules, {total} declarations, {proofs} theorems. Axioms used {used}."


#print axioms Fullerene.perfect_iff
#print axioms Fullerene.cycle_connected
#print axioms Fullerene.single_iff
#print axioms Fullerene.global_theorem
#print axioms Fullerene.sector_theorem
#print axioms Fullerene.threshold_unique
#print axioms Fullerene.zero_iff
#print axioms Fullerene.crossing_theorem
#print axioms Fullerene.pair_bridge
#print axioms Fullerene.disjoint
#print axioms Fullerene.Pref.flux
#print axioms Fullerene.Belt.balance
#print axioms Fullerene.Belt.cap_parity
#print axioms Fullerene.Belt.barrier
#print axioms Fullerene.Example.counterexample
#print axioms Fullerene.Example.simple
#print axioms Fullerene.Example.connected
#print axioms Fullerene.Example.incidence
#print axioms Fullerene.Example.exhaustive
#print axioms Fullerene.Example.changed_ring
#print axioms Fullerene.Count.distinct
#print axioms Fullerene.Count.quotient
#print axioms Fullerene.Count.closed_count
#print axioms Fullerene.Count.five4
#print axioms Fullerene.Count.six6
#print axioms Fullerene.Count.count62
#print axioms Fullerene.Count.count64
#print axioms Fullerene.Count.sat
#print axioms Fullerene.extend
#print axioms Fullerene.base52
#print axioms Fullerene.base54
#print axioms Fullerene.base62
#print axioms Fullerene.base64
#print axioms Fullerene.barrier52
#print axioms Fullerene.barrier62
#print axioms Fullerene.barrier64
#print axioms Fullerene.histogram24
#print axioms Fullerene.exceptional_lower
#print axioms Fullerene.detour24
#print axioms Fullerene.tables
#print axioms Fullerene.ratio
#print axioms Fullerene.Belt.first_crossing
#print axioms Fullerene.Belt.cap_distance
#print axioms Fullerene.Belt.full_distance
#print axioms Fullerene.Sign.classify
#print axioms Fullerene.Sign.onset
#print axioms Fullerene.Sign.bridge
#print axioms Fullerene.Sign.case52
#print axioms Fullerene.Sign.case62
#print axioms Fullerene.Sign.case64
#print axioms Fullerene.Sign.refined_tables
