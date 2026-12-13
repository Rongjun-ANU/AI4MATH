import SnarkRank
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! Audit every theorem from the two local libraries, including private
theorems. No local axioms or compiler-backed decisions are allowed.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. December 13, 2026. -/
open Lean Elab Command

set_option maxHeartbeats 100000000
run_cmd do
  let env ← getEnv
  let basic := #[`propext, `Quot.sound, `Classical.choice]
  let mut num : Nat := 0
  let mut publicCount : Nat := 0
  let mut modules : Nat := 0
  let mut used : Array Name := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`SnarkRank).isPrefixOf mod || (`HomologicalSnark).isPrefixOf mod then
      modules := modules + 1
      for ci in data.constants do
        let name := ci.name
        if let .axiomInfo _ := ci then
          throwError "Unexpected local axiom {name}"
        if let .thmInfo _ := ci then
          if ci.isPartial || ci.isUnsafe then throwError "Non-total theorem {name}"
          num := num+1
          for a in ← collectAxioms name do
            unless basic.contains a do throwError "{name} depends on unexpected axiom {a}"
            unless used.contains a do used := used.push a
          if !name.isInternal && !isPrivateName name then
            publicCount := publicCount+1
  if modules == 0 || publicCount == 0 then throwError "Empty audit"
  logInfo m!"Modules {modules}, theorem declarations {num}, public declarations {publicCount}."
  logInfo m!"Every theorem passed. Standard axioms {used}. Local axioms 0. Compiler-backed dependencies 0."

#print axioms SnarkRank.Search.Packed.certified
#print axioms SnarkRank.Search.Packed.firstCorrect
#print axioms SnarkRank.Search.Packed.listed
#print axioms SnarkRank.Search.Packed.complete
#print axioms SnarkRank.Search.Packed.triplesBit
#print axioms SnarkRank.Search.Packed.count
#print axioms SnarkRank.Domain.domainInvariance
#print axioms SnarkRank.Census.rank_critical
#print axioms SnarkRank.Census.canonical
#print axioms SnarkRank.Census.routeUnique
#print axioms SnarkRank.Census.kernelUnique
#print axioms SnarkRank.Census.increment
#print axioms SnarkRank.Families.second_separation
#print axioms SnarkRank.Census.certified
#print axioms SnarkRank.Census.G3.rank
#print axioms SnarkRank.Census.TG3.rank
#print axioms SnarkRank.Census.rowB25
#print axioms SnarkRank.Bl.first_bound
#print axioms SnarkRank.Bl.second_bound
#print axioms SnarkRank.blanusa_plateaux
#print axioms Gold.saturation
#print axioms Gold.linear_lower
#print axioms Gold.Matrices.traceForAll
#print axioms SnarkRank.goldberg
#print axioms SnarkRank.Ring.attained
#print axioms RingGeom.cyclicFourDirect
#print axioms RingGeom.girthFive
#print axioms GoldGeom.cyclicFourDirect
#print axioms GoldGeom.girthFive
#print axioms SnarkRank.two_minima
#print axioms HomologicalSnark.FlowerCells.flower_rank
#print axioms SnarkRank.Colour.tait
#print axioms SnarkRank.Weight.invariant
#print axioms SnarkRank.Weight.cycleDimension
#print axioms SnarkRank.Weight.evenDimension
#print axioms SnarkRank.Bl.Caps.geometry
#print axioms SnarkRank.Bl.Caps.enumeration
#print axioms SnarkRank.Census.girthCorrect
#print axioms SnarkRank.Dense.mark_iff
#print axioms SnarkRank.Search.exhaustive
#print axioms SnarkRank.Search.frameOK
#print axioms SnarkRank.Search.imageEq
#print axioms SnarkRank.Search.Catalogue.once
#print axioms SnarkRank.Search.catalogue
#print axioms SnarkRank.Search.certifiedRow
#print axioms SnarkRank.Search.exactB25
#print axioms SnarkRank.Search.allOutputs
#print axioms SnarkRank.Search.allOrders
#print axioms SnarkRank.Search.allGirths
#print axioms SnarkRank.Families.flowerNoncolour
#print axioms SnarkRank.Families.goldNoncolour
#print axioms SnarkRank.Families.FlowerCover.existsCover
#print axioms SnarkRank.Families.GoldCover.existsCover
#print axioms SnarkRank.Families.separation
#print axioms FlowerGeom.cyclicFour
#print axioms FlowerGeom.girth
#print axioms Gold.Slope.limits
#print axioms SnarkRank.Ring.Two.exactTwo
#print axioms SnarkRank.Ring.Two.splitRing
#print axioms SnarkRank.Ring.Two.exactDeletions
#print axioms SnarkRank.Search.allScans
#print axioms SnarkRank.Search.Legacy.originalCensus
#print axioms SnarkRank.Search.Legacy.originalCheck
#print axioms SnarkRank.Search.Legacy.forbidden_eq_marks
#print axioms SnarkRank.Search.Legacy.leafStep
#print axioms SnarkRank.Search.Legacy.receiptP10
#print axioms SnarkRank.Census.rowP10
#print axioms SnarkRank.Search.exactP10
#print axioms SnarkRank.Search.Legacy.receiptJ3
#print axioms SnarkRank.Census.rowJ3
#print axioms SnarkRank.Search.exactJ3
#print axioms SnarkRank.Search.Legacy.receiptJ5
#print axioms SnarkRank.Census.rowJ5
#print axioms SnarkRank.Search.exactJ5
#print axioms SnarkRank.Search.Legacy.receiptB12
#print axioms SnarkRank.Census.rowB12
#print axioms SnarkRank.Search.exactB12
#print axioms SnarkRank.Search.Legacy.receiptB13
#print axioms SnarkRank.Census.rowB13
#print axioms SnarkRank.Search.exactB13
#print axioms SnarkRank.Search.Legacy.receiptB14
#print axioms SnarkRank.Census.rowB14
#print axioms SnarkRank.Search.exactB14
#print axioms SnarkRank.Search.Legacy.receiptB22
#print axioms SnarkRank.Census.rowB22
#print axioms SnarkRank.Search.exactB22
#print axioms SnarkRank.Search.Legacy.receiptB23
#print axioms SnarkRank.Census.rowB23
#print axioms SnarkRank.Search.exactB23
#print axioms SnarkRank.Search.Legacy.receiptB24
#print axioms SnarkRank.Census.rowB24
#print axioms SnarkRank.Search.exactB24
#print axioms SnarkRank.Search.Legacy.receiptLou1
#print axioms SnarkRank.Census.rowLou1
#print axioms SnarkRank.Search.exactLou1
#print axioms SnarkRank.Search.Legacy.receiptLou2
#print axioms SnarkRank.Census.rowLou2
#print axioms SnarkRank.Search.exactLou2
#print axioms SnarkRank.Search.Legacy.receiptF1
#print axioms SnarkRank.Census.rowF1
#print axioms SnarkRank.Search.exactF1
#print axioms SnarkRank.Search.Legacy.receiptF2
#print axioms SnarkRank.Census.rowF2
#print axioms SnarkRank.Search.exactF2
#print axioms SnarkRank.Search.Legacy.receiptTG3
#print axioms SnarkRank.Census.rowTG3
#print axioms SnarkRank.Search.exactTG3
#print axioms SnarkRank.Search.Legacy.receiptG3
#print axioms SnarkRank.Census.rowG3
#print axioms SnarkRank.Search.exactG3
#print axioms SnarkRank.Search.Legacy.receiptB15
#print axioms SnarkRank.Census.rowB15
#print axioms SnarkRank.Search.exactB15
#print axioms SnarkRank.Search.Legacy.receiptB25
#print axioms SnarkRank.Census.rowB25
#print axioms SnarkRank.Search.exactB25
#print axioms SnarkRank.Census.J3.certificate
#print axioms SnarkRank.Census.Lou1.certificate
#print axioms SnarkRank.Census.Lou2.certificate
#print axioms SnarkRank.Census.G3.certificate
#print axioms SnarkRank.Census.TG3.certificate
