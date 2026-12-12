-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import Z4

-- Z4/Circuit.lean
#print axioms Circuit.conj0
#print axioms Circuit.conj1
#print axioms Circuit.conj2
#print axioms Circuit.conj3
#print axioms Circuit.conj4
#print axioms Circuit.conj5
#print axioms Circuit.conj6
#print axioms Circuit.disj0
#print axioms Circuit.disj1
#print axioms Circuit.disj2
#print axioms Circuit.disj3
#print axioms Circuit.disj4
#print axioms Circuit.disj5
#print axioms Circuit.disj6
#print axioms Circuit.equiv0
#print axioms Circuit.equiv1
#print axioms Circuit.equiv2
#print axioms Circuit.equiv3
#print axioms Circuit.equiv4
#print axioms Circuit.equiv5
#print axioms Circuit.equiv6
#print axioms Circuit.equiv7
#print axioms Circuit.equiv8
#print axioms Circuit.equiv9
#print axioms Circuit.equiv10
#print axioms Circuit.equiv11
#print axioms Circuit.arrow0
#print axioms Circuit.arrow1
#print axioms Circuit.arrow2
#print axioms Circuit.arrow3
#print axioms Circuit.arrow4
#print axioms Circuit.arrow5
#print axioms Circuit.arrow6
#print axioms Circuit.neg0
#print axioms Circuit.neg1
#print axioms Circuit.neg2
#print axioms Circuit.neg3
#print axioms Circuit.both0
#print axioms Circuit.both1
#print axioms Circuit.both2
#print axioms Circuit.both3
#print axioms Circuit.both4
#print axioms Circuit.both5
#print axioms Circuit.both6
#print axioms Circuit.both7
#print axioms Circuit.both8
#print axioms Circuit.both9
#print axioms Circuit.both10
#print axioms Circuit.both11
#print axioms Circuit.zero0
#print axioms Circuit.zero1
#print axioms Circuit.zero2
#print axioms Circuit.zero3
#print axioms Circuit.clash
#print axioms Circuit.branch

-- Z4/Components.lean
#print axioms Cyclic.shiftSum
#print axioms Cyclic.shiftBound
#print axioms Cyclic.oddLift
#print axioms Cyclic.liftZero
#print axioms Cyclic.components
#print axioms Cyclic.downward
#print axioms Cyclic.connectivity

-- Z4/Core.lean
#print axioms Cyclic.cost_mono
#print axioms Cyclic.cost_zero
#print axioms Cyclic.path_of_cost
#print axioms Cyclic.Path.ends
#print axioms Cyclic.Path.preserve

-- Z4/Cut.lean
#print axioms Tube.adder
#print axioms Tube.bits
#print axioms Tube.fourBelts

-- Z4/CutFlow.lean
#print axioms Tube.capFlux
#print axioms Tube.vertFlux
#print axioms Tube.bandFlux
#print axioms Tube.cutZero
#print axioms Tube.align
#print axioms Tube.obstruction

-- Z4/Cylinder.lean
#print axioms Tube.laneFacts
#print axioms Tube.twice
#print axioms Tube.getPack
#print axioms Tube.packOK
#print axioms Tube.packed
#print axioms Tube.edgeFacts
#print axioms Tube.symmetry
#print axioms Tube.vertical
#print axioms Tube.pent
#print axioms Tube.belt

-- Z4/Edges.lean
#print axioms Cyclic.edgeCount
#print axioms Cyclic.edgeRecurrence

-- Z4/Family.lean
#print axioms Cyclic.boxAll
#print axioms Cyclic.uniqueFour
#print axioms Cyclic.fourFlows
#print axioms Cyclic.fromSeed
#print axioms Cyclic.fourBalanced
#print axioms Cyclic.nextBalanced
#print axioms Cyclic.thresholds
#print axioms Cyclic.iterBalanced
#print axioms Cyclic.family

-- Z4/Flow.lean
#print axioms Cyclic.decompose
#print axioms Cyclic.zstar
#print axioms Cyclic.zpair
#print axioms Cyclic.branched
#print axioms Cyclic.reprRange
#print axioms Cyclic.genuine
#print axioms Cyclic.encodeInt
#print axioms Cyclic.matching
#print axioms Cyclic.project
#print axioms Cyclic.sameRaw
#print axioms Cyclic.fiberLocal
#print axioms Cyclic.projectPath
#print axioms Cyclic.inFiber

-- Z4/Incidence.lean
#print axioms Tube.ix_eq
#print axioms Tube.joinIff
#print axioms Tube.readLegal
#print axioms Tube.ofRead
#print axioms Tube.readWrite
#print axioms Tube.writeValid

-- Z4/Klein.lean
#print axioms Cyclic.kleinBasis
#print axioms Cyclic.solid
#print axioms Cyclic.triangleK
#print axioms Cyclic.uniqueTri
#print axioms Cyclic.kleinZero
#print axioms Cyclic.compatibleUnique
#print axioms Cyclic.allBudgets

-- Z4/Layout.lean
#print axioms Tube.mark
#print axioms Tube.rightOK
#print axioms Tube.initial
#print axioms Tube.regular
#print axioms Tube.exceptional
#print axioms Tube.template
#print axioms Tube.period
#print axioms Tube.terminal
#print axioms Tube.ends
#print axioms Tube.witness

-- Z4/Lift.lean
#print axioms Cyclic.assignGood
#print axioms Cyclic.unit_flip
#print axioms Cyclic.small
#print axioms Cyclic.anotherGood
#print axioms Cyclic.complement
#print axioms Cyclic.lifts
#print axioms Cyclic.common
#print axioms Cyclic.bridge
#print axioms Cyclic.sameMatch

-- Z4/Orientation.lean
#print axioms Cyclic.thirdFacts
#print axioms Cyclic.orient

-- Z4/Parity.lean
#print axioms Cyclic.paired
#print axioms Cyclic.starRules
#print axioms Cyclic.localParity
#print axioms Cyclic.evenCost
#print axioms Cyclic.large
#print axioms Cyclic.tubeLower

-- Z4/Precision.lean
#print axioms Cyclic.kleinXor
#print axioms Cyclic.kleinInj
#print axioms Cyclic.intInj
#print axioms Cyclic.walkWithin
#print axioms Cyclic.fibre
#print axioms Cyclic.commonZero

-- Z4/Rows.lean

-- Z4/Shaft.lean
#print axioms Tube.lock

-- Z4/Switch.lean
#print axioms Cyclic.flipStar
#print axioms Cyclic.flipEdge
#print axioms Cyclic.switchRule
#print axioms Cyclic.uniform
#print axioms Cyclic.markPair
#print axioms Cyclic.cubeEscape

-- Z4/Triangle.lean
#print axioms Cyclic.outside
#print axioms Cyclic.inside
#print axioms Cyclic.localZ
#print axioms Cyclic.expand
#print axioms Cyclic.descend
#print axioms Cyclic.up_injective
#print axioms Cyclic.sumCost
#print axioms Cyclic.overPorts
#print axioms Cyclic.localCount_rule
#print axioms Cyclic.recurrence
#print axioms Cyclic.crossRecurrence

-- Z4/Tube.lean
#print axioms Tube.rotated
#print axioms Tube.nearCut
#print axioms Tube.installed
#print axioms Tube.trapped
#print axioms Tube.tube
#print axioms Tube.order

-- Z4/Valve.lean
#print axioms Tube.top
#print axioms Tube.bottom
#print axioms Tube.straight
#print axioms Tube.special
