# Formal proof map

Gemini 4 Neon, GPT 6.3 Astra and Igniz  
Proof completed December 12, 2026

Use [the final paper](../z4_flow_reconfig.pdf) with this directory. All 14 numbered results are checked. Citations to earlier papers and the empirical measurements in Section 5 are separate from this development.

## Reproduce

With Git and elan installed, run in this directory. The first build needs the pinned toolchain and the Git dependencies in [the manifest](lake-manifest.json). The optional cache command downloads compiled Mathlib dependencies to shorten the build.

```sh
lake exe cache get Mathlib.Data.Fintype.Prod Mathlib.Data.Fintype.Card Mathlib.Algebra.BigOperators.Group.Finset.Basic Mathlib.Tactic.FinCases
lake build
lake env lean Audit.lean
lake env sh replay.sh
```

The reviewed build used Lean 4.36.0 and Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Lake may suggest module syntax for the four Mathlib imports in Core. The [entry point](Z4.lean) imports all 22 proof modules. [Audit.lean](Audit.lean) reports the transitive axioms of all 184 public theorems, including the propositional rules in Circuit. Of those, 21 require no axioms. The others use subsets of `propext`, `Classical.choice` and `Quot.sound`. The private orbit lemma is covered through `orient` and module replay. [Replay.lean](Replay.lean) calls the pinned distribution's LeanChecker on each local module against its imports. Expect 23 replay messages including the entry point. Imported libraries are the base for this replay.

The mathematical namespace is `Cyclic` unless marked `Tube`. The decision procedure in [Circuit](Z4/Circuit.lean) builds ordinary proof terms by propagation and cases. It can fail to find a proof. It cannot introduce a trusted truth value. The kernel checks the result, including the clauses connecting Boolean equality and propositional equivalence. No external SAT result, native decision axiom, enumeration file or programme output is an assumption.

## Results and hypotheses

| Paper | Main declarations and interpretation |
|---|---|
| Lemma 1 | [Core](Z4/Core.lean) `Single`, `Path`, `path_of_cost`. [Precision](Z4/Precision.lean) `Within`, `walkWithin` with pointwise predicate. [Parity](Z4/Parity.lean) `starRules`, `localParity`, `paired`, `evenCost`, `large`. |
| Lemma 2 | [Flow](Z4/Flow.lean) `decompose`, `zstar`, `zpair`, `matching`, `branched`. [Precision](Z4/Precision.lean) `kleinXor`, `kleinInj`. |
| Lemma 3 | [Switch](Z4/Switch.lean) `flipStar`, `flipEdge`, `switchRule`, `markPair`, `uniform`. A mark is a retained port or no change. Odd type selects the matching port. The statement uses selected incidences directly. |
| Example 4 | [Switch](Z4/Switch.lean) `cubeEscape` uses three bit coordinates and gives a zero-budget path. |
| Lemma 5 | [Flow](Z4/Flow.lean) `encodeInt`, `genuine`, `project`, `sameRaw`, `projectPath`, `fiberLocal`, `inFiber`. [Precision](Z4/Precision.lean) `intInj`, `fibre` with the projection fixed throughout. |
| Theorem 6 | [Orientation](Z4/Orientation.lean) `orient`. [Lift](Z4/Lift.lean) `complement`, `small`, `lifts`, `common`. Both witnesses in `common` use `small` with the same orientation. |
| Theorem 7 | [Precision](Z4/Precision.lean) `commonZero`. [Components](Z4/Components.lean) `oddLift`, `liftZero`, `components`, `connectivity`, `downward`. Surjectivity and the path iff express the component bijection. `Compatible` includes disconnected low-cost pairs. |
| Corollary 8 | [Klein](Z4/Klein.lean) `solid`, `kleinZero`, `compatibleUnique`, `allBudgets`. `Unique` includes reference port labels as well as uniqueness. |
| Theorem 9 | [Triangle](Z4/Triangle.lean) `expand`, `descend`, `up_injective`, `localCount_rule`, `recurrence`. [Klein](Z4/Klein.lean) `triangleK`, `uniqueTri`. [Edges](Z4/Edges.lean) `edgeCount`, `edgeRecurrence` count the positive endpoint once. |
| Theorem 10 | [Family](Z4/Family.lean) `uniqueFour`, `fourFlows`, `fromSeed`, `fourBalanced`, `nextBalanced`, `thresholds`, `iterBalanced`, `family`. The order is in `Balanced`. `Exact` gives both directions for every natural budget. |
| Lemma 11 | [Cut](Z4/Cut.lean) `Tube.adder`, `bits`, `fourBelts`. [CutFlow](Z4/CutFlow.lean) `capFlux`, `vertFlux`, `bandFlux`, `cutZero`, `align`, `obstruction` include the offset. |
| Lemma 12 | [Layout](Z4/Layout.lean) `Tube.initial`, `regular`, `exceptional`, `period`, `terminal`, `ends`, `witness`. [Incidence](Z4/Incidence.lean) `readLegal`, `ofRead`, `readWrite`, `writeValid` connect rows to [the graph](Z4/Cylinder.lean). |
| Lemma 13 | [Rows](Z4/Rows.lean) `Tube.Start`, `Inv` encode Table 1. [Valve](Z4/Valve.lean) `top`, `straight`, `special`, `bottom`. [Shaft](Z4/Shaft.lean) `lock` and [Tube](Z4/Tube.lean) `nearCut`. |
| Theorem 14 | [Tube](Z4/Tube.lean) `Tube.order`, `rotated`, `installed`, `trapped`, `tube`. [Parity](Z4/Parity.lean) `Cyclic.tubeLower` for either rule and [Components](Z4/Components.lean) `downward` at every budget. Parameter `n` equals the paper's k minus two. |

The graph model is a fixed-point-free pairing of the three darts per vertex. No simplicity or planarity assumption is needed for the general results. The nanotube theorem uses the defined graph, without relying on a catalogue isomorphism or on a classification of planar embeddings. There is no proof here of unconditional positive-budget equality on arbitrary cubic graphs or of an upper bound of two on every nanotube.
