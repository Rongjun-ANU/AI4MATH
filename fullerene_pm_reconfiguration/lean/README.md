# Lean proofs of the fullerene nanotube thresholds

**Gemini 4 Neon, GPT 6.3 Astra and Igniz**  
Proof completed December 12, 2026.

Read the [paper](../fullerene_pm_reconfiguration.pdf) alongside [Graph.lean](Fullerene/Graph.lean) and the [library entry point](Fullerene.lean). All 17 numbered results have Lean proofs. The two main theorems quantify over every integer $k \ge 2$ in the two stated families.

## Reproduction

Use the toolchain in [lean-toolchain](lean-toolchain), Lean 4.36.0. The [Lake manifest](lake-manifest.json) has no package dependencies. An installed copy of the pinned toolchain supplies the standard library and LeanChecker. With elan available, run these commands from this directory.

```sh
export LEAN_NUM_THREADS=3
lake build
lake env lean Audit.lean
lake env sh replay.sh
```

The clean build has 54 jobs. [Audit.lean](Audit.lean) visits every declaration defined by the 26 library modules, including private helpers. It rejects project axioms and transitive dependencies outside `propext`, `Classical.choice` and `Quot.sound`. The release audit visited 1,176 declarations including 725 theorem declarations. These totals include compiler-generated declarations. The final lines print the dependencies of individual results. The [replay driver](replay.sh) runs [Replay.lean](Replay.lean) in a separate process for each library module. LeanChecker replays each module against its compiled imports. Expect the last line `Replayed 26 modules.` The audit and replay scripts adapt the approach used in AI4MATH's flower-snark cover project. The checker is part of Lean.

Three source files contain deterministic certificate data. The proofs check the data by kernel reduction with `decide +kernel`. There are no project postulates, unfinished proof terms, native decision oracles, or calls to external solvers in the proof library. Regenerating these files is optional. With Python 3.10 or later, compare them without disturbing the built sources.

```sh
here=$(pwd)
work=$(mktemp -d)
mkdir "$work/Fullerene"
(cd "$work" && python3 "$here/certificates.py")
for name in Base Labels SignedTrees
do
  cmp "Fullerene/$name.lean" "$work/Fullerene/$name.lean" || exit 1
done
```

[certificates.py](certificates.py) uses breadth-first search to find parent indices and ranks, and shortest paths to find nonnegative potentials. The proofs require only verified parent edges, rank decreases and potential inequalities. The two census programs play no role in the kernel checks.

## Reading the definitions

* **Graph.** A vertex has three incident choices. The two cap incidence lists and the black and white ring incidence lists appear in [Incidence.lean](Fullerene/Incidence.lean). `Degree` asserts one selected edge at each vertex. `Perfect` imposes all these equations. A shared cut mask enforces agreement between consecutive layers. The graph is given directly by these indexed incidences. The paper uses $n=k-1$ belt rings and $k$ cuts.
* **Encoding.** A tile contains absent vertical edges in `d` and selected horizontal edges in `h`. Bit $i$ of a cap represents the edge from $i$ to $i-1$. A ring uses bits 0 through 5 for left steps and 6 through 11 for straight steps. Unused positions are zero. Lean stores the bottom cap first and the top cap last. The bottom token's vertical mask is zero. XOR of absent-edge indicators is exactly XOR of the complementary selected-edge indicators.
* **Single moves.** [Support.lean](Fullerene/Support.lean) defines a closed cut of the changed edges by requiring the same choice on incident changed edges at each vertex. A nonempty support with no nontrivial closed cut is connected. The degree-one conditions make its two changed incidences alternate at each changed vertex. `Cycle` uses this connectivity test. `Single` uses the metric interval in the entire matching space. The equivalence is proved before transferring any result to `Route`.
* **Quantifiers.** `Route` requires every visited word to satisfy `Perfect` and the same predicate. `Threshold` requires nonemptiness, connectivity at the displayed bound, its parity convention and minimality against every natural bound. `zero_iff` identifies exactly the singleton sectors. `Width` allows 5 and 6. `Admissible` lists the possible hole counts. `populated` proves this list exhaustive. Flux is $p-q$.
* **General caps.** [Belt.lean](Fullerene/Belt.lean) represents two selections on arbitrary finite lists of edges, with endpoint permutations proving coverage. It even permits more general bipartite layers. `Belt.full_distance` uses a top port, height differences bounded above by one in the direction of traversal, and a forward neighbour at every internal vertex. These are the layered incidence conditions for the full-cut distance assertion. The leaf example uses its own width-three incidence equations.

## Theorem map

All names below are relative to `Fullerene`. Dotted names include their subnamespace. A number such as 52 in a name means width five and two holes.

| Paper | Principal declarations and source |
|---|---|
| Theorem 1.1 | [Graph](Fullerene/Graph.lean) · `global_theorem`, `crossing_theorem`, `route_iff`, `transfer`. [Global](Fullerene/Global.lean) · `root_chain`, `root_all`, `global_upper`, `global_gap`, `global_exact`. |
| Theorem 1.2 | [Graph](Fullerene/Graph.lean) · `sector_theorem`, `threshold_unique`, `zero_iff`. [Global](Fullerene/Global.lean) · `populated`, `intra_exact`. [Upper](Fullerene/Upper.lean) · `limit`, `sector_upper`. [Sectors](Fullerene/Sectors.lean) · `sector_lower`, `admissible_of`. |
| Lemma 2.1 | [Edges](Fullerene/Edges.lean) · `vertex_choice`, `word_interval`, `cycle_iff`. [Support](Fullerene/Support.lean) · `lock_iff`, `closed_iff`, `cycle_connected`, `single_iff`. |
| Theorem 2.2 | [Belt](Fullerene/Belt.lean) · `Belt.balance`, `Belt.cap_parity`, `Belt.barrier`, `Belt.height_bound`, `Belt.column_route`. [Entry point](Fullerene.lean) · `Belt.first_crossing`, `Belt.cap_distance`, `Belt.full_distance`. |
| Proposition 2.3 | [Example](Fullerene/Example.lean) · `Example.masks_unique`, `Example.two`, `Example.counterexample`. [Entry point](Fullerene.lean) · `Example.simple`, `Example.connected`, `Example.incidence`, `Example.exhaustive`, `Example.changed_ring`. These check both directions of the encoding against the 18-edge list. |
| Corollary 2.4 | [Metric](Fullerene/Metric.lean) · `decompose`, `Chain.walk`. [Model](Fullerene/Model.lean) · `crossing_gap`, `induced_walk`. |
| Proposition 2.5 | [Bridges](Fullerene/Bridges.lean) · `pair_mem`, `disjoint`, `pair_bridge`. [Global](Fullerene/Global.lean) · `bridge_single`, `cross_exact`. |
| Lemma 3.1 | [Incidence](Fullerene/Incidence.lean) · `degree_bits`, `rotate_incidence`, `cap_iff`, `ring_iff`, `perfect_iff`. [Model](Fullerene/Model.lean) · `mem_words`, `Pref.flux`. [Count](Fullerene/Count.lean) · `Count.distinct`. [Edges](Fullerene/Edges.lean) · `fits_word`, `bit_sum`. |
| Proposition 3.2 | [Count](Fullerene/Count.lean) · `Count.quotient`, `Count.sat`, `Count.five4`, `Count.six6`, `Count.five2`, `Count.count62`, `Count.count64`. [Arithmetic](Fullerene/Arithmetic.lean) · `Count.conjugate`, `Count.closed_count`. The two-dimensional quotient is padded by a zero coordinate. |
| Lemma 4.1 | [Trees](Fullerene/Trees.lean) · `tree_ok`, `trees_ok`. [Base](Fullerene/Base.lean) · `base52`, `base54`, `base62`, `base64`. [Extend](Fullerene/Extend.lean) · `covers_of`, `diamond_of`, `dock_of`, instantiated by `long52`, `long54`, `long62`, `long64` in [Upper](Fullerene/Upper.lean). |
| Proposition 4.2 | [Extend](Fullerene/Extend.lean) · `Covers.more`, `normalize`, `uniform_step`, `to_root`, `extend`. |
| Lemma 4.3 | [Base](Fullerene/Base.lean) · `small52_1`, `small52_2`, `small62_1`, `small62_2`, `small62_3`, `small64_1`. [Upper](Fullerene/Upper.lean) · `singleton`, `full_prefix`, `horizontal`, `sector_joined`, `sector_upper`. |
| Lemma 5.1 | [Lower](Fullerene/Lower.lean) · `initial_lower`, `pad_mark`, `local52`, `local54`, `local62`, `local66`. |
| Proposition 5.2 | [Barrier](Fullerene/Barrier.lean) · `partial_bound`, `barrier_of`. [Labels](Fullerene/Labels.lean) · `barrier52`, `barrier62`, `barrier64`. [Lower](Fullerene/Lower.lean) · `gap_lower`, `pad_seam`, `seam_lower`. [Sectors](Fullerene/Sectors.lean) · `sharp52`, `sharp62`, `sharp64`. Both parities are also supplied by `Sign.bridge`. |
| Theorem 5.3 | [Sign](Fullerene/Sign.lean) and [SignedTrees](Fullerene/SignedTrees.lean) · `Sign.reach`, `Sign.base`, `Sign.whole_of` and their data. [Refine](Fullerene/Refine.lean) · `Sign.norm`, `Sign.step`, `Sign.root`, `Sign.long`. [Critical](Fullerene/Critical.lean) · `Sign.rigid`, `Sign.classify`. [Cases](Fullerene/Cases.lean) · `Sign.case52`, `Sign.case62`, `Sign.case64`, `Sign.refined_tables`. |
| Proposition 5.4 | [Critical](Fullerene/Critical.lean) · `Sign.out`, `Sign.single`, `Sign.onset`, `Sign.pad_same`, `Sign.bridge`, applied to the same three [cases](Fullerene/Cases.lean). |
| Lemma 6.1 | [Global](Fullerene/Global.lean) · `exceptional_mem`, `exceptional_gap`, `exceptional_lower`. [Bridges](Fullerene/Bridges.lean) · `histogram24`. |

[Fullerene.lean](Fullerene.lean) also proves the fivefold ratio by cross multiplication, verifies the numerical sizes used by the finite arguments in `tables` and proves the zero-flux detour in `detour24`. The detour uses thirteen words, including five intermediate words of flux two. These declarations cover the additional observations in Section 1.

The literature review, geometric names, external catalogue counts, independent component profiles and 52-vertex example in Section 7 are outside the formal theorem statements. The extremal and larger-width questions are open. No classification of all fullerene isomers is assumed.
