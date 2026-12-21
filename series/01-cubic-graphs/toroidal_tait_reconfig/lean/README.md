# Lean formalization of toroidal Tait reconfiguration

Gemini 4 Neon, GPT 6.2 Astra and Igniz

The library accompanies *Unbounded Branching Complexity of Tait-Coloring Reconfiguration on Toroidal Fullerenes*. It uses Lean 4.36.0 and mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The main entry point gathers the original honeycomb signature, disk faces, marked theta covering and the bounds on canonical escape. [Manuscript](../toroidal_tait_reconfiguration.tex) · [Entry point](Toroidal.lean)

## Reproducing the proof checks

From this directory run the following commands. On a fresh checkout, `lake exe cache get` first downloads the mathlib build cache for the pinned revision. [Dependency manifest](lake-manifest.json)

```sh
LEAN_NUM_THREADS=2 lake build
LEAN_NUM_THREADS=1 lake env lean Audit.lean
LEAN_NUM_THREADS=1 lake env lean --run Replay.lean
```

The axiom audit traverses every public project theorem. The kernel replay loads the pinned external libraries, starts with an environment free of project declarations, and rechecks every logical declaration reachable from `Toroidal`. It accounts separately for five executable compiler helpers. The release checks covered 871 public theorems and 4,314 logical declarations in 112 modules. The audit reported only `propext`, `Classical.choice`, and `Quot.sound`. [Axiom audit](Audit.lean) · [Kernel replay](Replay.lean)

## Theorem index

| Manuscript result | Main Lean declarations | Scope |
|---|---|---|
| Lemma 2.1, automatic singleton | [Singleton](Toroidal/Singleton.lean) | `bicolored_connected`, `singleton_class`, `class_has_six`, and `vertex_transitive` prove the component, its size six, and the transitivity assertion. |
| Theorem 2.2, orientable-surface invariant | [Physical honeycomb family](Toroidal/HoneycombWinding.lean), [vertex disks](Toroidal/EmbeddedStarDisks.lean), [original graph classes](Toroidal/GraphBand.lean), [surface pairing](Toroidal/SurfaceSignature.lean) | The winding formula holds throughout the honeycomb family. For an arbitrary embedding, the cup-pairing formula requires a marked two-sided collar of the whole factor and a compatible fundamental cycle. |
| Theorem 3.1, freezing and winding | [Freezing](Toroidal/Freezing.lean) | `Coloring.frozen` rules out a finite nonempty change. In every finite translation quotient, `Coloring.winding` gives a first returning alternating circuit with distinct A cells before the return and nonzero lifted displacement. |
| Theorem 3.3, disk escape | [Geometry](Toroidal/Geometry.lean), [Disk](Toroidal/Disk.lean), [DiskPaths](Toroidal/DiskPaths.lean) | The quotient charts are injective, the ports pair, the disk is the prescribed face cluster, and the coloring escapes. The count is exactly `6*b^2` branches and `9*b^2-3*b` internal edges. The three families of `b` returning strips have length `2*(a-b)+1`, and their lifts attain the graph distance upstairs. |
| Lemma 4.1, hexagonal rigidity | [Original disks](Toroidal/OriginalDisks.lean), [original face count](Toroidal/FaceClosures.lean), [boundary traces](Toroidal/RayTraceCover.lean) | Every complementary component in the original torus is an open disk. Its frontier equals the union of its six successive colored rays, including repeated boundary occurrences allowed in the torus. There are exactly as many faces as branches on either side. |
| Theorem 4.2, two-branch classification | [TwoBranch](Toroidal/TwoBranch.lean), [Classification](Toroidal/Classification.lean) | `classification` proves the equivalence between an escape threshold of two and `a=b+1`, including the construction. `off_diagonal_four` proves both inequalities in the theorem's second sentence. |
| Theorem 5.1, universal lower bound | [Lower bound](Toroidal/Main.lean), [marked covering](Toroidal/MarkedSurface.lean), [singular theta basis](Toroidal/TorusSingularBasis.lean), [marked period matrices](Toroidal/MarkedPeriodIdentity.lean) | The bound holds with coefficient $1/792$. The covering of the original torus has degree $m=n_3/2$, preserves every ray parameter, and maps each open face homeomorphically to the base face. In integral singular homology its transfer gives $LA=mI$ and $\lvert\det L\rvert=\lvert\det A\rvert=m$ in the paper's bases. |
| Corollary 5.2, diagonal growth | [Asymptotics](Toroidal/Asymptotics.lean) | On `a=b^3+1`, `sharp_diagonal` proves canonical escape is Theta of the cube root of the vertex count and that the whole-graph threshold is Omega of that quantity and tends to infinity. |
| Corollary 5.3, irrational slopes | [Growth](Toroidal/Growth.lean), [Threshold](Toroidal/Threshold.lean), [Asymptotics](Toroidal/Asymptotics.lean) | `irrational_beta` proves divergence along every sequence in the statement. `no_uniform_upper` uses consecutive Fibonacci numbers to give arbitrarily large counterexamples to every proposed constant in the uniform upper bound. |

## The arbitrary-surface statement of Theorem 2.2

Starting from a topological embedding, Lean constructs disjoint coordinate disks around vertices, three distinct first exits at each vertex, and homotopies from the three initial arcs to disjoint radial spokes with common center. [Vertex neighborhoods](Toroidal/EmbeddedStarDisks.lean)

For a finite transverse cycle, `crossing_pairing` equates the cardinality modulo two of actual hits on the second curve with the singular cup-pairing value. The pairing is characterized against all homology classes. The hypothesis on the fundamental cycle states that the sum of the collar rectangles and exterior triangles represents the specified surface class. [Crossing count](Toroidal/TransverseCount.lean) · [Original graph classes](Toroidal/GraphBand.lean) · [Cup characterization](Toroidal/CupIntersection.lean)

For general embedded graphs, `SurfaceSignature.of_bands` proves symmetry, Kempe invariance, the absolute formula and the relative sign identity given two geometric inputs. The two open Lean constructions are a two-sided collar of the whole bicolored factor whose side markings agree with the surface orientation, and exterior triangles completing its band to the surface fundamental class. The manuscript derives the disk resolution for an arbitrary embedding by relative triangulation and identifies its crossing count by surface duality. The theorem `original_honeycomb_signature` proves the winding formula for every proper coloring of every admissible $T(a,b)$ directly from the period and coloring hypotheses. [Surface theorem](Toroidal/SurfaceSignature.lean) · [Honeycomb specialization](Toroidal.lean)

## Finite results

For each of the 35 instances in Table 2, Lean checks a complete coloring, computes its cost, and excludes every smaller positive even cost using the proved period constraints. The finite exclusions cover 51,600 candidate tuples. The two ten-branch minima have both upper and lower certificates. [Coloring checker](Toroidal/CensusUpper.lean) · [Lower exclusions](Toroidal/CensusLower.lean) · [Table theorem and witnesses](Toroidal/Census.lean)

The 104 small torus presentations, six Klein-bottle controls and seven planar gluings are separate computational experiments. The restricted ladder in Remark 3.4 is conjectural. [Python verification](../verify_toroidal_all.py)

