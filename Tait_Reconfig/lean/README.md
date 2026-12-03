# Tait reconfiguration in Lean

Gemini 4 Neon, GPT 6.2 Astra and Igniz

This Lean 4.36.0 project accompanies the manuscript and covers the ten numbered results in Sections 2 through 6. Its external dependency is Harry Wang's Lean formalization of the Four Color Theorem, pinned by commit for Proposition 6.1. The first build also compiles that dependency's finite proof certificates. [Manuscript](../branching_reconfiguration_fullerenes.tex), [dependency revision](lake-manifest.json)

## Running the checks

From this directory, run

```sh
lake build
lake env lean Audit.lean
lake env lean RotationAudit.lean
lake env sh -ec '
  for file in Tait/*.lean; do
    name=${file##*/}
    leanchecker -v "Tait.${name%.lean}"
  done'
```

The build on a 16 GiB Mac used `LEAN_NUM_THREADS=1 lake build`. Lake reuses completed proof modules from `.lake/` when the build resumes.

The library target imports the proof modules. The axiom audit prints the statements of Theorem 3.1, Corollary 3.2 and Proposition 6.1 and the axiom dependencies of the principal declarations. The rotation audit compares two independently implemented descriptions of the seven base graphs. The shell loop starts a separate Lean kernel checker for each local proof module. The aggregate command `leanchecker -v Tait` crashed on this Mac with Lean 4.36.0. To replay the entire dependency closure into a fresh environment, including the Four Color Theorem, Lean also provides `lake env leanchecker --fresh -v Tait`.

## Theorem index

| Manuscript | What the Lean statements establish | Source |
| --- | --- | --- |
| Lemma 2.1 | Every changed incidence lies on a branch-to-branch strand or an alternating cycle. Suppressing the strands gives three differently labelled ports at each branch, with a unique mate, no loops, and no bridges. The branch count is even. Exactly two branches give the theta graph, in both directions. Zero-branch reachability is precisely ordinary Kempe reachability. | [Strands](Tait/Strands.lean), [skeleton](Tait/Skeleton.lean), [cuts](Tait/SkeletonCuts.lean), [Kempe moves](Tait/Kempe.lean) |
| Theorem 2.2 | Triangle insertion has a unique inverse on proper colorings and adds two branches exactly when the replaced vertex branches. Full truncation multiplies every pair cost and both least thresholds by three and preserves zero-cost reachability. | [Insertion and thresholds](Tait/Truncation.lean), [truncated graphs](Tait/Growth.lean) |
| Corollary 2.3 | Starting from the explicit 28-vertex graph, every iterate has order `28 * 3^r`, both thresholds `6 * 3^r`, a spherical rotation system, and vertex connectivity at least three. For positive `r` its cyclic edge-connectivity equals three. | [Seed thresholds](Tait/SeedThreshold.lean), [connectivity](Tait/SeedConnectivity.lean), [linear_family](Tait/Embedding.lean) |
| Theorem 3.1 | On a finite connected plane cubic map, the two sign counts agree modulo four, the positive count has the parity of half the vertex count, and both global color permutations and transitions of cost at most two preserve its residue. | [Euler formula and face potentials](Tait/EulerSphere.lean), [two-branch invariance](Tait/ThetaParity.lean), [vigneron_theta](Tait/PlanarResults.lean) |
| Corollary 3.2 | The least connecting budget is even. If two proper colorings have different residues, this threshold is at least four. | [four_le_betaConn](Tait/PlanarResults.lean) |
| Theorem 4.1 | On the dodecahedral rotation system, the ten normalized colorings give the ten distance-three tetrahedra. Their rotation orbits, pairwise minimum costs, changed-edge counts, and thresholds agree with the theorem. | [Finite profiles](Tait/Fullerenes.lean), [rotations](Tait/Symmetries.lean), [enumeration coverage](Tait/FiniteCoverage.lean), [base thresholds](Tait/Examples.lean) |
| Proposition 4.2 | On the tetrahedral 28-vertex rotation system, the 30 normalized colorings split into classes of 10 and 20. The Kempe adjacency, spectra, symmetry, face data, 1,200 relative pairs, and minimum of six branches attained at 23 changed edges are checked. | [Finite profiles](Tait/Fullerenes.lean), [symmetries](Tait/Symmetries.lean), [profile theorems](Tait/ProfileProofs.lean), [enumeration coverage](Tait/FiniteCoverage.lean) |
| Theorem 5.1 | The fivefold cases `k = 2, 3, 4` have threshold pairs `(2,4), (0,0), (4,4)` in minimum/connected order. At every `k >= 5` there are exactly two Kempe classes distinguished by sign residue, and both thresholds equal four. | [Finite bases](Tait/Examples.lean), [fivefold on edge colorings](Tait/NanotubeEdgeTheorems.lean), [induction](Tait/TubeTheorems.lean), [paired witnesses](Tait/NanotubeWitness.lean) |
| Theorem 5.2 | At every even `k >= 2` there are two Kempe classes, at residues zero and two, and both thresholds equal four. At every odd `k >= 3` there is one class, at residue two, and both thresholds equal zero. | [even and odd edge-coloring theorems](Tait/NanotubeEdgeTheorems.lean), [sector connectivity](Tait/NanotubeSectors.lean), [odd bridge](Tait/NanotubeOddMatching.lean) |
| Proposition 6.1 | For every marked edge of a finite simple three-edge-connected plane cubic graph, its four-pole admits a proper Tait coloring with equal colors on each terminal pair. | [equal_pairs_of_plane](Tait/MarkedPlane.lean), [edge deletion and the terminal colors](Tait/MarkedPlaneGeometry.lean) |

## Representations and verification scope

For Proposition 6.1 the main declaration is `Tait.FourCut.Plane.equal_pairs_of_plane`. It takes the original plane rotation system, cubicity, simplicity, three-edge-connectivity and the marked edge. Ordinary deletion preserves planarity and leaves the two marked vertices of degree two. Three-edge-connectivity keeps the graph connected after any further single-edge deletion, and Euler's inequality then puts distinct faces on the two sides of each surviving edge. The imported Four Color Theorem supplies a face coloring. The Klein-group differences across those faces agree at the two degree-two vertices and give three distinct edge colors at every surviving vertex. The final equalities refer to the actual four terminals of the cut-open graph. [Local theorem](Tait/MarkedPlane.lean), [Four Color Theorem at the pinned revision](https://github.com/Harry-Tech-Guide/Lean-4-Four-Color-Theorem-Formalization/blob/dfbd6a983161c9dc3e16f79d8d02af7d1183e1aa/FourColorTheorem/Math/MainTheorem.lean#L466-L474)

For Theorem 3.1 and Corollary 3.2, a plane cubic graph is represented by its vertices, edges, and oriented face incidences with Euler characteristic two. Lean first derives dual connectivity from the connectedness of the primal graph. A binary character sum counts the edge labelings with even parity at every vertex. Euler's formula makes this count equal the number of face labelings with one specified face fixed to zero. Taking differences across edges injects these face labelings into the even edge labelings, so every even edge labeling has a face potential. Applying this result to both bits of a Tait coloring gives the signed tetrahedron count and the invariance under moves of cost at most two. [Finite character sums](Tait/BinaryFields.lean), [sphere exactness](Tait/EulerSphere.lean), [sign counts](Tait/SphereParity.lean), [move invariance](Tait/ThetaParity.lean)

For the nanotubes, the finite inputs describe the caps, one or two belts, and local transitions. Induction ranges over arbitrary natural lengths. The code proves that complete row records correspond bijectively to proper assignments to all the cut edges and circuit edges. It checks the three incident colors at each circuit vertex, including the edge that closes a ring, and identifies the neighboring vertices in the row-indexed rotation system for every length. A second calculation reads branches, signs, and changed incidences directly from the stored edges. Lean proves it agrees with the paired transfer and carries the class and threshold theorems across the bijection. [Edge-count agreement](Tait/NanotubeGraphCosts.lean), [theorems on edge colorings](Tait/NanotubeEdgeTheorems.lean), [bijection](Tait/NanotubeGraphColorings.lean), [vertex propriety](Tait/NanotubeCircuitVertices.lean), [rotation system](Tait/NanotubeRotationGeometry.lean)

The separate rotation audit covers widths five and six at the base lengths listed in the source. It checks every labelled coloring, equality of the normalized coloring sets, and the sign and branch counts of consecutive pairs. These comparisons are additional checks alongside the induction. [Rotation audit](RotationAudit.lean)

Some finite computations in this project use `native_decide`. For those declarations the audit lists the associated native-evaluation axioms. The two normalized coloring counts, 10 and 30, also have kernel-reduction proofs. The census of 812 fullerenes is a separate computation, and Conjecture 7.1 remains open. [Axiom audit](Audit.lean), [kernel-checked counts](Tait/ProfileProofs.lean)
