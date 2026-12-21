# Lean verification of Jflat Foam Fullerenes

Gemini 4 Neon, GPT 6.3 Astra and Igniz

The [manuscript](../jflat_foam_fullerenes.tex) proof was completed on
December 21, 2026. The Lean formalization is partial. This guide records
the hypotheses of the formal statements and the checks run that day.

[OrdinaryPairs](JFlat/OrdinaryPairs.lean) proves
`JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.marked_pairs`.
At all eight corners of the C30#2 and W4 diagrams, Lean recovers the
closed coloring sum from the support, regular locus and dots of each
registered pair. This part holds for every selection of half-space
representatives. [NerveEvaluation](JFlat/NerveEvaluation.lean)
identifies each Euler count with the alternating simplex count of
the nerve of any finite cover by compact convex sets. The dimensions,
ranks and homology below require
even two-color Euler counts and polynomiality of that sum on those
pairs. [MarkedFoams](JFlat/MarkedFoams.lean) proves the saddle
identities and checks the two W4 field matrices and an explicit
rank-19 minor. [PathResult](JFlat/PathResult.lean) treats the
incidence and weight arguments for paths of arbitrary finite length.
[ShellEvaluation](JFlat/ShellEvaluation.lean) derives the sum over
connected components from local geometric data. For a theta web,
[ThetaResult](JFlat/ThetaResult.lean) supplies all those data and
checks all six dot words. For the general geometric statement of
Proposition 5.1, [ShellReduction](JFlat/ShellReduction.lean)
constructs the sequence of embedded graphs for any completed polygon
path on a prescribed drawing. [ShellPLResult](JFlat/ShellPLResult.lean)
derives both the face disk and initial edge smoothing from explicit
PL surface hypotheses and the cyclic order of the drawing.
[VietorisTransport](JFlat/VietorisTransport.lean) proves that arbitrary
homeomorphisms preserve the Euler count of finite unions of compact
convex sets in three-space. [ShellCutFormula](JFlat/ShellCutFormula.lean)
applies this theorem to continuous isotopies. Its
[`Cut.proposition_5_1`](JFlat/ShellCutFormula.lean#L134) gives the
geometric realization and coordinate formula on the quotient by
isotopies of generic cuts, under the same PL surface hypotheses.
The [comparison](#generic-cuts-and-marked-isotopies) specifies the
product coordinates, dot motion and composition convention.

The [marked application](#ordinary-states-on-generic-cuts) uses all
incoming generic-cut classes at each of the four fixed boundaries.
[`CutTests.proposition_5_1`](JFlat/CutC30.lean#L76) identifies the
ordered C30#2 bases, Gram matrices and four strip-image matrices on
these spaces. [`CutTests.Oblique.proposition_5_4`](JFlat/CutW4.lean#L142)
excludes division of the degree-five lift by the two-point bound.
The [boundary-star proof](#agreement-on-boundary-stars-and-the-dimension-of-w4)
excludes division of the degree-one lift and yields the ordinary W4 result in
[`Oblique.theorem_5_6`](JFlat/W4Dimension.lean). In each marked example
[`Sites.composes`](JFlat/StripSquare.lean#L42) identifies the four
maps with composition by the actual strips on every incoming cut.
Both statements take cyclic
compatibility on the four prescribed lifts and the PL surface lemmas
as hypotheses. Their ordinary conclusions also require the closed
Khovanov–Robert law on the family specified below.

The [dodecahedral argument](#the-dodecahedral-dimension-and-the-comparison-maps)
covers all incoming foams under the local cutting and closing laws of
Lemma 5.7. The ordinary dimension is 58. The four map ranks on the
marked diagram give homology $(0,2,2,2)$.

The [general transfer argument](#general-transfer-in-section-5)
proves exactness at $E=1$ on the Tait colorings of a cut web. With
the homogeneous evaluation and gluing laws and saturated pairings at
all four corners, it gives the homology of the ordinary state spaces.

| Marked input | Dimensions in cyclic order | Ranks | Homology dimensions | Degrees of homogeneous homology bases |
|---|---|---|---|---|
| C30#2, edge 14 | 132, 222, 204, 114 | 78, 142, 58, 54 | 0, 2, 4, 2 | ∅ / 3, 4 / −2, −1, 0, 1 / −4, −3 |
| W4, edge $e_4$ | 178, 168, 72, 84 | 107, 60, 12, 71 | 0, 1, 0, 1 | ∅ / −4 / ∅ / 4 |
| C20, every edge | 58, 72, 48, 36 | 35, 35, 11, 23 | 0, 2, 2, 2 | ∅ / −2, 0 / −5, 4 / 0, 2 |

For C20 the last column is computed by the Python verifier at all
30 edges. Lean checks the ungraded diagram at a representative edge.
The order is $L_0,L_1,K_0,K_1$. The ranks start at the map out of
$L_0$. For W4 the ordinary pieces have dimensions 19 in degree $-1$
and zero in degree $-5$. The one-variable lattice equals the disk
sample, and $H(K_1)_0=0$. The W4 theorem also uses the finite
incidence of the singular graph of each regular representative.
The [geometric and external inputs](#ordinary-foams-on-the-marked-diagrams)
below distinguish the Lean theorem from its application to the full
ordinary foam category.

## Reproduce the checks

Use the pinned [Lean 4.36.0 toolchain](lean-toolchain) and
[Lake manifest](lake-manifest.json). The [Lake configuration](lakefile.toml)
pins mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. From this
directory, with elan and Git installed, run

```sh
lake exe cache get Mathlib.LinearAlgebra.Matrix.Rank Mathlib.LinearAlgebra.FiniteDimensional.Lemmas Mathlib.Algebra.Field.ZMod \
  Mathlib.Tactic.Linarith Mathlib.Data.Fintype.BigOperators Mathlib.Algebra.BigOperators.Fin \
  Mathlib.Topology.Algebra.Ring.Real Mathlib.Topology.Order.Compact Mathlib.Topology.Separation.Hausdorff \
  Mathlib.Topology.Order.IntermediateValue Mathlib.Topology.Connected.Basic Mathlib.Algebra.BigOperators.Ring.Finset \
  Mathlib.Topology.Homeomorph.Lemmas Mathlib.Algebra.Field.MinimalAxioms \
  Mathlib.Algebra.Module.Prod Mathlib.Algebra.Module.LinearMap.Defs \
  Mathlib.Algebra.MvPolynomial.Eval Mathlib.Tactic.FieldSimp Mathlib.Tactic.Ring \
  Mathlib.Algebra.Polynomial.Coeff Mathlib.Algebra.Polynomial.Eval.Defs \
  Mathlib.Algebra.Polynomial.Degree.Domain Mathlib.Algebra.Polynomial.Degree.SmallDegree \
  Mathlib.Algebra.Polynomial.Eval.Coeff Mathlib.LinearAlgebra.Matrix.NonsingularInverse \
  Mathlib.LinearAlgebra.Matrix.Dual Mathlib.LinearAlgebra.AffineSpace.AffineMap \
  Mathlib.Analysis.Normed.Module.FiniteDimension Mathlib.Analysis.Convex.GaugeRescale \
  Mathlib.Analysis.Normed.Module.Convex Mathlib.Algebra.BigOperators.Group.Finset.Basic \
  Mathlib.Data.Finset.Card Mathlib.Data.List.FinRange \
  Mathlib.Topology.CWComplex.Classical.Finite Mathlib.Topology.TietzeExtension
./verify.sh
```

The cache command retrieves prebuilt mathlib dependencies when needed.
The [verification script](verify.sh) checks all six data digests and runs
`lake build`. It defaults to one Lean worker to limit peak memory.
Set `LEAN_NUM_THREADS` before launching the script to override this.
The script then runs `lake env lean --run CheckAlgebra.lean`,
`lake env lean --run CheckCommon.lean`,
`lake env lean --run CheckBorder.lean`,
`lake env lean --run CheckSpatial.lean`,
`lake env lean --run CheckMarked.lean`,
`lake env lean --run CheckFinite.lean`,
`lake env lean --run CheckBlocks.lean`,
`lake env lean --run CheckOrbits.lean`,
`lake env lean Audit.lean` and `lake env lean --run Replay.lean`.
The proof library uses classic Lean
modules for single-file kernel replay. Lake advises migrating the
direct mathlib imports to the module system.

[Audit](Audit.lean) collects the transitive axiom dependencies of every
declaration in every project module, including private helpers. It rejects
unlisted axioms, including `sorryAx`, and checks a separate list of 5,183
declarations for independence from native evaluation. The names are
stored in twenty smaller arrays to avoid the code generator's recursion
limit. [Replay](Replay.lean)
reads the local compiled modules, imports the external libraries once and
submits the local declarations to Lean's kernel in dependency order.
The replay harness uses Lean's low-level environment API. It is outside
the proof library.

The standard axioms allowed are `propext`, `Classical.choice` and
`Quot.sound`. The other 45 dependencies are the compiler-generated
axioms of the following finite checks. A fresh build runs the computations.
Kernel replay accepts the results of native evaluation as assumptions.
The geometric interpretation of each encoding requires a separate proof.

The 21 December 2026 audit covered 605 modules and 21,238 declarations,
including 12,350 theorems and generated lemmas. All 5,183 named
independence checks passed. The audit printed 4,176 individual axiom
reports. The 25 [general transfer](#general-transfer-in-section-5)
modules contribute 439 theorems including generated lemmas. All 166
of their individual reports use only standard axioms. All 258 named
declarations from these modules passed the independence check.

The eight modules on [the intrinsic lattice and the two quotients](#the-intrinsic-lattice-and-the-two-quotients)
contribute 127 theorem declarations including generated lemmas.
Of their 54 individual theorem reports, 46 use only the standard axioms.
The eight remaining reports include native computations. The audit
checks 77 declarations in these modules for independence from native
evaluation, including the general determinant, grading and quotient
arguments.

The seven modules on [agreement on boundary stars](#agreement-on-boundary-stars-and-the-dimension-of-w4)
and the W4 dimension add 100 theorem declarations, including 39 named
theorems. Eighteen of the 39 use only the standard axioms. The audit
also checks 38 declarations for independence from native computation,
including the general parity argument. The step identifying open
edges on a marked drawing calls `prescription_rim`. The audit
requires the exact set of twelve native dependencies for this step
and the construction of the marked seam atlas.

The four [dodecahedral modules](#the-dodecahedral-dimension-and-the-comparison-maps)
contribute 83 theorems, including generated lemmas. Fourteen of their
18 individual reports use only the standard axioms. The finite certificate
and its applications use one native computation.

Kernel replay accepted 12,350 theorems across 604 library modules and
the entry point, relative to the imported libraries and 45 native
computations. The replayed names match the complete set of local
source modules. Each of the 1,007 local imports precedes its use in
the replay order. The [proof map](#generic-cuts-and-marked-isotopies)
specifies the geometric hypotheses. The following counts include
transitive dependencies.

| Declaration | Native computations in its dependencies |
|---|---:|
| `Transfer.four_corners`, `Transfer.Exterior.section_five` | 0 each |
| `Integral.Tests.intrinsic`, `Integral.same_lattice`, `W4Index.graded_solution`, `W4Index.kernel_radical`, `W4Index.Slice.integral_kernel` | 0 each |
| `W4Index.Slice.checked`, `W4Index.Slice.facts`, `W4Index.Slice.shift_checked` | 1 each |
| `W4Index.Stars.checked`, `W4Index.Stars.facts` | 1 each |
| `SeamAtlas.even`, `SeamAtlas.no_triple`, `Oblique.no_lift` | 0 each |
| `Seam.visible`, `SeamAtlas.ofSite` | 12 each |
| `Oblique.no_generator`, `Oblique.lattice_gap`, `Oblique.solve` | 22, 25, 28 |
| `Oblique.dimension_178`, `Oblique.theorem_5_6` | 32 each |
| `ShortFacet.reduce`, `Negative.bound`, `Dodecahedron.upper`, `Dodecahedron.lattice` | 0 each |
| `Dodecahedron.checked`, `Dodecahedron.certificate`, `Dodecahedron.dimension_58`, `Dodecahedron.theorem_5_8` | 1 each |
| `W4Index.Slice.actual`, `W4Index.Slice.notebook`, `W4Index.compare_lists` | 3 each |
| `MarkedInput.Theory.intrinsic`, `MarkedInput.Theory.disk_lists` | 22 each |
| `MarkedInput.marked_foams` | 29 |
| `Intrinsic.marked_pairs`, `Intrinsic.marked_nerve` | 28 each |
| `Sweep.Nerve.formula`, `Intrinsic.nerve_pair`, `Intrinsic.weighted_eq`, `Intrinsic.external_iff` | 0 each |
| `Intrinsic.endpoint_pairing`, `Intrinsic.endpoint_state` | 14, 16 |
| `Unbounded.path_result`, `Intrinsic.PageCount.page_euler`, `Intrinsic.raw_eq` | 0 each |
| `Shell.geometric_result`, `Shell.Theta.spatial_sum`, `PL.Exterior.Embedded.attach` | 0 each |
| `Route.geometric`, `SphereTable.selected`, `PlaneLaws.realization` | 0 each |
| `Standard.prescribed`, `Standard.polygon_paths`, `Standard.zip_paths`, `Standard.zip_circle` | 0 each |
| `PlaneDrawing.prepare_lift`, `Standard.Extension.cellular`, `Standard.Transport.invariant`, `Standard.from_plane` | 0 each |
| `Splice.plane_reductions`, `Splice.Directions.wall_charts`, `Splice.Directed.smoothing` | 0 each |
| `Slab.Scene.Foam.stack`, `Slab.Scene.comp_assoc`, `Slab.onto`, `Slab.arrowEquiv` | 0 each |
| `Slab.from_nerve`, `Slab.realization`, `Slab.arrowValue_mk` | 0 each |
| `Atlas.polygon`, `Ports.orderedEnds`, `Atlas.neighborhood`, `Atlas.realization`, `Atlas.plane` | 0 each |
| `MarkedInput.geometric_squares`, `MarkedInput.section_five_from_KR` | 28 each |
| `MarkedInput.word_blocks` | 23 |
| `MarkedInput.source_exact` with the word certificate as a premise | 22 |
| `Cellular.complex`, `Subdivision.respects`, `PLClass.sew_mk` | 13 each |
| `Mesh.independent`, `Mesh.direction_link` | 0 |
| `Vietoris.homeomorphic`, `Slab.homeoEuler`, `Cut.equal_iff`, `Cut.on_support`, `Cut.proposition_5_1` | 0 each |
| `Tables.of_check`, `CutTests.same_state`, `Restriction.equiv`, `Restriction.corner`, `Restriction.profile` | 0 each |
| `CutTests.Site.realize`, `CutTests.Site.supported`, `CutTests.Sites.bases` | 14, 16, 18 |
| `SimpleLink.sound`, `Film.fan_models`, `Triangulated.ordinaryOfLinks`, `Stage.sections`, `Stage.Alignment.count` | 0 each |
| `Stage.composed_state`, `Stage.acts`, `Sites.composes` | 16, 18, 18 |
| `CutTests.proposition_5_1`, `CutTests.Oblique.proposition_5_4` | 27, 30 |

All eight runtime programs passed in the same run on 21 December.
CheckMarked passed thirteen positive and sixteen negative tests.
CheckFinite ran twenty positive tests, twenty-two
rejections and one control that detected a false extension when the
boundary restriction was dropped. CheckBlocks ran two positive tests
and five rejections. CheckOrbits ran two positive checks and four
rejections. The regenerated stream matched the reference digest
and all 510,568 reference bits. The latest check reconfirmed its digest
and all six input digests. CheckMarked also rejected an open path as a
sheet link and a tetrahedral link as a seam link.

The general gluing theorem `Fixed.Common.closed_pair` uses only
the standard axioms. Its application `Fixed.marked_closure` uses
eight geometry checks. The half-evaluation theorem adds the
exhaustive boundary enumeration. The matched dot-product theorem
uses the eight geometry checks and the separate common parity check
for the listed colors.

| Native theorem in namespace `JFlat` | Computation |
|---|---|
| [`c30_replay`](JFlat/C30.lean) | Both specializations of the marked C30#2 complex |
| [`w4_replay`](JFlat/W4.lean) | W4 pairing blocks, map specializations, shifts and homologies |
| [`Disk.W4Index.checked`](JFlat/IndexCheck.lean) | The four raw W4 blocks at one, admissible powers, degree sums, two null columns at zero, degree $-1$ count and equality of the two numerators at index 127 |
| [`Disk.W4Index.Slice.checked`](JFlat/W4Slice.lean) | The twenty degree-one slots, degree shifts, two outgoing restrictions, four incoming columns and their reduced Gram tests |
| [`Disk.W4Index.Stars.checked`](JFlat/W4Stars.lean) | The unique eligible tester degree, dual row 127, three nonzero coordinates, an odd number of common stars and the absence of degree $-5$ among the dotted disk words. |
| [`Disk.disk_replay`](JFlat/Facets.lean) | All eight marked corners, local supports, coloring extensions and Euler data |
| [`Disk.Unbounded.Shell.Joint.Tables.replay`](JFlat/MarkedPaths.lean) | Face tables, connected splices and equality of coloring records for the eight path lists, the C30#2 edge, ports and four counts |
| [`Disk.MarkedInput.CutTests.Oblique.replay`](JFlat/CutW4Data.lean) | W4 counts, the initial smoothing flag, and absence of degree $-6$ in the selected $L_1$ and $K_1$ bases |
| [`Disk.four_replay`](JFlat/Compare.lean) | Four-element field evaluations of closed pairings, saddle images and the sampled degree-zero minor in both cases |
| [`Disk.Dart.printed_replay`](JFlat/Dart.lean) | W4 dart rotation, three printed paths, four zipped images and the independent printed minor |
| [`Disk.Exhaust.exhaust_replay`](JFlat/Exhaust.lean) | Soundness, distinctness on active edges and coverage of all Tait assignments at the eight corners |
| [`Disk.Cells.cells_replay`](JFlat/Cells.lean) | Disk pages, seams, central vertex, attaching intervals and dots on the marked paths and the three printed W4 paths |
| [`Disk.Interface.interface_replay`](JFlat/Interfaces.lean) | All pairs of exterior colorings, middle factors and distinct sources and destinations at each saddle |
| [`Disk.Parity.parity_replay`](JFlat/Parity.lean) | Disk and middle Euler parities against two-color boundary cycles, the W4 probes and the raw column correspondence |
| [`Disk.Spherical.globe_replay`](JFlat/AtlasCheck.lean) | Mesh construction, wall and panel incidences, vertex links, comparison of facet graphs and coloring records |
| [`Disk.Spherical.polygon_replay`](JFlat/PolygonCheck.lean) | Simple boundary cycles, endpoints and vertex incidences of all polygons |
| [`Disk.Spherical.charts_replay`](JFlat/ChartCheck.lean) | Disk trees covering each move and its complement, including the last cap |
| [`Disk.Spherical.Rays.fans_replay`](JFlat/FanCheck.lean) | Integer coordinates, independence and separating planes for every pair of cones |
| [`Disk.Spherical.Radial.grids_replay`](JFlat/GridCheck.lean) | Every radial triangle, wall, side, facet label and triple-line incidence |
| [`Disk.Spherical.Radial.stars_replay`](JFlat/CornerCheck.lean) | A consistent component at each smooth vertex or an incident triple side |
| [`Disk.Spherical.Fixed.fixed_replay`](JFlat/FixedCheck.lean) | Supporting planes, triangle independence and cone separation in 95 meshes sharing one drawing per corner |
| [`Disk.Spherical.Fixed.rims_replay`](JFlat/RimCheck.lean) | Labelled edges, top levels, signed cell incidences and degrees for 738 marked paths and four additional probes |
| [`Disk.Spherical.pairs_replay`](JFlat/PairCheck.lean) | A common parity vector for every half over each enumerated boundary coloring of each marked corner |
| [`Disk.Spherical.Fixed.border_replay`](JFlat/BorderCheck.lean) | Top triple sites, tagged vertices, active owners and regular edge midpoints |
| [`Disk.Spherical.Fixed.double_checked`](JFlat/WebCount.lean) | Every edge occurs twice in each of the eight marked webs |
| [`Disk.Spherical.Fixed.sampled_replay`](JFlat/FramePaths.lean) | Path membership, color tables and observed columns in 13 selected Gram blocks |
| [`Disk.Spherical.Fixed.views_replay`](JFlat/ProjectionCheck.lean) | One exterior viewpoint and rear supporting planes for every edge at each marked corner |
| [`Disk.Points.parameters`](JFlat/PointScalar.lean) | Elementary symmetric coordinates and three inverse square roots at both field points |
| [`Disk.Points.checked`](JFlat/PointCheck.lean) | Cellular columns, their degrees and field matrix products for the W4 bound |
| [`Disk.Points.Block.checked`](JFlat/WordBlock.lean) | All 139,968 entries at both points, the two spans at the first point and the specified minor of rank 19 |
| [`Disk.Spherical.Radial.VertexLink.all_stars`](JFlat/RadialCheck.lean) | Polygon corners and incident sides at every vertex of the subdivided disks |
| [`Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.all_drawings`](JFlat/MarkedTurns.lean) | Cyclic orders, incidences and exterior supporting sides in all eight views |
| [`Disk.Spherical.Fixed.Ordinary.Sewn.Film.eight_movies`](JFlat/SewnGeometry.lean) | Separating planes, component connections and product collars of eight strips |
| [`Disk.Spherical.Fixed.Ordinary.Sewn.Film.eight_links`](JFlat/SewnRealization.lean) | Local links, triple lines and signed retained-cell lists for those strips |
| [`Disk.Spherical.Fixed.Ordinary.Sewn.Film.eight_fans`](JFlat/StripLinkData.lean) | Reduction of every interior vertex link in the eight strips to the prescribed local model |
| [`Scalar64.scalar_replay`](JFlat/Scalar64.lean) | Scalar field axioms, powers of the generator, the root with code 59, single-slot scaling and powers through exponent 21 |
| [`KCert.rank_replay`](JFlat/Rank101.lean) | Column factorization and inverse minor of the characteristic-101 matrix on K3,3 |
| [`Disk.cycles_replay`](JFlat/Cycles.lean) | Homogeneous cycles and linear tests for the C30#2 and both ordinary W4 profiles |
| [`eval_replay`](JFlat/Evaluation.lean) | Finite-field tables, 15 triples and 22 evaluation matrices |
| [`surface_examples`](JFlat/Surface.lean) | The two Heawood presentations, cube, Petersen and K3,3 |
| [`k33_calculation`](JFlat/K33.lean) | Facial-zip rows, characteristic-101 elimination and reconstruction of the printed binary Gram matrix |
| [`torus_witnesses`](JFlat/Torus.lean) | Named zero-charge witnesses and exceptions through pq = 100 |
| [`kempe_census`](JFlat/Kempe.lean) | Tait enumeration and connected components under Kempe swaps |
| [`recorded_census`](JFlat/Census.lean) | Arithmetic, profile counts and joins of supplied tables |

### Rechecking the computations on a cached build

[CheckAlgebra](CheckAlgebra.lean) recomputes the field laws and both
characteristic-101 identities. It rejects a zero factor and a zero
target. [CheckCommon](CheckCommon.lean) repeats the three common-boundary
checks. It rejects absent support planes, a deleted edge tag, a lowered
top level, a missing vertex and an erased singular locus.
[CheckBorder](CheckBorder.lean) checks traces on 742 paths, including
four probe paths, the eight edge lists, all selected columns and the
eight projection tests. Its nine negative controls delete a vertex,
erase coordinates, tags or owners, raise the top level beyond the
last face, substitute an empty path, alter a column degree, place the
viewpoint inside the solid or remove the rear supporting planes.
[CheckSpatial](CheckSpatial.lean) repeats the three spatial checks
and rejects a zero ray, missing bonds and an empty incidence table.
[CheckMarked](CheckMarked.lean) repeats the two field checks and the
subdivided vertex tests. For each square it reruns the drawing,
triangle and retained-cell tests. Its negative controls use coincident
roots, a singular matrix, a dangling link, a reversed orientation, a
missing exterior side, a degenerate triangle and a duplicated triangle.
It also checks the marked reduction histories and the W4 degrees,
then rejects a missing face, an omitted terminal cap and an altered
degree at $L_1$.
[CheckBlocks](CheckBlocks.lean) reruns the two products and the
minor and checks a coordinate span. It rejects a repeated test,
an erased source column, a repeated source, a word of the wrong
degree and a proper subspace.
[CheckOrbits](CheckOrbits.lean) uses the discovery index in the Kempe
table to select each of the nine zero-deficit rotations through 36
vertices. For a directed root edge it numbers the vertices in order
of first encounter, following the input cyclic orders. It allows
both choices of root endpoint. Equal codes give an orientation-preserving
isomorphism by matching the numbered vertices. Conversely, any such
isomorphism forces the same traversal. The first edge of each class
gives the orbit representative. The test compares all 293 representatives
and both endpoints with the edge table, and rejects an omitted row.

For the 203 resolved orbits the same program checks 812 lists of
nonunit Smith pivots. A recorded pivot from degree $a$ to degree $b$
with exponent $e$ for a map of degree $s$ must satisfy $a+s=b+6e$
and $e>0$. The number of pivots must equal the drop in rank. Their
source and target degrees together must reproduce the graded homology
at each corner. The controls remove pivots, change a power and change
a degree pair while preserving the power. This executable checks
the supplied data. Computing the Smith form from the engine matrices
and proving the exhaustiveness of the input graph list remain external.

[CheckFinite](CheckFinite.lean) runs 20 positive checks.
Thirteen earlier controls cover an early cap, a rim label used as an exterior
port, a missing terminal disk, a changed C30#2 image-pairing bit, a zeroed
K3,3 column, a missing or duplicate coloring, a missing saddle match, a
zeroed saddle factor, zeroed homology tests, two exchanged cycle
degrees and a shifted boundary parity in the disk and saddle checks.
Six more tests cover a pole inside the moving disk, a duplicated
complement, a missing side, erased regular adjacencies, an orphan
sheet and the false W4 extension obtained by skipping the boundary test.
Four W4 controls alter a unit Gram entry, erase the lifted numerator,
lower the degree of column 178 early, and try negative and fractional
powers of $E$.
The program writes six JSON lines to
`.lake/build/marked.jsonl`. The lines contain the four C30#2 Gram
matrices, the four C30#2 image pairings, the four W4 unit Gram matrices,
the four W4 unit maps, the full W4 degree block and the W4 sample minor, respectively.
Each integer encodes a column with the first row in the least significant
bit. The degree block has 324 source columns and 432 tester rows.

The script checks the SHA-256 of this stream. To reproduce the
[entry-by-entry comparison](../supplement/README.md#comparing-the-lean-export),
use [compare_lean.py](../supplement/compare_lean.py) on the marked calculation.
It reads `closed_ranks.json` for C30#2,
`native_w4.json` for the W4 unit matrices and transposed minor, and
the exact polynomial routine `closed_polynomials.py` for the degree
block. All 510,568 binary entries were also compared directly during
the verification run. This comparison checks the translation between
implementations. The proof library takes no matrices from those files.

## The marked calculations

The corner order is $L_0,L_1,K_0,K_1$. Each map rank is the rank
leaving the indicated corner. The last map returns to the first corner.
The raw W4 row retains the two-dimensional radical.

| Complex | Dimensions | Map ranks | Homology dimensions |
|---|---|---|---|
| C30#2, E = 1 | 132, 222, 204, 114 | 78, 144, 60, 54 | 0, 0, 0, 0 |
| C30#2, E = 0 | 132, 222, 204, 114 | 78, 142, 58, 54 | 0, 2, 4, 2 |
| W4, E = 1 | 180, 168, 72, 84 | 108, 60, 12, 72 | 0, 0, 0, 0 |
| W4, raw reduction of M | 180, 168, 72, 84 | 107, 60, 12, 72 | 1, 1, 0, 0 |
| W4, M after radical quotient | 178, 168, 72, 84 | 107, 60, 12, 71 | 0, 1, 0, 1 |
| W4, adjoining $r_1/E$ | 180, 168, 72, 84 | 108, 60, 12, 72 | 0, 0, 0, 0 |
| W4, adjoining $r_5/E$ | 180, 168, 72, 84 | 107, 60, 12, 71 | 2, 1, 0, 1 |

The ordinary W4 complex is the row for $M$ after the radical quotient.
The degree $-1$ bound excludes the final row. Theorem 5.6 excludes
the $r_1/E$ row, including representations by sums of regular foams.

### Construction and rank proof

1. [Geometry](JFlat/Geometry.lean) contains the two rotations. C30#2
   uses zero-based edge 14, endpoints (7,8), internal label 15 and ports
   (2,14,16,17). The W4 rotation uses edge 4 of `webpaper4`, endpoints
   $(v_2,v_3)$ and ports (1,12,13,5). The code follows faces, checks the
   cyclic rim and incidences, splices half-edges and tracks detached circles.
   The chosen paths have one terminal circle. C30#2 gives 377,16,14,8 paths
   with 4968,222,204,114 words. W4 gives 294,14,8,7 paths with
   4248,168,72,84 words. Together these give 738 paths and 8,437 local moves.
2. [Field](JFlat/Field.lean) encodes the 64-element field using
   $z^6+z+1$ and computes the coloring weights. [Pairing](JFlat/Pairing.lean)
   constructs the Gram and image pairings. It evaluates at (1,59,58)
   and checks agreement at (2,48,17) for nonpositive or odd total degree.
   [Checks](JFlat/Checks.lean) checks degree support, specializes and
   tests the graded blocks. These programs compute from the marked rotations
   without importing the C++, Python or saved pairing matrices.
3. [Bits](JFlat/Bits.lean) stores one bit mask per column. Elimination
   proposes a basis $L$ of width $k$ and witnesses with $L=AP$,
   $QL=I_k$ and $LB=A$. The first two force rank at least $k$, and
   the third forces rank at most $k$. [Linear](JFlat/Linear.lean)
   proves `rank_sound` for the decoded mathlib matrix over $\mathbb F_2$.
   The correctness of the rank implication is independent of how the
   elimination code selects the witnesses.
4. [Chain](JFlat/Chain.lean) proves the implications from the four Gram
   systems $G_{j+1}d_j=P_j$ and the four zero-product checks.
   `homDim` is the dimension of the kernel modulo the incoming range
   pulled back to the kernel. `homDim_eq` proves the dimension formula
   under the zero-product hypothesis. [Results](JFlat/Results.lean)
   exposes the conditional proofs `c30_of_check`, `c30_unit_of_check`
   and `w4_of_check`, then applies them to the native checks.

### What follows from the matrices

For **Proposition 5.1**, `c30_certificate` and `c30_unit` give both numerical
rows above. [CutC30](JFlat/CutC30.lean) identifies the constant row on
the [generic-cut quotient](#ordinary-states-on-generic-cuts).
`c30_obstruction` rules out simultaneous changes of bases to any
complex of the same dimensions with equal opposite homology. It uses
a weaker relation than invertible changes of bases, namely factorizations
in both directions. A commuting isomorphism provides both factorizations.
The instanton equality used for the comparison comes from
[Kronheimer and Mrowka, diagram (21) and Lemmas 10.2 and 10.3](https://arxiv.org/pdf/1508.07207#page=28).
The obstruction concerns the four maps. It does not distinguish the
dimensions of the individual state spaces.

For **Remark 5.3 and Proposition 5.4**, `w4_certificate` includes the rank
178 of the reduced Gram matrix, the full degree block of rank 19 and
the rank-four minor on sources 40 through 43 and tests 51,52,58,59.
[Enlargement](JFlat/Enlargement.lean) checks all eight kernel and
complement rows, the prefix ranks, the reduction, and both shifts.
The degree-one lift divided by $E$ changes the complement by $q^{-5}-q$
and preserves the kernel. The comparison is with
[Boozer, Table 1 and Section 3](https://doi.org/10.1007/s00208-024-03064-8).
Lean checks the transcribed numbers. [Notebook](JFlat/Notebook.lean)
checks the input rotation and the marked edge. The comparison with the
other bases is an external calculation. The [supplement](../supplement/README.md)
identifies the marked ports, reconstructs both I–H orientations and checks
the Gram and arrow identities over the polynomial ring. On the initial
lattice, disk columns 127 and 178 correspond after reduction to I–H columns
112 and 178 in the replaced basis. The same checks apply after dividing
each matched radical lift separately by $E$. The saved notebook cells
give a numerical comparison only. Theorem 1.4 and Section 3.1 of the
published paper use the same marked edge and assignment as the
[preprint](https://arxiv.org/pdf/2304.07659). The incoming rank-four
minor rules out the loss of a degree-zero source on reduction.

[Tester](JFlat/Tester.lean) proves `arbitrary_testers`. Orthogonality to
a nondegenerate 120-space in a 180-space bounds the isotropic negative
span by 30. The original words attain 30 in the hypotheses. Equality of
their test rows at the two points and the 10-dimensional kernel inside
the 29-dimensional span give an upper bound of 19.
[Ordinary](JFlat/Ordinary.lean) proves `w4_degree`. Dual testers give an
identity matrix on $d$ basis elements. A factorization of the computed
binary block through that same $d$-space gives the reverse inequality.
That argument uses `TestData` and the factorization. The integral proof
below obtains $d=19$ directly from the ordinary generators.

The determinant valuation, multiplication on lifts, graded line and
preimage arguments are separated as `index_one`, `lift_injective`,
`radical_alternatives` and `extension_line`. Given the kernel,
one-dimensional image, graded decomposition, and degree count for the
second lift, `ordinary_alternatives` proves the two surviving possibilities.
`w4_two_cases` proves opposite-corner vanishing for both computed rows.
`ordinary_quotient` identifies the dimension after dividing by the
pairing radical with the rank of the binary Gram matrix.

### From disk paths to ordinary state spaces

**Local supports.** [Disk](JFlat/Disk.lean) checks the recorded rotation
at each step. [Supports](JFlat/Supports.lean) proves that each step uses
distinct vertex occurrences with the prescribed cyclic orders, splits off
an untouched exterior and performs the specified surgery. A zip starts an
$L_0$ path. Each accepted path has exactly one terminal disk.
`Disk.marked_assembly` proves this combinatorial construction for every
path produced at the eight corners. `Templates.collars` isolates the
geometric induction into a terminal filling and the addition of a collar.

**Local coordinates.** [Prism](JFlat/Prism.lean) treats a disk, a triod
times an interval and the product of a two-vertex tree with an interval.
It proves the boundary and contact conditions for their rectangular
pages. [Tetra](JFlat/Tetra.lean) uses barycentric coordinates for the
cone on the six edges of the tetrahedron. Its page intersections are
the radial seams or the apex. [Placement](JFlat/Placement.lean) descends
these coordinates to injective maps after identifying the seams.
`PL.marked_placement` supplies a model for each occurrence along the
marked paths. The local conventions follow
[Khovanov and Robert, Figures 18-21](https://arxiv.org/pdf/1808.09662#page=38)
and [Figure 22](https://arxiv.org/pdf/1808.09662#page=47).

**Two-color sections.** [Sections](JFlat/Sections.lean) gives explicit
parametrizations for the retained pages. For a proper triod coloring,
`Triod.colored_strip` folds a rectangle along the seam of the two
surviving pages. For any proper coloring of the six tetrahedron edges,
opposite edges have the same color. Removing one color leaves four
pages. `Tetra.colored_diamond` parametrizes them by $|x|+|y|\le 1$,
using the positive and negative parts of $x$ and $y$ as the four
weights. Both maps are injective, with the specified image and exact
wall preimage. These are coordinate statements about the local models.

[Stack](JFlat/Stack.lean) proves the point-set gluing criterion
`PL.Stack.exact_gluing`. Translate the height of piece $i$ by $i$.
If each piece lies in the unit height interval and the prescribed
joins agree exactly with the top and bottom coordinates of adjacent
pieces, then the quotient maps injectively into three-space.

### Proposition 5.1 in three-space

The pathwise entry points are
[`Disk.Spherical.marked_spatial_atlas`](JFlat/SpatialAtlas.lean) and
[`Disk.Spherical.spatial_evaluation`](JFlat/SpatialColors.lean).
Their inputs are membership in the eight marked corners and the
generated path list. The field theorem takes a characteristic-two
field with the specified primitive cube root. The same construction
is available through [`extra_placement`](JFlat/RadialPlacement.lean)
for the three printed W4 paths and the source obtained by removing
the marked zip. These four tests are separate from the marked totals.

| Boundary | Paths | Facial moves | Moves through reference exterior | Triangles and walls |
|---|---:|---:|---:|---:|
| C30#2 | 415 | 4,492 | 811 | 258,700 |
| W4 | 323 | 3,274 | 626 | 181,215 |
| Total | 738 | 7,766 | 1,437 | 439,915 |

The facial count excludes the 671 initial zips and the terminal
disks. The reference point lies in the first polygon of each path's
base mesh. Changing this convention can change the exterior count.

**Disk supports.** [Spherical](JFlat/Spherical.lean) traces the oriented
dart cycles and builds disks by merging along a proper shared path.
[Globe](JFlat/Globe.lean) uses one mesh throughout a path. Subdividing
the four stubs at a zip puts the two resolutions on that mesh.
[Rechart](JFlat/Rechart.lean) builds a complementary disk for each
horizontal patch, including the union of the two zip wings and the
last cap. The checks compare the rims in opposite directions and
account for every base polygon. `Chart.relocate` supplies a polygon
outside the patch even when the old pole lies in the patch.
[SphereAtlas](JFlat/SphereAtlas.lean) and
[MarkedAtlas](JFlat/MarkedAtlas.lean) assemble the certificates.

**Embedding.** [Rays](JFlat/Rays.lean) proposes integer vectors for
the vertices and polygon centers. Exact tests check linear independence
on each triangle and a separating plane for every ordered pair of
triangular cones. [Separation](JFlat/Separation.lean) proves injectivity
over the reals. Equality of two images forces every coefficient off
the common face to vanish. The independent rays then fix the rest.
The sum of the coefficients gives the level.
[Radial](JFlat/Radial.lean) realizes a wall between adjoining levels
as a trapezoid and a panel at a fixed level as a union of triangles.
[AffinePages](JFlat/AffinePages.lean) and [FlatCells](JFlat/FlatCells.lean)
prove the affine decompositions. The result is a compact `PL.Surface`
with a closed embedding and a `PL.Polyhedral` image.

**Facets.** [Walls](JFlat/Walls.lean) and [Polygons](JFlat/Polygons.lean)
compute the incidence lists, check each polygon boundary and test the
links at the intermediate sites. [Components](JFlat/Components.lean)
and [FacetMap](JFlat/FacetMap.lean) derive the quotient from two-page
edges without inserting the word's joins. [GridSound](JFlat/GridSound.lean)
proves that subdivision preserves the component labels both ways.
The [cell](JFlat/BlockFaces.lean) and [contact](JFlat/Blocks.lean)
lemmas recover geometric containment from nonzero coordinates and
levels. [Corners](JFlat/Corners.lean) and [StarSound](JFlat/StarSound.lean)
handle the vertices. [RegularLocus](JFlat/RegularLocus.lean) proves
that the regular set equals the carrier minus the closed triple sides.
[Segments](JFlat/Segments.lean) joins regular points to face centers.
[SpatialFacets](JFlat/SpatialFacets.lean) proves that distinct
components are separated by finite unions of closed polygons.
Together these give a bijection to actual connected components in
three-space, with smooth vertices retained.

**Evaluation.** [CellRecords](JFlat/CellRecords.lean) counts retained
vertices minus edges plus faces in the polygon complex for each
omitted color. It checks every top segment and every triple line,
including segment identifications at a zip. On the second W4 probe,
omitting the top test admits a spurious extension. The regression
test exercises this case. [SheetColors](JFlat/SheetColors.lean)
proves uniqueness and compares the results with the word records
on all 113,520 marked path and coloring pairs. The separate
[barycentric model](JFlat/RealSheets.lean) punctures the vertices.
[TopFacets](JFlat/TopFacets.lean), [FacetColors](JFlat/FacetColors.lean)
and [Registered](JFlat/Registered.lean) supply the corresponding
indices and `Roots.Incidence` records. In three-space,
`Atlas.Placed.ink_at` identifies the color at each regular point,
`colorEquiv` proves the restriction bijection, and `counts` and
`terms` recover the Euler and dot records and their indexing.
`spatial_evaluation` quantifies over arbitrary Tait assignments and
dot lists. Euler characteristics here use the verified polygon counts.

### A shared labelled boundary and gluing in three-space

[`Fixed.marked_closure`](JFlat/Glued.lean) takes two arbitrary generated
paths at the same marked corner. Their lengths and first moves can
differ. [`Fixed.marked_half_evaluation`](JFlat/HalfColors.lean)
identifies the evaluation terms with actual colorings on either
embedded half. These names are relative to `JFlat.Disk.Spherical`.

1. **One drawing per web.** [Hulls](JFlat/Hulls.lean) supplies
   candidate integer homogeneous coordinates. [Fixed](JFlat/Fixed.lean)
   clears denominators, adds four subdivision points when a zip needs
   them and cones each polygon from its center. Lean checks the
   supporting half-spaces, positive plane constants and separation of
   every pair of cones. [Gauge](JFlat/Gauge.lean) proves that a point on
   this mesh determines its real level uniquely, even across different
   subdivisions of the same web.
2. **Labelled collar.** [EdgeTrace](JFlat/EdgeTrace.lean) proves that
   splitting at a quarter point preserves the whole unoriented segment.
   [WallSection](JFlat/WallSection.lean) computes a real section of a wall.
   [`Common.edge`](JFlat/CommonBoundary.lean) proves that for every edge
   label and every $n-1<r\le n$ the corresponding top pages give exactly
   the segment scaled by $r$. Every top page has a label and every top
   record has a page.
3. **Two placements.** The finite checks give $2\le n\le64$.
   [Relevel](JFlat/Relevel.lean) and [Half](JFlat/Half.lean) send
   radius $r$ to $64-n+r$ or $64+n-r$. On either side the embedding is
   continuous and injective. The range of each page is the corresponding
   translated or reversed radial block and is polyhedral. The
   reparametrization itself can be nonlinear. The common section at
   level 64 is the only intersection. [Glued](JFlat/Glued.lean)
   embeds the quotient that identifies equal points on a labelled edge.
4. **Components and counts.** [HalfComponents](JFlat/HalfComponents.lean)
   carries the connected components of the complement of the closed
   triple sides through both embeddings. [HalfColors](JFlat/HalfColors.lean)
   gives the component at each regular point and a bijection between
   admissible colorings and term indices. [Rims](JFlat/Rims.lean)
   tabulates the owners incident at each vertex, side and page of
   the subdivision. [Cellular](JFlat/Cellular.lean) proves equality of
   the two-color Euler counts for arbitrary owner colorings by cancelling
   equal incidence sets. It also proves the word degree equals
   $2\sum d_i-2(V-E+F)-(V_s-E_s)$ for every dot list. The last two
   counts refer to the triple lines and their endpoints, following
   [Khovanov and Robert, equation (9)](https://arxiv.org/pdf/1808.09662#page=30).
   The [vertex-link proof](JFlat/RadialModel.lean) identifies the
   incident cells at the subdivided sites. Applying the topological
   Euler formula to an ordinary foam uses the identification of its
   bicolored surface with this retained cell complex.
5. **The matched sum.** [PairCheck](JFlat/PairCheck.lean) compares each
   marked half with one parity vector for its boundary coloring.
   [`Fixed.marked_dot`](JFlat/MatchedPair.lean) uses the actual
   component-coloring bijections on opposite sides. It forms all pairs
   over each listed boundary coloring, adds their Euler counts and
   concatenates the colored dot lists. All three sums of Euler counts
   are even. Applying the closed denominator formula to these records
   and summing gives the unweighted dot product of the two word vectors.
6. **Cutting a closed coloring.** [Border](JFlat/Border.lean) and
   [BorderSpec](JFlat/BorderSpec.lean) identify the boundary data at
   a seam and prove the Tait condition. [RimPoints](JFlat/RimPoints.lean)
   and [RimSeams](JFlat/RimSeams.lean) identify the shared triple
   vertices. Removing the two sets of triple lines leaves two
   relatively closed pieces that cover the regular locus.
   [ComponentCover](JFlat/ComponentCover.lean) proves a general pasting
   theorem on connected components of such a cover when both pieces
   have finitely many components. [CrossingColors](JFlat/CrossingColors.lean)
   reads colors at every regular point of a shared edge. Agreement on
   the edge labels is necessary and sufficient for the two assignments
   to paste uniquely. Legality on each piece uses the recorded seam
   incidences. [DiskRegistration](JFlat/DiskRegistration.lean) gives
   their projected neighborhoods and product collars.
7. **Multiplicity and Euler counts.** [ColorSum](JFlat/ColorSum.lean)
   reindexes all legal component colorings by the enumerated boundary
   colors. Missing extensions contribute zero. [CountLaw](JFlat/CountLaw.lean)
   proves the common web has zero two-color Euler count by double
   counting its edges. [ClosedCells](JFlat/ClosedCells.lean) subtracts
   this count and proves `marked_closed_sum`. [CutList](JFlat/CutList.lean)
   proves the stronger `Cut.split` before evaluation. The closed
   coloring list is a permutation of the list obtained by cutting
   along the shared web. These statements apply to the constructed
   pairs. The [ordinary construction](#ordinary-foams-on-the-marked-diagrams)
   below covers all collared drawings in the presentation and describes
   the remaining topological identifications.

To reproduce the candidate vertex tables, use Python 3.9 or later after
building the library. Python proposes coordinates using exact fractions.
Lean checks the committed tables directly and never calls Python.

```sh
lake env lean --run HullInput.lean | python3 -B make_hulls.py > .lake/build/Hulls.reproduced
cmp JFlat/Hulls.lean .lake/build/Hulls.reproduced
```

### From spherical paths to planar pairings

The following construction includes all four C30#2 Gram blocks and
the nine W4 blocks, including the 180-word block before quotienting.

**A ball and a collar.** [Solid](JFlat/Solid.lean) cuts the support
planes off by a sufficiently large octahedron. [Surround](JFlat/Surround.lean)
uses compactness to choose a common size. The level function agrees
with the movie height on both carriers. The radial homeomorphism
identifies the solid with a standard ball. [JointCollar](JFlat/JointCollar.lean)
identifies the entire shell between levels 63 and 65 with a product
and sends the glued carrier there to the web times that interval.
[Reflected](JFlat/Reflected.lean) exchanges the two placements by
one ambient involution fixing exactly level 64. These radial maps
are homeomorphisms. The polyhedral claim below concerns the images.

**A common planar web.** [ProjectionCheck](JFlat/ProjectionCheck.lean)
chooses an exterior point and checks both endpoints of every edge
on a rear supporting plane. [Perspective](JFlat/Perspective.lean)
divides two horizontal coordinates and one signed height by a common
positive affine denominator. On a line through the viewpoint a strict
inequality for the rear supports distinguishes the depths.
[PlanarTrace](JFlat/PlanarTrace.lean) uses one drawing per marked
corner for all paths and appends a straight product collar.
[Subdivide](JFlat/Subdivide.lean) splits closed triangles along an
affine inequality. [ProjectivePages](JFlat/ProjectivePages.lean)
rescales barycentric coordinates in both directions on each piece.
[ProjectedFlat](JFlat/ProjectedFlat.lean) applies those results to
the projected pages and to the reflected double. This construction
uses the same spherical paths for interior and exterior facial moves.

**Components after projection.** [Pressed](JFlat/Pressed.lean)
identifies the equivalence relation used in sewing before and after
projection. `Common.projectParts` matches the connected components
off the images of the triple sides. [FiberComponents](JFlat/FiberComponents.lean)
proves that a continuous surjection from a compact space to a Hausdorff
space with connected fibers induces a bijection on components over
any subset of the target. [PressCylinder](JFlat/PressCylinder.lean)
collapses the two added unit collars to one plane.
[CollaredParts](JFlat/CollaredParts.lean) proves that the entire
stack is the inverse image of the pressed double. The omitted set
includes the vertical intervals through the seam vertices.
`Common.changeOfParts` is the composite bijection on regular components.

**Dot colors and sums.** [CollarMarks](JFlat/CollarMarks.lean)
places points on the vertical segment over a regular edge midpoint
of each marked facet. The heights at distances $1/(n+2)$ from each
end distinguish indices and separate the two halves.
[CollaredSum](JFlat/CollaredSum.lean) proves `Cut.plane_split` for
the full list of terms, including repeated records. In
`marked_collared_sum` the drawing is chosen before either path.
The dot colors are read on the planar carrier. Seam tests and Euler
counts still use the original incidence data via the component bijection.

**Reading the cells and dots directly.** [MarkCount](JFlat/MarkCount.lean)
proves the length of the mark list from the movie itself, including the
terminal disk. [IndexSupport](JFlat/IndexSupport.lean) identifies the
indexed sides in both directions. [IncidentColors](JFlat/IncidentColors.lean)
proves `Spatial.open_edge` along the whole open side and
`Spatial.recover_seams` at its closure. In `Cut.incident_iff` a coloring
of components in the planar double is tested by reading the projected
pages and comparing the three colors at each open junction before
projection. This determines the same legal colorings as the earlier
list test.

[EulerCells](JFlat/EulerCells.lean) gives the alternating count of
distinct vertices, sides and retained pages. [ObservedGram](JFlat/ObservedGram.lean)
places a distinct point for every dot, including repeated dots on
one facet, and proves that the list of component assignments contains
each legal assignment exactly once. [DirectGram](JFlat/DirectGram.lean)
uses those point colors and the counts on the two original cellulations.
`direct_c30` and `direct_w4` compare the resulting sums with all 13
Gram matrices at the cubic roots with the degree filter. In a divided
column the physical dots belong to the numerator. These declarations
are part of the expanded build.

[LinkShapes](JFlat/LinkShapes.lean) proves that each successful
contraction on a loop-free link graph reverses to an edge subdivision
at a fresh vertex. The terminal graphs are a loop, a cubic two-vertex
multigraph or a simple cubic four-vertex graph.
[SiteLinks](JFlat/SiteLinks.lean) pairs the link edges with polygon
identifiers in the actual floor loops. `Site.atlas_incidence` gives
this description at every nonempty interior site of the atlas.
[BicolorLinks](JFlat/BicolorLinks.lean) proves that keeping two colors
leaves the empty graph or a subdivision of one circle. At a seam or
tetrahedral site the circle always occurs. In [SiteColors](JFlat/SiteColors.lean),
`SiteColor.atlas_legal` derives the required local colors from the global
extension. `chi_sites` separates the site term of the Euler count into
interior circles and retained top-boundary sites.
[DiskNeighborhood](JFlat/DiskNeighborhood.lean) identifies the
incident faces in the subdivision. The projected neighborhood proof
uses the embedding and compactness to exclude every nonincident face.

**The matrices.** [MatrixCells](JFlat/MatrixCells.lean) expands the
selected expressions, keeping repeated summands.
[GeometricGram](JFlat/GeometricGram.lean) compares the resulting
closed records with the 13 Gram blocks. [PlanarGram](JFlat/PlanarGram.lean)
gives `planar_c30` and `planar_w4` for those blocks with one view
per block, even for sums of words from different paths.
[MiddleTiles](JFlat/MiddleTiles.lean)
counts the incoming graph, pages and seams of each of the four
middle tiles. [MiddleLaw](JFlat/MiddleLaw.lean) derives the three-color
bound from the shift and proves uniqueness of the filling.
[TileTransfer](JFlat/TileTransfer.lean) compares the selected component
colorings, middle assignments and target tests with the 12 image
pairings. For a divided W4 expression the geometry gives its numerator.
Division by the variable leaves the value at one unchanged. The
constant-term proof uses the compatible homogeneous lift constructed
in the enlarged branch of [MarkedResults](JFlat/MarkedResults.lean).

### The planar collar construction

[Topology](JFlat/Topology.lean)
proves compactness and continuity for the local models over the reals.
`PL.template_embedding` gives a closed topological embedding of each
sewn template. [Bands](JFlat/Bands.lean) forms a quotient of adjoining
pieces by their matching traces. `Band.contact` excludes all other
intersections by height. [Collar](JFlat/Collar.lean) attaches a compact
exterior product to a routed template. `Chart.overlap` proves that
the two pieces meet precisely along the specified vertical strands.
The assumptions on the routing and the exterior are in `PL.Chart`.

[CapDisk](JFlat/CapDisk.lean) proves that the cone on the last circle
is homeomorphic to the closed diamond $|x|+|y|\le 1$. Its rim is
exactly the top level. [Tower](JFlat/Tower.lean) builds a band of
height $1+\operatorname{length}(p)$ over the cap. At each step the
next move uses the lower drawing produced by the current move.
[Reflection](JFlat/Reflection.lean) adds a straight product collar and
glues a second, reflected stack. `Plan.closed_double` proves that
the shared slice is the specified web and the two ends are empty.

[Polyhedra](JFlat/Polyhedra.lean) and [GlobalPL](JFlat/GlobalPL.lean)
prove that polygonal exterior curves give affine rectangles and a
polygonal last circle gives a finite fan of triangles. If each routed
core is a finite union of affine faces, translations, unions along the
web and reflection preserve that property. `PolygonAtlas.marked_double`
applies to any two recorded paths on one marked boundary, given an
initial drawing and a supply of compatible local charts.
`Surface` records a compact space with a continuous injection.
`Polyhedral` describes its image. Neither predicate specifies the
links at seams or singular vertices required by
[Khovanov and Robert, Section 3.1](https://arxiv.org/pdf/1808.09662#page=30).

**Placing the boundary.** [InBall](JFlat/InBall.lean) applies an
injective affine map to each stack inside the octahedral ball
$|x|+|y|+|z|\le 1$. The common scale works for two stacks of different
heights. Only the roof meets the boundary, in one face of the
octahedron. [BallMap](JFlat/BallMap.lean) extends any given boundary
homeomorphism over the ball. On a facet $u(x)=1$, the affine rule
$Lx+c$ extends on rays by the linear rule $Lx+u(x)c$.
`BallMap.marked` gives both embeddings with the same transported
boundary trace. This general construction takes a boundary
homeomorphism as input. The two marked squares use the explicit
perspective drawings in [MarkedExterior](JFlat/MarkedExterior.lean).

**Colorings.** [Facets](JFlat/Facets.lean) forms the quotient of active
edge labels by the continuations, including the transverse sheet of a
square. `extension_iff` and `extension_unique` prove the existence and
uniqueness test for that presentation. The native check covers 113,520
path and coloring pairs. It recomputes seam constraints, retained disk
pages, attaching intervals and dot labels, and compares both successes
and failures with `signature`.

[Exhaust](JFlat/Exhaust.lean) checks the enumeration by a separate
search through local permutations. The theorem `walk_complete` follows
any proper assignment through the search, pruning only conflicting
labels. [Cardinality](JFlat/Cardinality.lean) proves a bijection between
the enumeration indices and the Tait assignments on the active edges.
`Disk.Exhaust.marked_counts` gives cardinalities $132,222,204,114$ and
$180,168,72,84$ in corner order. `color_reduction` uses any free
basis indexed by these assignments together with the closed
specialization formula.

[Cells](JFlat/Cells.lean) counts the retained disk pages, subtracts
seam intervals, adds the tetrahedral center and subtracts the attaching
intervals. It also tracks the terminal disk and the dots.
`Disk.Cells.arbitrary_boundary` connects this calculation and uniqueness
of the extension to every proper assignment at each of the eight
boundaries. The proof concerns the stated cell and facet presentation.

**Closed values.** [Four](JFlat/Four.lean) evaluates the words at
$(1,\omega,\omega^2)$ with $\omega^2=\omega+1$. It uses the same word
ordering and sample indices as the 64-element field computation.
It recalculates the weights, matches expanded exterior color lists and
uses the middle Euler increment $\mathbf 1_{m>0}-m/2$. For each pair
[Compare](JFlat/Compare.lean) checks that the value is binary and
that its degree-zero part agrees with the reconstructed matrix.

| Blocks checked at $E=0$ | Entries |
|---|---:|
| C30#2, four Gram and four image matrices | 234,216 |
| W4 after radical quotient, four Gram and four image matrices | 135,148 |
| W4 with the degree $-5$ lift, four Gram and four image matrices | 136,368 |
| W4 raw Gram at $L_0$ | 32,400 |
| Total, counting each block in each case | 538,132 |

The two checks of the sampled minor revisit entries in this table.
The separate dart construction below checks the printed minor outside
these counts. The 510,568 bits of
the separate reference export include other matrices and overlap these
checks. The two counts measure different comparisons.

**The universal construction.** [Boundary](JFlat/Boundary.lean) starts
from a set of *all* incoming foams at one web. For the free binary span
$U$ and the closed pairing $B$, it constructs
$U/\{v\mid B(v,y)=0\text{ for every incoming }y\}$.
`Boundary.class_eq` characterizes equality by all tests. A saddle and
its reflection satisfying the gluing identity descend to the quotient
by `Saddle.respects`. [Reduction](JFlat/Reduction.lean) specializes a
bilinear form in any finite free basis along a ring homomorphism. Apply
it to $\mathbb F_2[E]\to\mathbb F_2$, $E\mapsto0$. The closed form on
incoming foams pulls back from that reduced matrix, whose rank bounds
the ordinary dimension by `Boundary.pullback_bound`. A full Gram rank
at this bound makes both the sample and test maps bijective.

[FieldLaw](JFlat/FieldLaw.lean) proves the arithmetic in a field of
characteristic two containing a root of $\omega^2=\omega+1$.
`Roots.parameters` gives $(E_1,E_2,E_3)=(0,0,1)$ and `Roots.exponent`
checks the inverse square root convention. `Roots.dot` proves equality
of the sparse encoded dot product and the full field sum for well-formed
columns. `Roots.Law.character` converts a homogeneous polynomial rule
with that field sum into the binary character used below.

[Weights](JFlat/Weights.lean) proves that every encoded disk weight
agrees with the field product. For the surface omitting color $i$,
the missing root is the inverse square root of the sum of the other
two roots. At $(1,\omega,\omega+1)$ the factor from Euler characteristics
is $1^{\chi_0}\omega^{\chi_1}(\omega+1)^{\chi_2}$. Each dot contributes
its own facet root. A failed extension gives zero.

[Interfaces](JFlat/Interfaces.lean) compares every source coloring with
every target coloring using the four expanded ports and the exterior
edges. It checks the exact list of matches, their factors and the absence
of repeated destinations. [Action](JFlat/Action.lean) proves
`Roots.saddle_action` for every well-formed input column. Each destination
receives the sum of source coordinates multiplied by the corresponding
middle factors. This justifies using a single array write per match.

**Closed sums from the cells.** [SumLaw](JFlat/SumLaw.lean) keeps one
term for each coloring, including repeated numerical values. A term
records three Euler characteristics and the list of colored dots.
For a matching cut the Euler characteristics add and the lists of dots
concatenate. For each closed term `Roots.closedTerm` divides the dot
product by the product of the three pair sums raised to $\chi_i/2$,
where $i$ denotes the omitted color. `Roots.closed_formula` removes
those denominators for even closed Euler characteristics, including
negative values. `Roots.cut_formula` proves the gluing sum by
distributing over all matching pairs. `Roots.middle_formula` gives
the sum over compatible middle pieces.

[Parity](JFlat/Parity.lean) computes a triple of cycle counts for
each boundary coloring. Deleting color $i$ leaves the two-color
cycles for that entry. The check compares the Euler parity of each
successful disk reading with the boundary triple and checks the
change at each middle link. [Fibers](JFlat/Fibers.lean) proves that
all three Euler characteristics of each glued term are even.
[DirectPairs](JFlat/DirectPairs.lean) identifies each closed sum with
its encoded field pairing. The parity proof uses the matching residues
alone. It does not require a topological classification of the cycles.

[SplitField](JFlat/SplitField.lean) constructs the four-element field
and proves its field laws in the kernel. [Entries](JFlat/Entries.lean),
[Measured](JFlat/Measured.lean) and [PrintedSum](JFlat/PrintedSum.lean)
connect the sums to each reconstructed matrix and to the printed W4
probe. The theorem [`Disk.Scalar4.closed_tables`](JFlat/FieldTables.lean)
covers all 25 blocks in the table above plus the printed probe in both
W4 frames. It has no geometric premises. Its six native dependencies
are `c30_replay`, `w4_replay`, `four_replay`, `printed_replay`,
`interface_replay` and `parity_replay`. For each bit, `Filtered`
proves that the sum at $E=1$, retained in degree zero and set to zero
otherwise, gives the bit. Every homogeneous polynomial of that degree
with that value at one has the bit as its constant coefficient.
The theorem does not construct the polynomial. In the enlarged W4
frame the numerator is evaluated at one and the degree is lowered by
six. The [boundary-star proof](#agreement-on-boundary-stars-and-the-dimension-of-w4)
excludes this enlarged frame for ordinary regular foams.

**From values to maps.** [Specialize](JFlat/Specialize.lean) treats
$E=1$ as a value of a representative. Homogeneity forces the constant
coefficient to be zero unless the total degree vanishes. In degree zero
it equals the value at one. [Identify](JFlat/Identify.lean) then proves
all eight closed matrix identities from the geometric rules for disks,
saddles and, where needed, the divided lift. `Saddle.recover` shows why
the solutions of $G_{j+1}d_j=P_j$ are the induced gluing maps.
[Transport](JFlat/Transport.lean) carries the ranks, zero products and
dimensions of the kernel modulo the incoming range to these maps.

[Coordinates](JFlat/Coordinates.lean) states the general evaluation
hypotheses using field-valued functions on color indices.
`Evaluation.closed` relates their scalar product to the homogeneous
closed polynomial and its constant term. `Glue` asks for disk
representatives on assembled paths, the saddle rule for those field
coordinates and the divided representative in the enlarged case.
`RealizesField.geometric` derives the encoded rules. The two applications
`Roots.field_c30` and `Roots.field_w4` give the ordinary ranks, homology
dimensions and homogeneous representatives under those laws and the
respective dimension or generation hypotheses.

[Closing](JFlat/Closing.lean) derives `Evaluation.closed` on homogeneous
sums from a polynomial rule on single closed foams, evenness and a
decomposition of the closed coloring list at the cut.
[Push](JFlat/Push.lean) derives the saddle action on such sums from
the grading shift and the list of extensions of each generator.
[Embedded](JFlat/Embedded.lean) uses the local drawing construction.
`Incidence.read` proves the zero-or-singleton disk list from the
correspondence of actual coloring indices with facet extensions and
the per-color Euler and dot records. `Drawings.field` then constructs
the four field laws. The applications `Roots.embedded_c30` and
`Roots.embedded_w4` retain the hypotheses in `Drawings`, the bounds
or generation conditions, and the divided lift in the enlarged case.

### Homogeneous representatives

[Cycles](JFlat/Cycles.lean) constructs cycles $C$ and linear tests $L$.
For incoming and outgoing matrices $A,B$ the checker verifies $BC=0$,
$LA=0$, $LC=I$ and the degree support of each column of $C$.
[Homogeneous](JFlat/Homogeneous.lean) proves that the tests give
independence modulo boundaries. The known homology dimension then gives
a basis. [Profiles](JFlat/Profiles.lean) transports these bases to the
ordinary quotients using the same hypotheses as the dimension proof.
The entries below are the degrees of the representatives. A dash
denotes zero homology.

| Case | $L_0$ | $L_1$ | $K_0$ | $K_1$ |
|---|---|---|---|---|
| C30#2, `c30_degrees` | - | 3, 4 | -2, -1, 0, 1 | -4, -3 |
| W4 with radical quotient, `w4_degrees` | - | -4 | - | 4 |
| W4 with the divided lift, `w4_degrees` | - | - | - | - |

### What the marked theorems require

[Marked](JFlat/Marked.lean) and [Realization](JFlat/Realization.lean)
use the frames produced by the checked rotations. `Disk.actual_frames`
proves their existence. The hypotheses below describe these
intermediate theorems. The
[combined result](#ordinary-foams-on-the-marked-diagrams)
derives the needed reductions and the two alternatives from the
closed-foam input.

* **C30#2.** `c30_ordinary` uses `Geometric` and the four free-form
  reductions. It gives all four ordinary dimensions, ranks and homology
  dimensions in the $E=0$ row. [Obstruction](JFlat/Obstruction.lean)
  proves `c30_no_intertwining` for arbitrary comparison spaces and maps.
  Equality of opposite homology dimensions on the comparison side is
  the external input.
* **W4.** `w4_ordinary_cases` assumes the three other reductions and
  one of two sets of $L_0$ data. In the first, the 180 raw representatives
  span the ordinary quotient, the pairing is symmetric and their values
  come from a character. [Span](JFlat/Span.lean) and `raw_pullback`
  deduce the rank-178 bound. Alternatively `integral_raw` gives the same
  pullback from an integral sample basis before specialization. In the
  second case the ambient reduction has size 180 and the geometric data
  supply the degree $-5$ representative of $r_1/E$. Both cases give
  $h(L_0)=h(K_0)=0$. The integral proof below derives the alternatives
  from free coordinates and the two-point data.
* **The W4 minor.** [Grading](JFlat/Grading.lean) proves `piece_eq`
  by projecting onto one basis degree and testing against all sample
  degrees. This applies to every homogeneous representative included
  by the character. [Slice](JFlat/Slice.lean) proves `w4_zero_slice`.
  In either frame, the four degree-zero sources at $K_1$ span that
  piece, and the four image tests force the cycle space there to vanish.
  This uses only the $K_1$ reduction and the stated geometric rules.
  To read this as $H(K_1)_0=0$ for actual foams, the character must
  include every genuine degree-zero representative.

### Two independent W4 minors

The four sources and the four tests in the disk sample give a different
matrix from the one displayed in Remark 5.3. The two calculations use
different words. The following rows are ordered by tests. A column
corresponds to one incoming source.

| Construction | Four rows | Packed columns | Determinant in $\mathbb F_2$ |
|---|---|---|---:|
| Remark 5.3, dart construction | `1010`, `0101`, `1100`, `0100` | 5, 14, 1, 2 | 1 |
| Disk sample, sources 40-43 and tests 51,52,58,59 | `1111`, `1010`, `0100`, `0110` | 3, 13, 11, 1 | 1 |

[Dart](JFlat/Dart.lean) records the rotation and the relabeled patches
of the three paths separately from the sample. `Dart.orientation`
checks the vertex permutation, the cyclic orders and the edge matches.
The marked edge $e_4$ goes to $(25,20)$. The two test edges $e_{34}$
and $e_{40}$ go to $(0,5)$ and $(6,0)$. The reverse ordering of the
last pair denotes the same edge.

The zipped word `ZTSTSTSBTTB` uses dot triples 002, 011, 101, 110.
The tests use `ZTSTSTSBTTB` and `ZTTSTSTTSBB` with 001 and 010 each.
The paths in Lean give all the turns. For the corresponding dart
enumeration, Remark 5.3 gives square bits 101, 111, 010 and leaf
indices 4, 6, 2, respectively. The [separate calculation](../supplement/marked_minor.py)
starts from the same labeled graph and works modulo three on the
exponents of the cube roots of unity. It is independent of the Lean replay.
The Lean check removes the initial zip to produce each $K_1$ word, computes
the zip image (`t.saddle 3`), and verifies equality with the directly evaluated
zipped word. [DartMap](JFlat/DartMap.lean) proves `Dart.w4_printed`.
Under the geometric rules the 16 entries are the ordinary closed
values of those representatives and the four images are independent.
The four-element field replay here uses a different evaluation from
the symbolic and glued-facet calculations in the Python verifier.

### From the marked pairings to the ordinary quotient

**Which coefficient is the ordinary value?** The three roots after
scaling are $x,x\omega,x(\omega+1)$, so $E_1=E_2=0$ and $E_3=x^3$.
[FaceDegree](JFlat/FaceDegree.lean) proves the degree formula for each
valid word and Tait coloring. [ConstantForms](JFlat/ConstantForms.lean)
extends it to the lists for both halves and for the middle tile.
If $m$ counts the dots, $c_i$ are the three two-color Euler counts and
$q$ counts the factors of $E$ divided out, the exponent of $x$ is

$$m-\frac{c_0+c_1+c_2}{2}-3q.$$

`Roots.monomial` proves the rescaling identity for nonzero $x$.
`Roots.coefficient` collects powers on the list, preserving multiplicities.
This avoids substituting zero in a denominator. In
`Fixed.constants_c30` and `Fixed.constants_w4`, the coefficients at
power zero agree with every bit in the 13 Gram and 12 image blocks.
For Gram entries these lists come from the closed component colorings.
For the image entries the list calculation separates the two halves
and the middle tile. [SewnTransfer](JFlat/SewnTransfer.lean) realizes
the middle operation. [MarkedResults](JFlat/MarkedResults.lean) uses
the integral representative in the branch with division.

**Why do the saddle maps descend?** [SaddleReflection](JFlat/SaddleReflection.lean)
proves `Slide.reflection` for arbitrary lists on the two outside pieces.
The order of cutting off the middle tile changes the order of terms
and preserves every multiplicity. In [SelectedDescent](JFlat/SelectedDescent.lean),
`Ordinary.Sewing.slide` and `adjoint` use the forward and reverse color
restrictions to prove the equality on generators and on the entire
free span at every coefficient. This gives the saddle on the quotient
by the radical against **all** testers.

### Single halves and arbitrary testers in the presentation

**Proposition 5.1.** [PlanarHalf](JFlat/PlanarHalf.lean) proves
`Common.half_point` on the projected body with a single product collar.
The fibers of the collapse are points below the top and intervals at
the top. `Aligned.incoming_iff` tests the trace at all regular points
of each edge. `incomingTerms` indexes the admissible colorings and
`halfCards_eq` reads their retained cell counts and marked colors.
The points carrying the dots are distinct and interior.

[Carrier](JFlat/Carrier.lean) describes an incoming body by a compact
polyhedral set, its regular part, a product collar, actual marks and
coloring data. `Aligned.body_traced` identifies the regular top with
the projected edges after removing the web vertices. For each selected
word [OrdinaryStack](JFlat/OrdinaryStack.lean) constructs this body and
proves `Supported.mark_count`, `records_eq` and `homogeneous`.

For any two bodies with these trace laws, `Ordinary.Stack.contact`
locates their intersection after reflection. `cover` and `paste`
glue colors on connected components. With an exact enumeration of
boundary colorings, `cutEquiv`, `occurs` and `once` account for each
global coloring exactly once. Distinct colorings can yield equal
records. `sites_read` recovers the dots from the points. Given double
incidence of each web edge, `observed_eq` cancels the boundary Euler
correction and proves equality of the lists before evaluation.

`Ordinary.Family` selects a class of bodies with trace and grading laws.
`Family.ClosedLaw` takes evenness, a homogeneous polynomial and the
evaluation of the closed sum at one for every generator pair.
`ClosedLaw.cuts`, `weights` and `evaluate` derive the cut identity
and all coefficients. Once the selected bodies belong to that class,
`ClosedLaw.place` proves agreement with the records of each summand.
`ClosedLaw.gram` applies the computed Gram identity given the required
lifts. An arbitrary body can specify its own legality predicate and
Euler counts. The definition alone does not establish that these
agree with the local and topological data of an ordinary foam.

**Proposition 5.4.** [TripleDots](JFlat/TripleDots.lean) handles the
change from polynomial combinations to binary representatives.
`Ordinary.Body.Track` in [OrdinaryStack](JFlat/OrdinaryStack.lean)
places three fresh dots on a single component in a regular interval.
The degree increases by six. The scaled dot product acquires the
factor $x^3=E$. Given closure under insertion and the closed evaluation
laws, `TripleDots.Marking.representative` realizes polynomial
combinations in the binary span against every tester, in every
coefficient. The input to `Placed.w4_lifts` is membership of the
numerator of column 127 in $EA$. In the other case `RawCovers.covers`
deduces ordinary spanning from polynomial spanning.

**Application to the marked inputs.** [RegisteredDisk](JFlat/RegisteredDisk.lean)
closes the class under both geometric operations. [MarkedStage](JFlat/MarkedStage.lean)
places all words on a single set of four fixed drawings and constructs
the four maps. The rank and lift arguments below supply the reductions
and the two W4 placements.

### The W4 lattice and degree $-1$ space

The entry points for Theorem 1.4(3) and Proposition 5.4 are in
`JFlat.Disk.W4Index`. In the Lean sources, $X$ denotes the polynomial
variable $E$ of degree six. Column numbers start at zero.

**Computed sample.** [IndexCheck](JFlat/IndexCheck.lean) compares all
$180^2+168^2+72^2+84^2=72{,}864$ pairings with the four binary blocks at
$E=1$. For an entry equal to one, the degree sum determines an integral
nonnegative exponent. The four sums of column degrees are $6,0,0,0$.
[GradedDet](JFlat/GradedDet.lean) proves the determinant formula by
summing the degrees along each permutation. The coefficient is the
determinant at one. In [IndexGram](JFlat/IndexGram.lean), `actual`
combines these results with the unit ranks to give
$(E^2,1,1,1)$. The kernel of the first matrix at zero consists exactly
of the vectors supported on columns 127 and 178, of degrees 1 and 5.
In dual coordinates, multiplication by $E$ takes every vector into
the image of the Gram matrix. These conclusions concern the selected
sample. The only native dependencies of `actual` are `w4_replay`,
`Disk.four_replay` and `Disk.W4Index.checked`.

**Ordinary lattice.** For a placement, `placement` recovers every
polynomial coefficient from the cut law. [FreeCoordinates](JFlat/FreeCoordinates.lean)
uses a free basis, a spanning family of generators and its polynomial
pairings. [W4Lattice](JFlat/W4Lattice.lean) derives $G=T^t H T$ for
the matrix $T$ of selected columns and the ambient pairing $H$.
`unimodular` proves that a sample of determinant one fills the ambient
lattice. At $L_0$, [IntegralIndex](JFlat/IntegralIndex.lean) and
[IntegralLines](JFlat/IntegralLines.lean) give $\det T=1$ or
$\det T=E$ with $\det H=1$. In the latter case the homogeneous tests
separate the two radical degrees. The inclusion is diagonal after a
change of ambient basis, with just one entry $E$. The lemmas
`Replaced.classes`, `generate`, `all_multiples` and `image` describe the
binary quotient coordinate, its generator, $EA\subseteq M$ and the
injection $a+M\mapsto Ea+EM$.

**The two evaluations.** In [W4Evaluations](JFlat/W4Evaluations.lean),
`Evaluations.twoPoint` constructs the tester maps from vectors at two
points, a perfect pairing at the first point and a bilinear pairing
at the second. The closed input specifies a common sum of monomials of
weights $2,4,6$ for each pair of generators, evaluated at both points
and at the origin. A negative or odd weight forces the sum to vanish.
At weight zero each monomial is constant. Lean uses these facts to
prove orthogonality for the span of **all** negative odd generators,
agreement on the sample for every degree-one test, and vanishing of
the degree $-3$ observations. Nondegeneracy on the chosen even span
gives disjointness. The dimensions and the nondegenerate restriction
come from [PointRank](JFlat/PointRank.lean).

**Degree test.** [IntegralTests](JFlat/IntegralTests.lean) uses the
function of all generator tests at zero. Projection to tests of degree
one retains the observations in degree $-1$. This applies to sums of
generators as well as individual ones. In
[W4Alternatives](JFlat/W4Alternatives.lean), `twenty` shows that dividing
column 178 gives 20 independent observations. The two-point argument
bounds the dimension by $29-10=19$, so `exhaust` leaves the unchanged
lattice and division of column 127. In [W4Degree](JFlat/W4Degree.lean),
`degree_count` proves that the 19 original degree $-1$ words are
independent and span the observations of all degree $-1$ generators
in either case. Injectivity of inspection on the ordinary radical
quotient gives dimension 19 over $\mathbb F_2$. The proof accepts
arbitrary lists of generators with the stated Gram identity and
degrees. The audit checks `degree_count`, `twenty`, `exhaust` and
`Evaluations.twoPoint` for independence from native computation.

**Passage to the ordinary square.** In
[W4Ordinary](JFlat/W4Ordinary.lean), `ordinary` uses a closed law
on a family containing the raw words, coordinates for the free
rank-180 lattice, the two-point data, closure under the three new
dots, and placements and sewing for both frames. The frames share
the $L_0$ boundary. The enlarged frame and the raw placement use the
same generator color records. Each other corner carries a reduction
of the specified size. The unchanged case gives the bound 178 by
congruence at zero. In the enlarged case `FreeData.inE` gives polynomial
membership. Equality of the raw and lifted patch and dot lists transfers
this membership to the other placement. The three-dot argument then
supplies the representative required for descent.

| Inclusion at $L_0$ | Dimension | Map ranks | Homology dimensions |
|---|---:|---|---|
| $\det T=1$ | 178 | $(107,60,12,71)$ | $(0,1,0,1)$ |
| Column 127 divided by $E$ | 180 | $(108,60,12,72)$ | $(0,0,0,0)$ |

### Agreement on boundary stars and the dimension of W4

[Lemma 5.5](JFlat/Seam.lean) applies to any three colorings extending
over **one** regular representative. For a given extension, every
seam point sees all three colors. At most three global facets meet
there, so each color singles out one incident facet. Preconnectedness
along an interval and the closed incidence sets keep the three facets
constant. At a tetrahedral point, each color pairs opposite edges
of the link. If the extensions agree on one of its four stars, they
agree on all four. Hence the count of agreeing ends is even both
along intervals and at interior nodes. The remaining ends are exactly
the agreeing boundary stars.

The input `Seam.Incidence` is geometric and independent of the colors.
Cut the finite PL singular graph at its tetrahedral and boundary
vertices. Omit circles without vertices. On each open interval take
two interior points near its ends. Use the connected interval as
the trace, with the three incident pages supplied by the local model.
Label the six sectors of each tetrahedral chart by their global facets.
Its four arms give the four triples of labels. The collar identifies
the other triples with the sets of facets meeting the three open web
edges at each vertex. This gives the endpoint permutation, including
repetitions. Lean takes this finite incidence description as input.
It derives boundary visibility from the marked site and proves the
parity and the contradiction for three nonempty extension sets in
`SeamAtlas.even` and `SeamAtlas.no_triple`. A conical link need
not have the required opposite-edge rule.

[W4Stars](JFlat/W4Stars.lean) and [W4Orthogonal](JFlat/W4Orthogonal.lean)
work at the specialization $(E_1,E_2,E_3)=(0,0,1)$. In the selected
disk basis only column 178 has degree $5$. The 180 unweighted
coloring vectors form a basis over $\mathbb F_{64}$ by the Gram
determinant. Vector 127 pairs to one with vector 178 and to zero
with every other vector. [W4Support](JFlat/W4Support.lean) proves
that a single generator of degree $-5$ is orthogonal to every vector
except possibly 178. This uses closed homogeneity term by term even
when a disk basis element is a sum. The generator's coloring vector
is therefore a multiple of vector 127.

The native check uses indices 29, 23 and 10 in Lean's traversal.
They correspond to the lexicographic indices 0, 6 and 18 in
[the printed certificate](../supplement/README.md#three-boundary-colorings).
A nonzero multiple gives three nonzero sums. Each supplies at least
one coloring of the same representative, contrary to Lemma 5.5.
[W4Obstruction](JFlat/W4Obstruction.lean) proves this for every
incoming cut generator, without a uniqueness condition on extensions.

[W4IndexOne](JFlat/W4IndexOne.lean) passes to the full ordinary
degree $-5$ piece by spanning. In the proposed enlargement the
degree-five column would be primitive after reduction, yet every
ordinary test would vanish on it. Thus the disk inclusion has
determinant one. [Theorem 5.6](JFlat/W4Dimension.lean) combines this
with the graded coordinate theorem to show $A_{-5}=0$ over the
polynomial ring as well. The inclusion is bijective and no lift of
the degree-one radical class is divisible by $E$. The resulting
ordinary dimensions, ranks and graded homology refer to the same
four strip maps as Proposition 5.4. The lower bound for the instanton
space uses Kronheimer and Mrowka, Corollary 1.3, outside Lean.

### The intrinsic lattice and the two quotients

The notebook comparison following Theorem 5.6 uses the same marked
theory. Write $A$ for the free one-variable state module,
$S=\mathbb F_2[E]$ for its coefficient ring and $M$ for the span of
the 180 original disk columns. The characterization already follows
from the alternatives of Proposition 5.4.

[MarkedInput.Theory.intrinsic](JFlat/W4Intrinsic.lean#L57) proves
$$
M=\sum_{d\ne-5} S A_d.
$$
[Tests.intrinsic](JFlat/AwayLattice.lean) uses the degree rule for
pairings with all homogeneous testers. If the inclusion has determinant
$E$, the divided column $r_1/E$ has degree $-5$. Unimodularity gives
a tester of degree $5$ that detects this column modulo $E$. All other
columns and every homogeneous state of a different degree pair to zero
with this tester modulo $E$. Thus the coefficient of the divided
column is divisible by $E$. In the other case $M=A$. No original
column has degree $-5$, which gives the reverse inclusion in both cases.
[The determinant argument](JFlat/AwayLattice.lean#L81) gives an
invertible coordinate matrix, equality of spans and linear independence
for any 180 homogeneous states of degrees different from $-5$ with
Gram determinant $E^2$.

[The finite check](JFlat/W4Slice.lean) takes the original disk frame
and the matrices reconstructed from the rotation. The degree-one
coordinates are 108 through 127, and $r_1$ is column 127.
[The polynomial argument](JFlat/W4Polynomial.lean#L58) proves that
$M_{-5}=0$ and that every vector of $M_1$ has unique constant
coordinates on these twenty slots. For a homogeneous map of degree
one its values at $E=1$ determine its entries. In these columns a
degree-two target row carries a constant and a degree-minus-four row
carries $E$. [Evaluation at one](JFlat/W4Polynomial.lean#L106)
therefore detects the integral kernel on this piece. The table refers
to the sampled lattice, before taking the radical quotient.

| Map on the twenty coordinates | Rank | Kernel dimension |
|---|---:|---:|
| Integral outgoing map in degree one | 16 | 4 |
| Outgoing map at $E=0$ | 15 | 5 |
| Pairing at $E=0$ against all 180 columns | 19 | 1 |

[Slice.actual](JFlat/W4Notebook.lean#L160) and
[Slice.split_kernel](JFlat/W4Kernel.lean#L142) give these conclusions
without data from the smaller list. Let $K$ be the integral kernel
in degree one and $R$ the radical in that degree. Incoming columns
40 through 43 have the same coordinates before and after reduction.
They compose to zero with both outgoing matrices, and the matrix of
their reduced pairings has rank four. Thus they span $K$ and
$K\cap R=0$. The kernel at zero is $K\oplus R$, where
$R=\mathbb F_2 r_1$.

[The two-list theorem](JFlat/W4Lists.lean#L139) starts with homogeneous
states in $A$, their degrees and the two Gram determinants. It allows
any injection selecting the 178 columns and any nineteen distinct
degree-one columns in that selection. The change of basis gives
coordinates in $M$. [The Gram equations](JFlat/W4Lists.lean#L54)
show that a coordinate at a disk generator of degree $w$ has weight
$d-w$ for a state of degree $d$. Projecting onto these weights keeps
the right-hand side of every Gram equation unchanged. The determinant
is nonzero, so the projected solution equals the original solution.
[MarkedInput.Theory.disk_lists](JFlat/W4Lists.lean#L189) supplies
the disk-side premises from the marked theory.

[Slice.notebook](JFlat/W4Notebook.lean#L129) takes a matrix of 178
columns in $M$ with Gram determinant one, nineteen distinct columns
homogeneous of degree one, and the saved dimension
$\dim(K\cap N_1)=3$. Here $N$ is the integral span of this smaller
list. Unimodularity gives an isomorphism from $N/EN$ to the full
pairing quotient of $M/EM$. The nineteen columns are independent
and the radical line bounds $\dim N_1$ above by 19.
[The binary argument](JFlat/KernelRadical.lean#L83) gives an incoming
column $z$ outside $N$ with $z+r_1\in N$. These are statements about
the integral span. In the pairing quotient $z$ survives and $r_1$
dies. In fact every element of $K$ outside $N_1$ has these properties.

The [saved notebook comparison](../supplement/README.md#optional-comparison-with-the-original-notebook)
extracts the lists, degrees, Smith data and kernel polynomials
separately. Applying the result to those lists requires homogeneous
regular states in the same module with the recorded pairings, degrees
and restricted kernel rank. The exclusion of $r_1/E$ uses the
boundary colorings and is independent of these notebook hypotheses.

### From the closed evaluation to the marked squares

[`MarkedInput.section_five`](JFlat/MarkedTheorems.lean) proves
the geometric conclusions for both inputs relative to the listed
finite checks. It then quantifies over additional cellular testers
and uses the closed evaluation on the resulting carriers.
[`section_five_from_KR`](JFlat/ClosedKR.lean) derives that evaluation
from evenness and a symmetric polynomial identity. The graded results
refer to the same diagrams used for sewing.

**Planar registration.** [Notebook](JFlat/Notebook.lean) records the
42 incidences and 15 bounded face cycles of Boozer's `webpaper4`.
`Notebook.marked_edge`, `faces` and `ports` use kernel reduction.
The order in each cycle agrees up to cyclic rotation. The remaining
face has labels $(36,35,34,33,32,31)$. [MarkedSquares](JFlat/MarkedSquares.lean)
identifies the actual W4 input with this record, including $e_4$,
vertices $(v_2,v_3)$, dart endpoints $(25,20)$ and ports $(1,12,13,5)$.
All four W4 corners use that exterior hexagon. The C30 corners use
$(3,5,7,9,1)$. Both diagrams have the positive orientation in the
chosen coordinates.

[MarkedTurns](JFlat/MarkedTurns.lean) checks integer determinants.
[MarkedPlane](JFlat/MarkedPlane.lean) transfers their signs to the
projected real vertices. For three distinct noncollinear directions
the cyclic order is positive when at least two successive determinants
are positive. [MarkedRim](JFlat/MarkedRim.lean) and
[MarkedExterior](JFlat/MarkedExterior.lean) prove that every
labelled stroke is the entire segment and each supporting line of the
exterior polygon meets the drawing exactly in the specified stroke.

**Disk neighborhoods.** [RadialLinks](JFlat/RadialLinks.lean) proves
that the incidence table at a vertex contains precisely the corners
of the incident polygons. [RadialModel](JFlat/RadialModel.lean)
recognizes subdivisions of the circle, theta graph and tetrahedral
graph in the interior. It checks the inward and horizontal directions
on the boundary. [DiskNeighborhood](JFlat/DiskNeighborhood.lean)
and [DiskRegistration](JFlat/DiskRegistration.lean) cover all points
of each projected half by polygon interiors, side interiors, vertices
and a product collar. The open neighborhood at a point excludes
every nonincident polygon. The checks include vertices created by
subdivision.

**Sewing.** [SewnMovie](JFlat/SewnMovie.lean) builds the I–H, unzip,
saddle and zip strips by triangular pages between two product collars.
[SewnGeometry](JFlat/SewnGeometry.lean) and
[SewnRealization](JFlat/SewnRealization.lean) check 2,696 triangles
across the eight strips. [SewnCertificate](JFlat/SewnCertificate.lean)
proves the local incidence statements for these triangles. The four
central links are tetrahedral, theta, circular and theta, respectively.
The vertex tests at the ends complete the three arms with the next
collar. The regular set is the complement of the closed triple lines.
For every permitted coloring and either direction,
`Triangulated.attachment` computes the new Euler count by adding the
retained vertices minus edges plus faces of the strip and subtracting
the common two-color web. [SewnTransfer](JFlat/SewnTransfer.lean)
proves the bijection of coloring extensions and their multiplicities
for each restriction. The grading shifts are $(1,1,2,1)$.

[Joint](JFlat/Joint.lean) checks both sides of every gluing plane.
At each signed distance $-1<t<1$ the support across the join is the
same planar web and the regular part consists of its open edges.
This applies to either direction of a strip and to reflection of the
second half. `Built.collared` preserves the outgoing collar through
repeated sewing and marking. `Assembled.chart` also shows that the
closing plane contains no dot.

**Arbitrary tests.** [TesterCells](JFlat/TesterCells.lean) takes
the compact collared polyhedral body, regular components, seams,
dots and cells of a tester. It derives a finite enumeration of the
possible extension colors and the grading
$2|D|-2\chi(F)-\chi(S)$ for dots $D$ and singular locus $S$.
[RegisteredDisk](JFlat/RegisteredDisk.lean) closes the selection
under all the supported disks, insertion of three fresh dots and
both strip directions. [GeometricClosure](JFlat/GeometricClosure.lean)
proves `geometric` by induction over this construction. The disk
case uses the projected neighborhoods. The sewing case supplies
the triangulation, model and both traces. [ClosedSheet](JFlat/ClosedSheet.lean)
forms the compact polyhedral closed support, identifies the sources
of every connected regular component and proves the bound on its
color. The state sum counts all admissible colorings of this support
once each, with the product taken over its distinct dots.

**External theorem.** The input `ClosedKR Q` asks for even two-color
Euler counts and symmetric polynomiality over the binary field
on every closed carrier assembled from the selection $Q$.
Lean supplies the two-sided chart required at the join. For ordinary
embedded foams the relevant results are [Khovanov and Robert,
Theorem 2.17](https://arxiv.org/pdf/1808.09662#page=13) and
[Proposition 2.20 and Corollary 2.21](https://arxiv.org/pdf/1808.09662#page=15).
The gluing convention is [Proposition 3.8, equation (13)](https://arxiv.org/pdf/1808.09662#page=36).
[RegisteredParity](JFlat/RegisteredParity.lean) handles evenness
internally for the disk-generated family and for additional testers
satisfying the boundary residue condition. In particular
`c_generated` and `w_generated` require only polynomiality.

[ClosedIdentity](JFlat/ClosedIdentity.lean) writes the state sum as
an identity of polynomials in pigment variables. It clears the three
pairwise sums to a common power $N$ large enough for all colorings.
Negative half-Euler counts contribute factors in the numerator.
[ClosedWeight](JFlat/ClosedWeight.lean) derives the common degree
$d=2|D|-\sum_i\chi_i$ from the two halves, including the interface
correction. Scaling all pigment variables by $T$ and comparing the
coefficient of $T^{(d+6N)/2}$ retains exactly the monomials of weight
$d$ in the elementary symmetric variables. The proof covers empty
color sets and negative degrees. At any regular triple Lean proves
that the multiplier is nonzero and cancels it. Thus the identity
yields the closed evaluation required at both points.

**Two-point evaluation.** [PointCheck](JFlat/PointCheck.lean) uses
packed pivot selection to propose word indices. It reconstructs the
columns from cellular colorings over the field. [PointRank](JFlat/PointRank.lean)
proves rank and nondegeneracy by checked matrix products. At
$x=(2,48,17)$ the chosen even space has dimension 120 and invertible
Gram matrix. The 30 negative odd columns are independent. At
$y=(1,59,58)$ a left inverse and a factorization of all 30 columns
give rank 29, and the degree $-3$ subspace has dimension 10.
[PointScalar](JFlat/PointScalar.lean) checks the symmetric triples
$(35,37,11)$ and $(0,0,1)$ and the inverse square roots.
[ClosedPolynomial](JFlat/ClosedPolynomial.lean), [PointLaw](JFlat/PointLaw.lean)
and [PointApply](JFlat/PointApply.lean) identify the two evaluations
with the ordinary tester pairings and supply `W4Index.Evaluations`.
The proof needs no correctness assumption on packed pivot selection.

**The one-variable module.** [FreeBoundary](JFlat/FreeBoundary.lean)
identifies the quotient by the testing kernel with the span of the
test functions. [GeneratorMinors](JFlat/GeneratorMinors.lean) shows
that a nonzero minor is a power of $E$. Its value at one factors
through the boundary colorings. This bounds its size by their number.
[GeneratorBasis](JFlat/GeneratorBasis.lean) chooses a maximal nonzero
minor, fixes the rows and minimizes the exponent among the column
choices. Cramer's rule then gives polynomial coordinates and the
bordered-minor argument proves generation. [MarkedLaw](JFlat/MarkedLaw.lean)
gets matching lower bounds from seven ordinary Gram blocks and the
W4 source determinant at one. This derives freeness and rank for this
construction. [MarkedResults](JFlat/MarkedResults.lean) applies the
index argument to the common W4 input and both placements.
[StateDegree](JFlat/StateDegree.lean) and [StateCycle](JFlat/StateCycle.lean)
give homogeneous projections and representatives on the quotient.
[GradedCases](JFlat/GradedCases.lean) proves the stated profiles and
the degree-zero vanishing at $K_1$ in both W4 branches.

**Changing presentations.** [Correspondence](JFlat/Correspondence.lean)
compares two collections of incoming foams by a relation that covers
both sets of generators. It allows several descriptions of the same
foam. Equality of closed pairings on related generators induces a
linear equivalence on the radical quotients. Matching the pairings
after sewing makes the maps commute. Matching generator degrees
preserves each graded piece.
[CorrespondenceCycles](JFlat/CorrespondenceCycles.lean) carries this
equivalence to the kernel modulo the incoming range.
[MarkedTransport](JFlat/MarkedTransport.lean) applies it at all four
corners. In [ClosedKR](JFlat/ClosedKR.lean), `c30_invariant` and
`w4_invariant` transfer the dimensions, ranks and graded conclusions
to any presentation with this correspondence. The comparison requires
no input about bases, ranks, dimensions or homology.

### Ordinary foams on the marked diagrams

[MarkedFoams](JFlat/MarkedFoams.lean) gives
`JFlat.Disk.MarkedInput.marked_foams`. It constructs two four-periodic
complexes, one for each marked web. Its conclusion separates three
parts of the calculation.

* `SewnComplex` includes the assembly and count for each closed pair,
  equality across each of the four cuts, and the four zero composites.
  None of these statements uses the closed-foam hypothesis.
* `SourceResult` includes the two finite W4 field matrices and their
  ranks. For the ordinary basis and the upper bound on arbitrary
  tests it uses the closed formula at $L_0$ alone.
* The dimensions, map ranks and graded homologies in the opening table
  use the closed formula at the four corners of the corresponding
  diagram. The proof gives the grading on the same induced maps.

#### Closed evaluation and the two W4 matrices

[OrdinaryValue](JFlat/OrdinaryValue.lean) defines the ordinary value
by setting the pigments to zero in the unique quotient after clearing
denominators. [SymmetricRing](JFlat/SymmetricRing.lean) expands an
arbitrary polynomial in the three elementary variables into its
monomials. [RationalKR](JFlat/RationalKR.lean) works in the fraction
field and uses integer exponents for the Euler counts. It proves
that the rational equality is equivalent to the cleared identity.
For a polynomial sum, `at_zero` identifies the result with evaluation
at the origin in the elementary variables. If the quotient does not
exist the total definition returns zero. The stated closed input
proves existence wherever a numerical conclusion uses this value.

[WordBlock](JFlat/WordBlock.lean) takes every word of degree $-1$ or
$+1$ from `decorated` on the marked W4 source. It checks the validity,
degree and path membership of each word. At both field points the
product of the two matrices of 180 coloring coordinates agrees with
the same binary matrix, entry by entry. Lean stores the 324 sources
as columns and the 432 tests as rows. This is the transpose of the
source-first convention in the paper.

[WordBlockProof](JFlat/WordBlockProof.lean) proves from the checked
products that the 30 chosen source vectors and 49 test vectors are
independent and span their respective full lists at $x$. The full
block, the selected block and a specified $19$ by $19$ submatrix
all have rank 19. [WordRealization](JFlat/WordRealization.lean)
identifies these columns with the evaluations of the projected
dotted disks. The finite field products and ranks require no
polynomiality input. Passing to the ordinary closed pairing uses it.
The selection is made in Lean's disk order. No identification of
pivot indices with the separate Python dart order is needed.

The following indices start at zero **within each full degree list**.
They specify the minor in `Block.sourceIndex` and `Block.testIndex`.

| Degree and role | Indices |
|---|---|
| $-1$ sources | 0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 13, 15, 16, 18, 21, 22, 23, 24 |
| $+1$ tests | 0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 16, 17, 20, 21, 28, 29, 30 |

[SourcePairing](JFlat/SourcePairing.lean) bounds the space of functions
on any family of degree-one testers. At $x$ the even space is
nondegenerate of dimension 120. The negative odd span is isotropic
and lies in its 60-dimensional orthogonal complement. The 30 checked
negative odd vectors therefore span it. For these vectors the closed
entries against degree-one testers are constant at $x$ and $y$. The
second span has dimension 29 and the ten degree-$-3$ vectors are
killed by every such test. This gives the bound $29-10=19$.

[RankTransport](JFlat/RankTransport.lean) proves rank preservation
under field extension. [FiniteTests](JFlat/FiniteTests.lean) relates
arbitrary finite matrices to one homogeneous piece of the radical
quotient. [TwoPointMatrices](JFlat/TwoPointMatrices.lean) proves
agreement for arbitrary rectangular matrices of histories, including
repetitions. [SourceBound](JFlat/SourceBound.lean) obtains finiteness
and the degree-$-1$ upper bound without using a determinant, the
one-variable lattice, or a hypothesis at another corner.
[SourceExact](JFlat/SourceExact.lean) proves that the listed 19
source classes form a basis and that the listed 19 tests give an
isomorphism to $\mathbb F_2^{19}$. Thus the degree-$-1$ dimension
is 19, as proved before the boundary-star argument.

#### Geometric registration

[Mesh](JFlat/Mesh.lean) uses finite lists of open vertices, segments
and triangles in three-space. Incidence is containment in a closure.
[MeshLinks](JFlat/MeshLinks.lean) specifies the allowed edge valences
and the subdivided circle, theta and tetrahedral vertex links. At the
top the extra ray completes the product collar. The theorem
`local_star` isolates the incident triangles on an open neighborhood.

A [Drawing](JFlat/MeshTester.lean) supplies this triangulation, its
link conditions, the outgoing collar and distinct interior dots.
[MeshColors](JFlat/MeshColors.lean) derives its facets from connected
components of the regular locus. The three triangles incident to a
triple edge supply the seam condition. [MeshEuler](JFlat/MeshEuler.lean)
computes $V-E+F$ on each retained subcomplex, the whole support and
the singular set. These constructions supply the earlier
`Tester.cells` and `Tester.seams` fields. The tester need not come
from the finite list of completed paths.

[IntrinsicColor](JFlat/IntrinsicColor.lean) characterizes legality
without referring to the list of triangles. In addition to the
boundary and pigment conditions, each singular point must lie in
the closure of every pigment region. [Reembed](JFlat/Reembed.lean)
proves that a homeomorphism carrying the support and regular locus
onto their counterparts and matching the lid induces a bijection of
colorings. It carries each retained subset onto its counterpart.

[LocalCone](JFlat/LocalCone.lean) constructs a cone at every point
of a polyhedral support. In a sufficiently small box the translated,
rescaled support agrees with the cone of directions that remain on
the support for all sufficiently small positive parameters. The
radius works simultaneously in every direction. The result applies
to every closed pair, including points on the gluing plane.

[SectorStar](JFlat/SectorStar.lean) identifies the local support of
a drawing with the union of the closed sectors of its incident
triangles. Different open triangular sectors are disjoint. So are
different open edge sectors. [DirectionLink](JFlat/DirectionLink.lean)
proves that an edge incident to a vertex gives an open ray and
that its contact with the closure of a triangular sector is equivalent
to the recorded incidence. The resulting graph of directions has
the prescribed subdivided link, with the extra collar ray at the lid.

#### Why triangulation changes preserve the answer

[EulerJump](JFlat/EulerJump.lean) sums the right jumps of an
integer-valued function. A point contributes $1$ and a bounded
open interval contributes $-1$. [EulerSweep](JFlat/EulerSweep.lean)
slices twice using linear forms with coefficients $(1,t,t^2)$ for
sufficiently small positive $t$. Any given pair of distinct points
has different heights for all such $t$. On each slice a new
direction may be chosen. Lean proves that the resulting count is
unique and additive on the functions for which it is constructed.

[EulerEdge](JFlat/EulerEdge.lean) computes $-1$ for an open segment.
[TriangleSlice](JFlat/TriangleSlice.lean) and
[EulerTriangle](JFlat/EulerTriangle.lean) show that a plane strictly
between the lowest and highest vertices cuts the open triangle in a
nonempty open segment, even at the middle height. This gives $+1$.
[SignedMesh](JFlat/SignedMesh.lean) and [EulerMesh](JFlat/EulerMesh.lean)
therefore recover $V-E+F$ from the characteristic function of the
closed subset. In particular, `Mesh.independent` compares different
triangulations without constructing a common refinement.

[Subdivision](JFlat/Subdivision.lean) uses a finite partition of
the source by open simplices subordinate to its mesh. Under the
homeomorphism each piece must remain an open simplex of the same
dimension. [AffinePieces](JFlat/AffinePieces.lean) derives this from
an affine isomorphism of space on each piece. The target mesh can
be unrelated. No alternating counts are supplied.
[RefinedCounts](JFlat/RefinedCounts.lean) permits reordered dots and
dots moved within corresponding facets.
[ClosedEquality](JFlat/ClosedEquality.lean) and
[RefinementLaw](JFlat/RefinementLaw.lean) reindex the closed sum
against every other tester. `register_drawings` gives equality of
the degrees and ordinary states along any chain of these changes.

[PLClasses](JFlat/PLClasses.lean) takes the quotient generated by
ambient motions relative to the lid. Each motion and its inverse
are continuous in space and time. The endpoint preserves the regular
locus and has the piecewise affine description above. The stationary
motion permits any change of mesh on the same support with the same
regular locus, lid and facet dot counts. The degree, state and every
pairing against a history descend to this quotient.
`PLClass.sew_mk` proves that applying the induced saddle to this state
gives the class of the glued representative.

#### Histories and the four maps

[FoamHistory](JFlat/FoamHistory.lean) starts with all such drawings
at the marked rims and all supported projected disks. It closes the
family under marking and attachment of a strip in either direction.
Forgetting the history maps onto the registered generators for this
selection. The closed pairing is defined on the reflected support,
using the constant term of its closed polynomial.
[FoamPairing](JFlat/FoamPairing.lean), [FoamSewing](JFlat/FoamSewing.lean)
and [FoamSquare](JFlat/FoamSquare.lean) construct the comparison
`Presents` with the polynomial calculation, including the four maps
and grading shifts. [CellularResults](JFlat/CellularResults.lean)
transfers the numerical and graded conclusions.

#### Retained surfaces and saddle sewing

[RetainedUnion](JFlat/RetainedUnion.lean) identifies the selected
closed facets with the closure of their regular points.
[RetainedCut](JFlat/RetainedCut.lean) and
[RetainedStack](JFlat/RetainedStack.lean) identify the overlap on
each gluing plane with the closure of the retained web edges.
[RetainedFilm](JFlat/RetainedFilm.lean) identifies the selected
triangles in each strip. [RetainedDisk](JFlat/RetainedDisk.lean)
and [CollarHomotopy](JFlat/CollarHomotopy.lean) construct a strong
deformation retraction onto the selected disk pages.
[SurfaceCounts](JFlat/SurfaceCounts.lean) records how each count is
obtained from these pieces. [SurfaceAssembly](JFlat/SurfaceAssembly.lean)
constructs such a calculation on the actual retained subset for
every coloring of every closed pair and all three omitted pigments.

[CutGeometry](JFlat/CutGeometry.lean) proves equality of the embedded
supports, regular loci and ordered dot positions when the cut moves
from one end of a strip to the other. [CutPaint](JFlat/CutPaint.lean)
proves that the two cuts impose the same coloring restrictions.
[CutEuler](JFlat/CutEuler.lean) proves equality of the contribution of
each coloring, including the middle piece exactly once.
[CutValue](JFlat/CutValue.lean) and [DirectSewing](JFlat/DirectSewing.lean)
give the bijection of colorings, equality of retained surfaces, counts
and rational sums, and the adjunction for the ordinary scalar.

[NoOverlap](JFlat/NoOverlap.lean) shows that neighboring moves require
incompatible patterns at the same four exterior ends. After moving
the cut, the closed pair has no legal coloring. Its value is zero for
every test. [GeometricChain](JFlat/GeometricChain.lean) deduces the
four zero composites on the radical quotients. The resulting diagram
`physical` agrees by definition with the diagram used in the graded
calculation. [GeometricResults](JFlat/GeometricResults.lean)
constructs the assembly, joint charts, surface calculations and common
degree for all closed pairs at the specified corners.

#### Half-space representatives and the closed sum

The following results are in `Disk.Spherical.Fixed.Ordinary.Cellular`.
[HalfSpace](JFlat/HalfSpace.lean) defines `Intrinsic.Half V` using a
polyhedral support, a polygonal singular graph, the prescribed trace
on the boundary plane and a list of distinct interior dots on the
regular locus. A facet is a connected component of the regular locus.
[PLFacets](JFlat/PLFacets.lean) proves that there are finitely many
facets. The half-space definition puts no local manifold condition
on the interior. A `Selection` specifies which halves to admit.

[SolidEuler](JFlat/SolidEuler.lean) and [EulerCover](JFlat/EulerCover.lean)
define `Sweep.euler` by three successive slices. They prove uniqueness,
additivity and the value one on each nonempty compact convex piece.
The resulting valuation on finite unions is invariant under an ambient
homeomorphism that is affine on a finite cover by such pieces. For a
support $S$ with singular set $T$, summing the three retained Euler
counts gives $2\chi(S)+\chi(T)$. Every regular point occurs twice and
every singular point occurs three times. With $d$ dots the degree is
$2d-2\chi(S)-\chi(T)$.

For any given triangulation containing a closed union of its cells,
[`Sweep.agrees`](JFlat/IntrinsicMesh.lean) identifies this valuation on
that union with the signed vertex, edge and face count. In particular
`Mesh.whole` supplies the hypothesis for the entire triangulation.

[HalfValue](JFlat/HalfValue.lean) proves that adding a unit collar
preserves the degree, the retained counts and the dot contributions.
[ExposedTests](JFlat/ExposedTests.lean) reads off the terms from the
original half. They are indexed bijectively by facet colors with the
prescribed edge values and all three colors incident to each interior
singular point. [HalfIsotopy](JFlat/HalfIsotopy.lean) extends a
boundary-relative motion across the collar. A locally finite cover by
compact convex affine domains at the endpoint suffices on the half.
[SewnCongruence](JFlat/SewnCongruence.lean) and
[HalfDiagram](JFlat/HalfDiagram.lean) show that the four saddles and
their reflections act on generator classes before taking the radical.

[PageEvaluation](JFlat/PageEvaluation.lean) computes the Euler count
of a retained projected disk using a subdivision of the perspective
image. [FilmCut](JFlat/FilmCut.lean) computes the contribution at the
cut of a strip. [EulerResults](JFlat/EulerResults.lean) identifies the
exponents in the closed calculation with the Euler values of the
actual retained subsets of three-space.

For a closed pair write $U$ for its regular locus. A coloring assigns
one of $0,1,2$ to each component of $U$. At every point of $S\setminus U$
all three color classes must have that point in their closures.
[DiskLocal](JFlat/DiskLocal.lean) proves the condition for disks.
[RimColors](JFlat/RimColors.lean) recovers the common Tait label at
a cut. [OrdinaryPairs](JFlat/OrdinaryPairs.lean) proves the strip case,
inducts through the four attachments in both directions, and joins
the two histories. Its theorem `stack_colors` proves both directions
of the coloring criterion. Theorem `raw_eq` identifies the rational
sum computed from $S$, $U$ and the dots with the registered sum.

[HistoryState](JFlat/HistoryState.lean) compares histories even when
their decompositions differ. An `Endpoint` is an ambient homeomorphism
with a finite affine cover on the support. It carries support and
regular locus to their counterparts and agrees on the parametrized
lid. It must preserve dot multiplicities on corresponding facets.
Under these conditions `endpoint_pairing` gives equality of rational
pairings against every third generator. With the closed evaluation
input and the point expansion, `endpoint_state` gives equality of
classes in the radical quotient.

Theorem `Intrinsic.marked_pairs` constructs both diagrams. At each
corner `Physical` proves the coloring criterion, Euler computation and
sum comparison for every registered pair. The remaining input
`External` asks for even retained Euler counts and polynomiality of
the intrinsic sum on those pairs. Under that input,
[HalfResults](JFlat/HalfResults.lean) gives the graded C30#2 result,
the obstruction to intertwining with a diagram having equal opposite
homology dimensions, and the W4 alternatives. The two W4 branches
use the same inclusion matrix, with determinant one in the first
case and a replacement-column witness in the second.

#### The Euler count of a cover

For each coloring and omitted color, `Intrinsic.nerve_pair` in
[NerveEvaluation](JFlat/NerveEvaluation.lean) supplies a finite cover
of the retained set by compact convex subsets of three-space. The
nerve has one simplex for each nonempty set of indices whose pieces
have a common point. A simplex with $r$ indices contributes
$(-1)^{r-1}$. Repeated pieces have distinct indices. An empty
intersection contributes zero. The empty family has count zero.

`Sweep.Nerve.formula` proves that this sum equals `Sweep.euler` for
every such cover. The induction separates subfamilies according to
whether they contain the first piece and applies inclusion-exclusion
to the union of the remaining pieces clipped to the first one.
`Intrinsic.weighted_eq` identifies the resulting closed sum and
`Intrinsic.external_iff` transports parity and polynomiality.
`Intrinsic.marked_nerve` gives the two numerical applications for
any Euler function satisfying this nerve formula.

For the usual topological Euler characteristic the comparison uses
[Bauer, Kerber, Roll and Rolle, Theorem 3.1](https://arxiv.org/pdf/2203.03571#page=19).
Compact convex sets in Euclidean space are closed and convex, and the
cover is finite. Their union has the homotopy type of its nerve.
Homotopy invariance and the alternating simplex formula identify the
two Euler characteristics. This topological interpretation is external
to Lean. It avoids a choice of compatible triangulations for the
retained surfaces.

#### Invariance of the Euler count under homeomorphisms

[`Sweep.Vietoris.homeomorphic`](JFlat/VietorisTransport.lean#L159)
proves that if $S$ and $T$ are finite unions of compact convex
subsets of $\mathbb R^3$ and $S\cong T$, then
$\operatorname{euler}(S)=\operatorname{euler}(T)$. The homeomorphism
is defined only on the unions. Its images of individual cover
members can be nonconvex. This is why transporting the original
convex cover did not prove the result for continuous motions.

1. **Finite samples.** Choose an ordered sample meeting every
   nonempty intersection in the cover. Use the empty word and
   the ordered sublists lying in a common cover member. The
   alternating trace assigns sign $(-1)^m$ to a word of length $m$.
   [VietorisSample](JFlat/VietorisSample.lean) proves that the
   identity has trace $1-\operatorname{euler}(S)$ by
   inclusion-exclusion. The empty word also accounts for the
   empty union.
2. **Subdivision and return.** [VietorisChains](JFlat/VietorisChains.lean)
   and [VietorisRecursion](JFlat/VietorisRecursion.lean) use the
   alternating deletion boundary on integer chains and cone the
   subdivided faces to a chosen point. [VietorisMesh](JFlat/VietorisMesh.lean)
   uses successive midpoints. For words of length at most $N$,
   one step reduces the diameter bound by a factor of at most
   $1-2^{-N}$. Convexity keeps all vertices in every original
   piece containing the word.
3. **Control of the image.** At a point $x$, remove all the closed
   pieces missing $x$ from a small open ball about $x$. Every
   piece meeting the resulting neighborhood contains $x$.
   [VietorisAnchors](JFlat/VietorisAnchors.lean) uses compactness
   twice to obtain finite samples and two scales. Small words
   return to the sample in a common piece, and finer words return
   close to their original points. [VietorisOrder](JFlat/VietorisOrder.lean)
   returns chains to ordered sublists.
4. **Comparison.** Uniform continuity in both directions gives
   maps $F$ and $G$ between the sampled chains. For the two
   composites, [VietorisReturn](JFlat/VietorisReturn.lean) constructs
   the controlled homotopies used in the trace calculation.
   [VietorisTrace](JFlat/VietorisTrace.lean) proves cancellation
   of the boundary terms and cyclicity of the alternating trace.
   Thus $1-\operatorname{euler}(S)=\operatorname{tr}(GF)
   =\operatorname{tr}(FG)=1-\operatorname{euler}(T)$.

[ShellEulerTop](JFlat/ShellEulerTop.lean) supplies `Slab.homeoEuler`
as a theorem. A continuous boundary-fixing isotopy preserves the
support and seam counts, the number of dots and the degree. The same
argument applies to each two-color surface after transport of the
facet coloring. The homological interpretation in the preceding
paragraph remains a separate literature comparison.

#### Completed reduction paths

[PathResult](JFlat/PathResult.lean) proves `Disk.Unbounded.path_result`
for the inductive predicate `Complete`, with natural-number labels and
no bound on path length. It identifies the page quotient with the
quotient by track contacts. Every class meets the initial web. A Tait
coloring extends uniquely exactly when the local tests succeed. Lean
checks the local embedded tiles, the two-color sections, the cell
calculation, the degree and the weight formula, including the zero
coordinate on failure. [PathCover](JFlat/PathCover.lean) identifies
the track quotient with connected components given a finite cover by
nonempty connected relatively closed pieces with the stated contacts
and overlap condition. Its example glues abstract planes at origins.

#### From cuts on a sphere to a sum over components

The earlier declaration in [ShellEvaluation](JFlat/ShellEvaluation.lean)
is `JFlat.Disk.Unbounded.Shell.geometric_result`. It separates the
construction on a sphere from the check on the seams. Neither step
uses a particular coloring, dot word or choice of field.

1. Start with a completed path, a drawing of labelled polygonal curves
   on the unit octahedron and the local choices in
   [ShellRecipe](JFlat/ShellRecipe.lean). `Uses` requires that every
   displayed label occurs in the initial web. A facial cut supplies
   a polyhedral panel, its rim arcs and restrictions on where other
   arcs meet it. `CellTree` assembles nonempty compact convex sets
   along intersections of the same form. This condition gives Euler
   count one. By itself it does not imply that a panel is a disk.
   The initial zip uses two wings with their intersections and port
   conditions. The next drawing is computed by removing the rim and
   relabelling the surviving strands. The transverse square join
   belongs to the foam and does not splice exterior strands.
2. [ShellGeometry](JFlat/ShellGeometry.lean) and
   [ShellStack](JFlat/ShellStack.lean) put one collar per cut in a
   solid octahedron of radius $n+1$ for a path of length $n$. The
   radial map identifies the zero-radius points. Lean checks the
   resulting closed embedding, polyhedral image and outer trace.
   Coning the final trace supplies the cap. A nonempty cone has
   Euler count one here. [ConeDisk](JFlat/ConeDisk.lean) constructs
   a homeomorphism with the closed diamond if the trace is a circle
   and identifies its boundary.
3. [ShellMoves](JFlat/ShellMoves.lean) computes the Euler increment
   for each retained panel as its Euler count minus that of its
   intersection with the incoming trace. [ShellResult](JFlat/ShellResult.lean)
   sums these increments and the cap contribution on the same
   support for every compatible paint. [ShellSections](JFlat/ShellSections.lean)
   proves that any two of the three retained sets cover the body.
   Off the triple intersection, the unique omitted color is constant
   on each connected component.
4. Supply a polygonal set $Z$ with the uncolored checks in `Seams`.
   Each original label must occur off $Z$ and have a regular point on
   the outer rim. [ShellTracks](JFlat/ShellTracks.lean) requires finite
   connected covers by straight pieces for each label and each pair
   joined in a move. Overlaps off $Z$ must belong to the same page
   class. At each point of $Z$, the three labels of a vertex or move
   ridge must approach through the complement. These checks give a
   bijection between page classes and connected components of the
   support minus $Z$.
5. A legal coloring of those components has values below three,
   agrees with the input at every regular boundary point and has
   all three colors approaching each point of $Z$. Lean proves
   uniqueness on success and absence on failure. On success the
   triple intersection equals $Z$, and the unions of the selected
   closed components are exactly the retained subsets. The dots are
   distinct points inside the outer collar. If $d$ is their number
   and $B$ is the support, the degree is
   $2d-2\chi(B)-\chi(Z)$ with the spatial Euler valuation.
   The sum over legal colorings equals the coordinate for each
   `Specialization`, with its supplied inverse square roots.

**Theta web.** [ShellTheta](JFlat/ShellTheta.lean) draws the three
arcs from $(1,0,0)$ to $(-1,0,0)$ through $(0,1,0)$, $(0,0,1)$ and
$(0,-1,0)$. The first two bound a bigon formed by two triangular
faces. Its two exterior ports carry the same label. The splice
leaves the equator. [ThetaPatches](JFlat/ThetaPatches.lean) identifies
the three patches and proves connectivity off the upper equatorial
arc and the two radial intervals at its endpoints. All three patches
approach every point of this seam. [ThetaResult](JFlat/ThetaResult.lean)
discharges the drawing and seam checks. `Theta.faces` gives one
component per edge, and `Theta.spatial_sum` proves the product formula
for all six dot words in `dots 1`. Each retained surface has Euler
count one and the degree is $2d-3$. The three labels may be any
distinct natural numbers with the cap label nonzero.

**Exterior strips.** [Exterior](JFlat/Exterior.lean) treats a finite
family of nondegenerate planar segments meeting only at common
endpoints. For valence at most three, `PL.Exterior.Embedded.assignments`
matches colorings of the components of the strip product with the
segment assignments. Degree-two subdivision points preserve color.
`Embedded.attach` gives the Euler count of a retained core with its
exterior strips as the core count minus half the number of surviving
ports. It requires the stated projection, contact and coverage
conditions on the core.

#### From an embedded planar drawing to the unit slab

The following results use the namespace
`JFlat.Disk.Unbounded.Shell`. The declarations beginning with
`Standard`, `Local`, `Terminal` and `Prescribed` are inside `Joint`.
The input to [ShellStandard](JFlat/ShellStandard.lean) is a finite
labelled polygonal diagram. The theorem `Standard.prescribed`
prepares its lift to the octahedron once. It then quantifies over
paths with a matching lifted drawing and the local coordinates
specified by `Framed`. The preparation works before a path is
chosen. [Atlas.realization](JFlat/ShellPLResult.lean) below supplies
these coordinates for a `History` from the initial cyclic order and
the stated PL surface hypotheses.

**Choosing the face.** [ShellRotation](JFlat/ShellRotation.lean)
counts incoming flags with multiplicity. Removing the returning flag
gives the next one. For a polygon, `Rotation.face_circuit` and
`Circuit.orbit` identify the entire orbit starting at the first
corner. In [ShellConstruction](JFlat/ShellConstruction.lean),
`SphereTable` records connectedness, the two occurrences of each
edge, looplessness, the orbits and Euler characteristic two.
`SphereTable.selected` proves that the orbit of a legal polygon is
a whole simple face in that table. The argument allows parallel
edges and places no fixed bound on the number of labels.

An embedded `FaceAtlas` associates an actual component of the
complement to each orbit. It supplies the edge and sector incidence
and a polyhedral decomposition for each simple face.
[ShellPolygon](JFlat/ShellPolygon.lean) and
[ShellDrawing](JFlat/ShellDrawing.lean) turn the chosen closure into
the board for a bigon, triangle or square. For the initial smoothing,
`Eye` describes two wings, their shared edge and the four cut stubs.
The new trace follows from the board and the splice. Its exterior
edges can have the same labels at different ports.

**Seams and connected components.** The construction in
[ShellGluing](JFlat/ShellGluing.lean) starts with the empty singular
set in the cap. Each step adds the horizontal ridges at the cut and
the radial tracks of the upper vertices. [ShellDivision](JFlat/ShellDivision.lean)
carries a separation of the regular locus through the connected
strips, panels and contacts. [ShellPartition](JFlat/ShellPartition.lean)
uses the resulting partition of the labels to prove that each
regular patch is connected. The pieces are exactly the connected
components after removal of the indicated seams.
[ShellAtlas](JFlat/ShellAtlas.lean), `Route.geometric`, gives the
placement of distinct dots, the unique extension criterion, the
Euler counts, degree and sum for every permitted word on this same
support. A `DiagramPath` yields the route. This eliminates the
separate global checks on $Z$ in the earlier construction.

**Terminal circle.** [ShellTerminal](JFlat/ShellTerminal.lean)
uses the actual parametrized edges. A final triangle would leave
a vertex. A final bigon has two equal exterior labels. For a square
or smoothing the pairs of ports must connect across the two
splices, since each label occurs twice and exactly one circle
survives. The proof joins arcs meeting at one end and glues the
last two arcs along the two common ends. It constructs the
homeomorphism from the rim of the diamond, using the endpoint
conditions on the embedded edges or the four cut ends. The
terminal homeomorphism is a conclusion of `Terminal.polygon_loop`
or `Terminal.Smoothing.loop`.

**Local neighborhoods.** [ShellTangents](JFlat/ShellTangents.lean)
and [ShellJoints](JFlat/ShellJoints.lean) relate directions in a
positive-radius shell to the three traces in the plane of a cut.
The input `SectorData` requires a common homogeneous coordinate
map, with an inverse on the three tangent sets, at each point of
that planar diagram. [ShellModels](JFlat/ShellModels.lean) checks
the eleven local patterns. [ShellCharts](JFlat/ShellCharts.lean)
and [ShellNeighborhood](JFlat/ShellNeighborhood.lean) give open
neighborhoods, including one at the tip of the cap.
[ShellFans](JFlat/ShellFans.lean) supplies explicit homeomorphisms
for inserting or deleting a vertex on a link edge. For example,
splitting the quadrant with weights $a,b$ assigns $\min(a,b)$ to
the new ray and subtracts that amount from both original weights.
`Local.ordinary_all` in [ShellStandard](JFlat/ShellStandard.lean)
gives a disk or plane neighborhood off the seams. At a singular
point it gives a neighborhood in the product of a line with the
three positive coordinate rays or the union of the six coordinate
quadrants of the cone over $K_4$. The tetrahedral pattern occurs
at the triangle hub.

**The specified boundary.** [RadialBoundaryMap](JFlat/RadialBoundaryMap.lean)
and [RadialBoundaryPL](JFlat/RadialBoundaryPL.lean) control the
projective map on the solid octahedron. [RadialBoundary](JFlat/RadialBoundary.lean)
adds a straight collar. [RadialBoundaryHomeo](JFlat/RadialBoundaryHomeo.lean)
identifies it with an enlarged radial shell. The
[link](JFlat/RadialBoundaryLink.lean), [component](JFlat/RadialBoundaryParts.lean),
[pigment](JFlat/RadialBoundaryPaint.lean) and [Euler](JFlat/RadialBoundaryEuler.lean)
arguments give the [collared sum](JFlat/RadialBoundaryResult.lean).
The [reflected pair](JFlat/RadialBoundaryDouble.lean) has the
[specified intersections](JFlat/RadialBoundaryContact.lean) on the
regular and singular sets. [ShellOrdinary](JFlat/ShellOrdinary.lean),
`Joint.close_pair`, verifies the neighborhoods at the join, including
pairs of different paths on the same sketch.

[ShellMount](JFlat/ShellMount.lean) shrinks and translates the given
diagram into a square, applies the inverse projective map on that
square and proves that complete segments lift to wires. Projection
and the inverse affine change recover the exact original trace for
every subset of labels. [ShellPrescribed](JFlat/ShellPrescribed.lean)
transports the components and sum back to these coordinates.
`Standard.geometry` rescales height alone. With $F$ the closed
extension and $G$ its singular set, the half and its seams are the
intersections of $F$ and $G$ with the unit slab. For $-1/4<z<1/4$
the extension is empty. For $3/4<z<5/4$ it is the product of the
prescribed diagram with that interval. `Standard.evaluate` places
the dots at heights $1/4\leq z<3/4$. With colors on the actual
components it proves the coordinate is the product for a passing
Tait coloring and zero otherwise.

**Lifting the prescribed edges.** [ShellArcs](JFlat/ShellArcs.lean)
starts with a polygonal arc in the original plane. A nontrivial
segment gives a strand with two distinct ends. Joining arcs at one
common endpoint preserves the interval parametrization and gives
a cell tree. The projective map carries each segment onto the
whole segment between the images of its endpoints. In
[ShellDrawingLift](JFlat/ShellDrawingLift.lean), `PlaneDrawing`
records the incidence of the edges and flags, disjointness away
from the vertices, and the simple polygonal arcs for each label.
`PlaneDrawing.prepare_lift` gives a `Drawing` with embedded edges
on the octahedron and recovers the prescribed vertex set as well
as every labelled subdiagram. This argument does not use the path.

**A single finite CW structure.** [PolyTests](JFlat/PolyTests.lean)
expresses a triangular or parallelogram page as a finite union of
intersections of affine half-spaces. To eliminate a parameter in
$[0,1]$, lower it until it reaches zero or a tight lower bound.
This works when a page degenerates to a segment or a point.
[PolyZones](JFlat/PolyZones.lean) partitions space by signs of the
tests. At a boundary point of one sign class, a new independent
equation reduces the dimension. [PolyFaces](JFlat/PolyFaces.lean)
bounds it by two on the pages, one on the graph and zero on the
marked vertices. [PolyBalls](JFlat/PolyBalls.lean) uses mathlib's
convex gauge rescaling in the direction space of the class. The
open ball maps onto the class and the closed ball maps injectively
onto its closure.

[PolyComplex](JFlat/PolyComplex.lean) uses these maps to construct
a finite mathlib `Topology.CWComplex`. The characteristic maps
embed even on the closed balls. [ShellCW](JFlat/ShellCW.lean)
takes the union of the sets of tests before forming the cells.
Consequently the slab support, the two singular graphs, the
upper web and its vertices are subcomplexes of a single complex
on the closed extension. The bounds on cell dimensions allow
the empty subcomplex.

**Dotted representatives.** [ShellRelative](JFlat/ShellRelative.lean)
works with the actual subsets of the slab. The equivalence on
representatives is generated by ambient motions preserving the
slab and fixing both planes pointwise at all times. The stage
maps and their inverses vary continuously. The endpoint carries
the support and the seams, and admits affine charts on a finite
compact convex cover of the support. The numbers of dots on
corresponding facets agree. Transport bijects legal colorings
and preserves the Euler characteristics of the three retained
surfaces. The resulting coordinate descends to the quotient.
[ShellClass](JFlat/ShellClass.lean), `Standard.from_plane`,
chooses the lift before the path and a dotted representative
before the top coloring or the specialization. Under the local
drawing hypotheses, the value on its class is the product for a
passing coloring and zero for a failing one.

#### Constructing the planar reductions in Proposition 5.1

In the following paragraphs `Splice` and `Standard` are in
`JFlat.Disk.Unbounded.Shell.Joint`. The path predicate `History`
requires connected loopless spherical rotations before every move,
no intermediate circle and one final circle.

**Lower graphs.** [ShellChain](JFlat/ShellChain.lean) joins a finite
family of arcs by extending a maximal chain. [ShellPins](JFlat/ShellPins.lean)
locates each flag and both ends of each edge in a lifted drawing.
[ShellTrack](JFlat/ShellTrack.lean), [ShellNodes](JFlat/ShellNodes.lean)
and [ShellSurvive](JFlat/ShellSurvive.lean) follow the surviving arcs
through the identifications of labels and distinguish a through point
from a trivalent vertex. [ShellLower](JFlat/ShellLower.lean) proves that
these traces form the lower embedded graph. [ShellOrders](JFlat/ShellOrders.lean)
preserves the three tangent sets at each surviving oriented flag.

[ShellReduction](JFlat/ShellReduction.lean), `Splice.plane_reductions`,
iterates this construction from `PlaneDrawing P w W` and
`History w false p` alone. The same lift works down the whole path,
and the final trace is homeomorphic to the circle. The sets of the
lower graph and its vertices are independent of the choice of disk.
[ShellLoop](JFlat/ShellLoop.lean) proves that each intervening rim is
an embedded circle, including a bigon with two parallel edges.

**Choosing a face.** [ShellRays](JFlat/ShellRays.lean) constructs
the original wall charts. A lifted arc has a single tangent ray
at each end and two distinct rays at every interior point. At a
vertex the three incident rays are distinct because two edges can
meet only in a finite vertex set. Homogeneous functions separate
the unit directions and a linear map on the coordinate rays gives
the inverse on the tangent set.

[ShellOrientation](JFlat/ShellOrientation.lean) records cyclic order
on triples of tangent sets. `Directed.Compatible` checks it on the
initial drawing. `Marked.circuit` constructs consistent incoming and
outgoing directions at all marked points of the rim. The intervening
arcs contain no other marks. `Directed.PolygonLaw` asks for the closure
of a chosen side of such an oriented polygonal circle on the unit
octahedron. Its conclusion includes a polyhedral disk with a cell
tree, charts in the interior and along the open boundary, and angular
charts at the marks for a third ray on the exterior side.

Given this input, [ShellPanels](JFlat/ShellPanels.lean) proves that
connectivity and the corner rays keep every other edge out of the
chosen face. The proof constructs the charts for each move and
propagates the wall coordinates to the next drawing. This works
on the sphere, so it also treats an exterior face of the plane.

**Initial smoothing.** [ShellPorts](JFlat/ShellPorts.lean) joins the
trimmed strands to the two replacement arcs. The four ports may have
repeated labels. [ShellPortsPath](JFlat/ShellPortsPath.lean) requires
one `Ports.Neighborhood` on the chosen edge. Its data are the two
wings and their contacts (`Eye`), the cut intervals (`Trim`) and
the charts over the wings (`Strip`). Away from them the old wall
charts suffice. Lean constructs either the next embedded graph or
the terminal circle. [ShellPortOrder](JFlat/ShellPortOrder.lean)
proves the inheritance of cyclic order after smoothing.

**From surface topology to the two constructions.**
[ShellPLResult](JFlat/ShellPLResult.lean), `Splice.Atlas.realization`,
proves `Standard.ClassFormula` and `Standard.Slab.ArrowFormula` for a
history on a fixed polygonal drawing. Here and below `Atlas` abbreviates
`JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas`. The theorem
`Atlas.plane` chooses the height and the exact projected lift before
quantifying over histories. The embedding must realize the indicated
cyclic order on the original flags. Incidence in `PlaneDrawing` alone
does not specify this order. Each dot word determines a representative
and an arrow before the coloring is chosen. A passing Tait coloring
extends uniquely and gives the product, and a failing one gives zero.

The following surface facts are **external hypotheses**. The proof of
[Proposition 5.1](../jflat_foam_fullerenes.tex) explains their application.
They refer to sets in the unit octahedron, independently of the chosen
move sequence, edge labels, dots or colors.

| Hypothesis | Content and use |
|---|---|
| [`Triangulation`](JFlat/ShellPLMarks.lean) | A polyhedral disk with polygonal rim admits a triangle shelling. Its interior links are polygonal circles. Each rim link and its complementary interval have the two boundary directions as common endpoints. |
| [`Separation o`](JFlat/ShellPLBox.lean) | An oriented marked polygonal circle splits the surface into two closed polygonal disks meeting exactly along the circle. The middle rays of positive triples belong to the same closed side at all marks. |
| [`Cyclic o` and `Collars o`](JFlat/ShellPLBox.lean) | For an initial zip, cyclic permutation preserves orientation. An embedded polygonal arc with two trivalent ends and a clear interior has a PL rectangle whose middle line is the arc. Its short sides follow the four indicated arms, its open halves avoid the graph, and its image avoids the other marks. |

**Polygonal disk.** [ShellPLSide](JFlat/ShellPLSide.lean) identifies the
closed disk with the closure of a complementary component by connectedness
and separation. It proves that the two rim rays fill the boundary tangent
set. The third ray lies in the other disk and differs from both rim rays,
so it cannot belong to the chosen disk. [ShellPLDisk](JFlat/ShellPLDisk.lean)
turns the triangle attachments into the project's cell tree.
`Atlas.polygon (Atlas.cuts ds.disks s)` supplies `Directed.PolygonLaw`
for the restriction of the order to genuine rays. `Atlas.compatible`
proves that every initially compatible flag survives this restriction.

**Local coordinates.** [ShellPLMarks](JFlat/ShellPLMarks.lean) splits
ordinary polygonal intervals at the prescribed direction.
[ShellThreeArcs](JFlat/ShellThreeArcs.lean) glues three parametrized arcs
into an injective map from the triangle boundary.
[ShellUnitLink](JFlat/ShellUnitLink.lean) extends this map and its inverse
on the link by mathlib's Tietze theorem, then extends radially and proves
continuity at the origin. [ShellSector](JFlat/ShellSector.lean) recovers
the rays and filled sectors. Inversion is required only on the specified
cones. The link charts themselves are proved in Lean.

**Initial smoothing.** [ShellZipEnds](JFlat/ShellZipEnds.lean) locates
the two ends, including parallel edges. Identical cyclic triples at both
ends would force a theta component with too few faces for Euler's formula.
`Atlas.zip_shape` verifies the arc and incidence hypotheses of the rectangle
on the original lift. [ShellPLBand](JFlat/ShellPLBand.lean) and
[ShellPLFrame](JFlat/ShellPLFrame.lean) restrict the rectangle to the two
halves, identify their intersection and boundary, and construct the stubs.
[ShellRibbon](JFlat/ShellRibbon.lean) clips a strand at one or both ends.
It proves `Eye` and `Trim` and preserves the trace for every selection of
labels. [ShellPLCut](JFlat/ShellPLCut.lean) uses finite contact to exclude
an inward continuation at a cut. [ShellPLStrip](JFlat/ShellPLStrip.lean)
constructs `Strip` at the sheet, open seam, seam tips, old and new
boundary arcs and the ports. Thus `Atlas.neighborhood` supplies
`Ports.Neighborhood` on the split lift, and `Atlas.same_order` transfers
its orientation. [ShellRealization](JFlat/ShellRealization.lean) applies
to that very lift. A polygon-only path needs no collar or cyclic
permutation hypothesis.

**Existing Lean projects.** The
[relative Schönflies theorem](https://github.com/alonamaloh/schoenflies-lean/blob/05a43d29cde026618777db3d4e4316204ccca237/Schoenflies/JordanSchoenflies.lean#L60)
extends homeomorphisms of Jordan curves in the plane.
[JordanPick's Jordan theorem](https://github.com/rkirov/jordan_pick/blob/7905cd4c75038b823a8204e5474996905dd50800/JordanPick/JordanCurve.lean#L2640)
counts the components of a planar complement. Its
[polygon type for Pick's theorem](https://github.com/rkirov/jordan_pick/blob/7905cd4c75038b823a8204e5474996905dd50800/JordanPick/PicksTheorem/Defs.lean#L39)
uses integer coordinates. The mounted drawing uses arbitrary real
coordinates. Neither planar conclusion supplies the PL triangulation or
the prescribed cyclic order. We tested the
[component criterion](https://github.com/alonamaloh/schoenflies-lean/blob/05a43d29cde026618777db3d4e4316204ccca237/Schoenflies/Plane.lean#L205) and the
[overlap-chain argument](https://github.com/rkirov/jordan_pick/blob/7905cd4c75038b823a8204e5474996905dd50800/JordanPick/PicksTheorem/Pick.lean#L573)
in isolation. `Division.component` works directly with the two closed
subsets of the octahedron and mathlib's
`IsPreconnected.iUnion_of_reflTransGen`. No new project dependency is
needed.

#### Relative isotopies and ordinary slab arrows

[ShellSlab](JFlat/ShellSlab.lean) restricts an ambient isotopy to the
unit slab and extends it by the identity. Both boundary planes are
fixed pointwise, and the maps and inverses are jointly continuous.
[ShellSlabCharts](JFlat/ShellSlabCharts.lean) handles locally finite
affine charts on closed convex pieces. [ShellSlabDots](JFlat/ShellSlabDots.lean)
realizes motion of each dot by a path in its regular facet in the
open slab. [ShellSlabClass](JFlat/ShellSlabClass.lean) identifies
the quotient with the earlier one when the endpoint is piecewise
affine on the support.

[ShellSlabStack](JFlat/ShellSlabStack.lean) combines the isotopies
on two adjoining half slabs. [ShellSlabPaste](JFlat/ShellSlabPaste.lean)
descends stacking to the quotient. [ShellSlabHeight](JFlat/ShellSlabHeight.lean)
constructs an isotopy between the two bracketings. [ShellSlabUnit](JFlat/ShellSlabUnit.lean)
absorbs a product cylinder by stretching a collar. [ShellSlabHom](JFlat/ShellSlabHom.lean)
types the maps by their two boundary pairs.

[ShellFoam](JFlat/ShellFoam.lean) restricts to polyhedral supports
with a polygonal singular set, ordinary local models and distinct
regular dots. Objects are boundary pairs whose product cylinders
satisfy these conditions. Each arrow admits product collars at both
ends. Stacking preserves the local models across the common plane.
The support has a finite regular CW structure in which seams and
dots are subcomplexes. `Scene.identity_comp`, `Scene.comp_identity`
and `Scene.comp_assoc` prove the category laws. `Scene.arrow_eq`
characterizes equality by an actual boundary-relative isotopy,
a permutation of dots and individual paths within regular facets.

[ShellDouble](JFlat/ShellDouble.lean) proves the converse for a
prescribed boundary admitting a representative. Insert identity
cylinders below and above an arbitrary arrow from the empty object.
Its bottom quarter is empty below height $1/4$ and its top quarter
is a product. Reflection about height one produces a closed
extension with the required seam graph and ordinary local models.
`Slab.arrowEquiv` identifies the continuous quotient of representatives
with **all** arrows from the empty object to this boundary in the
formalized category.

[ShellSlabTop](JFlat/ShellSlabTop.lean) introduced the explicit
hypothesis `HomeoEuler`. [ShellEulerTop](JFlat/ShellEulerTop.lean)
now discharges it by the [chain argument](#invariance-of-the-euler-count-under-homeomorphisms).
Neither a piecewise affine endpoint nor an external theorem on
Euler invariance is required.

#### Generic cuts and marked isotopies

For [Khovanov and Robert, §3.1](https://arxiv.org/pdf/1808.09662#page=30)
we use the following conventions. A web is an oriented, polygonally
embedded trivalent graph, possibly with vertexless circles.
[ShellWebObject](JFlat/ShellWebObject.lean) records the support, the
vertices and the directed edge germs. Subdivision labels are auxiliary.
The cylinder has the required local models. In a composite $UV$, $V$
is below $U$. The corresponding unoriented support convention is used by
[Boozer](https://arxiv.org/pdf/1908.07133#page=2).

A generic plane has a two-sided tubular product chart carrying the
cut plane onto the central plane. The chart may reparametrize that
plane and reverse the transverse direction. Both it and its inverse
are piecewise affine on compact subsets of their open domains.
[ShellPairCut](JFlat/ShellPairCut.lean) and
[ShellMotionWebSupport](JFlat/ShellMotionWebSupport.lean) define an
actual intersection of a closed foam with the unit slab. Only the
dots of the intersection matter, so its extension can omit all
exterior dots. The formalization uses the plane-preserving
interpretation of a tubular product. A homeomorphism of pairs
that does not keep track of the plane would not specify a transverse
intersection.

* **Intrinsic seams.** [ShellMotionWebWinding](JFlat/ShellMotionWebWinding.lean)
  proves a planar winding obstruction using a finite square mesh.
  [ShellMotionWebSeam](JFlat/ShellMotionWebSeam.lean) uses it to
  distinguish the two singular models from a planar neighborhood.
  A support chart determines the seam and the web vertices.
  `Scene.supportCut_iff` removes a separate seam condition on the
  chart. [ShellTruncate](JFlat/ShellTruncate.lean) proves that
  clipping by the two planes preserves polyhedral supports and
  polygonal seam graphs, including degeneracies.
* **Marked isotopies.** [ShellMotion](JFlat/ShellMotion.lean)
  proves that individual paths up to permutation can be realized
  by simultaneous disjoint motions, with the prescribed ambient
  isotopy of the support. The dots are indistinguishable. They can
  slide within the moving regular facets, as in
  [Khovanov and Robert, §2.1](https://arxiv.org/pdf/1808.09662#page=5).
  In `Scene.SupportMotion` the slab isotopy fixes both boundary
  planes pointwise. Dot tracks stay in the open slab.
  [`Cut.equal_iff`](JFlat/ShellCutFormula.lean) characterizes equality
  of two classes by this relation using only the supports and dots.
* **Straightening.** [ShellMotionWebTube](JFlat/ShellMotionWebTube.lean)
  normalizes the coordinates and selects a narrower collar missing
  the finite dot set and the opposite plane. Its width can vary over
  the plane. [ShellMotionWebCollar](JFlat/ShellMotionWebCollar.lean)
  inserts cylinders by a continuous ambient isotopy.
  [ShellGenericClass](JFlat/ShellGenericClass.lean) proves that the
  resulting arrow depends only on the original class.
* **Closed extensions.** [ShellIncoming](JFlat/ShellIncoming.lean)
  compresses the part of a closed foam below the first cut to give
  an incoming filling. Conversely, [ShellClosedCut](JFlat/ShellClosedCut.lean)
  attaches a filling below a collared arrow and a cylinder above it,
  reflects the result, and rescales. Cutting the new closed foam at
  heights zero and one recovers the original support, seams and dots.
  The product neighborhoods extend to both sides of each plane.

In [ShellCutClass](JFlat/ShellCutClass.lean), `Cut.comparison`
identifies the generic-cut classes from $G$ to $H$ with the collared
arrows whose source admits a filling. This is automatic for the
empty source. `Cut.stack_exact` identifies composition with rescaled
concatenation up to marked isotopy. The cylinder is the identity
at every such source and the composition is associative.
The proof does not assert that every unrelated oriented web has a
filling.

[ShellCutFormula](JFlat/ShellCutFormula.lean) places these results in
`JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut`.
`genericHalf` gives an equivalence from the full continuous quotient
of representatives to all generic cuts from the empty web at the
specified boundary. [ShellRawValue](JFlat/ShellRawValue.lean)
computes the coloring sum directly on the original cut.
`on_support` and `on_half` show that this calculation and the
representative calculation give the same coordinate on the quotient.

`plane_realization` fixes one oriented web and one lift of the
drawing before the path is chosen. Under the [surface hypotheses](#constructing-the-planar-reductions-in-proposition-51)
and compatibility with the rotation, `proposition_5_1` gives a
generic-cut class for each dot word before the top coloring is chosen.
It retains the component correspondence, unique extension criterion,
degree on passing colorings and two-color counts. The coordinate is
the required product on a pass and zero on a failure.
`Result.admits` supplies a filling for each web obtained this way.
Consequently `Result.all_arrows` gives the comparison for every
outgoing arrow at these webs as well.

#### Scope of the application

In the earlier cellular presentation `Cellular.ClosedInput` asks for
even two-color Euler counts and a rational sum equal to a polynomial
in the elementary symmetric functions on the specified closed pairs.
[Khovanov and Robert, Theorem 2.17](https://arxiv.org/pdf/1808.09662#page=13)
and [Proposition 2.20 and Corollary 2.21](https://arxiv.org/pdf/1808.09662#page=15)
give these results for ordinary embedded foams.
[Boozer, equations (6) and (7)](https://arxiv.org/pdf/1908.07133#page=7)
uses the same normalization and specialization. This literature
input is explicit in the Lean theorem.

[Khovanov and Robert, Definition 2.1](https://arxiv.org/pdf/1808.09662#page=4)
specifies the local models. In the construction, `Standard.Extension`
gives the closed polyhedral support, its seam graph, pointed local
homeomorphisms and straight collars. `Extension.cellular` equips this
polyhedron with a finite regular CW structure for a polygonal
prescription and finite vertex set. The generic-cut comparison
above concerns the geometric arrows. The
[ordinary specialization](https://arxiv.org/pdf/1808.09662#page=42)
also uses the external closed-foam inputs.
The earlier half-space presentation allows a wider class of
selections. Its polynomiality for arbitrary selections would
require a separate proof. The comparison with the journal proof
and all I–H bases also remains separate from the two marked inputs.

### Ordinary states on generic cuts

The entry points are [CutC30](JFlat/CutC30.lean) and
[CutW4](JFlat/CutW4.lean) in namespace
`JFlat.Disk.MarkedInput.CutTests`. At each marked drawing the
generator set is `Cut.GenericClass empty S.web`. Take the free binary
span of this set and divide by the radical of the closed pairing.
`Site.space` in [CutPairings](JFlat/CutPairings.lean) implements this
construction. The rank and homology assertions concern this quotient.

**One drawing per corner.** [MarkedPrescriptionTrace](JFlat/MarkedPrescriptionTrace.lean)
proves separation in the projected drawing. [MarkedPrescription](JFlat/MarkedPrescription.lean)
uses the same vertices and labelled strokes to make a plane prescription.
[MarkedLift](JFlat/MarkedLift.lean) fixes the oriented web and the lift
before selecting any path. Both applications take `Triangulation`,
`Separation`, `Cyclic` and `Collars` from the [surface hypotheses](#constructing-the-planar-reductions-in-proposition-51).
`Sites.Compatible` asks for the specified cyclic order at all four lifts.
The finite drawing check also verifies orientation in the projected
model. Passing from that check to the oriented surface order on the
lifts remains an explicit hypothesis.

**The path lists.** [MarkedSphere](JFlat/MarkedSphere.lean) verifies
the faces, connectivity and Euler characteristic of an intermediate
rotation. [MarkedHistory](JFlat/MarkedHistory.lean) follows strand
identifications through each splice. The executable and the geometric
construction may choose different surviving labels. After relabelling,
the check compares failure or success, the three Euler counts and the
ordered dot colors for every enumerated coloring. This gives a
`Joint.History` for each checked path, including an initial smoothing
at $L_0$. [MarkedPaths](JFlat/MarkedPaths.lean) relates the actual
decorated arrays to those histories. [MarkedWord](JFlat/MarkedWord.lean)
proves that inactive labels do not alter the evaluated sum.
`Site.coordinates` then uses a single cut for every enumerated coloring
and every specialization of a given word.

| Marked graph | Corner | Paths | Dotted words | Tait colorings | Paths with no passing coloring |
|---|---|---:|---:|---:|---:|
| C30#2 | $L_0$ | 377 | 4,968 | 132 | 105 |
| C30#2 | $L_1$ | 16 | 222 | 222 | 0 |
| C30#2 | $K_0$ | 14 | 204 | 204 | 0 |
| C30#2 | $K_1$ | 8 | 114 | 114 | 0 |
| W4 | $L_0$ | 294 | 4,248 | 180 | 0 |
| W4 | $L_1$ | 14 | 168 | 168 | 0 |
| W4 | $K_0$ | 8 | 72 | 72 | 0 |
| W4 | $K_1$ | 7 | 84 | 84 | 0 |

**Which closed pairs enter the hypothesis.** The selection `chosen`
in [CutSamples](JFlat/CutSamples.lean) starts with the collared slab
representatives of all generic incoming cuts. The registered family
also contains the supported disks and is closed under triple dots
and sewing the four given strips in either direction. At each corner,
`ClosedInput` requires even Euler counts for the two-color surfaces
and polynomiality in the elementary symmetric functions of the
raw closed color sum for every pair in this family. See
[OrdinaryPairs](JFlat/OrdinaryPairs.lean) for the formula and the
geometric interpretation of its summands. The rank bounds follow
from the closed laws and the marked data in [MarkedLaw](JFlat/MarkedLaw.lean).

[MarkedPrescriptionHalf](JFlat/MarkedPrescriptionHalf.lean) transports
the degree, colors and values through the unit collar.
[CutComparison](JFlat/CutComparison.lean) uses the closed formula and
homogeneity to compare the constant terms against every tester. If a
coloring passes, the degree agrees with the word degree. On the 105
remaining paths every coordinate is zero. All their closed tests
vanish without a degree comparison. Thus a geometric cut and the
registered disk represent the same state. This argument does not
require an isotopy between these two specific representatives.

**Restriction and the four maps.** [CutRestriction](JFlat/CutRestriction.lean)
proves that a symmetric family and a spanning selection of its states
give isomorphic radical quotients. [CutTransfer](JFlat/CutTransfer.lean)
intertwines their linear maps and identifies the quotients of the actual
kernels by the incoming images. For any representatives $A,B$ on
neighboring boundaries, `Site.determined` characterizes the unique
map $d_j$ by
\[
   \langle d_j[A],[B]\rangle
     = \operatorname{ev}_0\!\left(\overline{B}\,\circ F_j\circ A\right).
\]
Here $F_j$ is the corresponding registered I–H, unzip, saddle or
zip strip. The right side is the ordinary closed sheet value on the
collared representatives. [CutSquare](JFlat/CutSquare.lean) proves
all four characterizations and transfers the grading.

**Composition with the geometric strips.** For each strip $F_j$,
[`Stage.Acts`](JFlat/StripAction.lean#L27) exhibits a closed foam
whose cut is the given strip with heights divided by three.
For every incoming generic-cut class $A$ at its source, the map on the
radical quotient satisfies
\[
   d_j[A]=[F_j\circ A].
\]
Here the composition is [`Cut.comp`](JFlat/StripCompose.lean#L37),
transported through the equivalence between generic cuts and collared
cuts. The same maps occur in the closed tests, the rank calculations
and the homology statements. The comparison has three steps.

1. [StripLocalChart](JFlat/StripLocalChart.lean) uses a compact graph
   of corresponding barycentric coordinates to identify neighborhoods.
   [StripLocalOrder](JFlat/StripLocalOrder.lean) orders the vertices
   of each incident triangle. [StripLocalCoordinates](JFlat/StripLocalCoordinates.lean)
   proves that two chart coordinates agree exactly when their points
   agree on the strip.
   [StripLocalBar](JFlat/StripLocalBar.lean) treats the interiors of
   edges, and [StripLocalVertex](JFlat/StripLocalVertex.lean) treats
   vertices and open triangles. At an interior vertex, suppressing a
   degree-two vertex of the link preserves the pointed cone when the
   two neighbors are distinct and no edge already joins them.
   [StripLink](JFlat/StripLink.lean) proves the rule and the effect of
   relabeling. [StripLinkData](JFlat/StripLinkData.lean) runs the finite
   test for all eight strips. [`ordinaryOfLinks`](JFlat/StripLocal.lean#L60)
   then gives the sheet, seam or tetrahedral model at every interior
   point of each strip.
2. [StripScene](JFlat/StripScene.lean) identifies the singular set and
   [StripCollars](JFlat/StripCollars.lean) proves that the two product
   collars meet the prescribed webs, including their vertex sets.
   One realized word fills $L_0$. Attaching each strip in turn supplies
   a filling at the next corner. This gives the closed extensions
   needed to regard all four strips as actual cuts.
3. Insert an identity cylinder between the incoming representative and
   the strip. Stacking places the three parts in intervals of lengths
   $1/4,1/4,1/2$. [StripScale](JFlat/StripScale.lean) changes height
   by $t\mapsto\max(4t,6t-1)$, giving the lengths $1,1,3$ used in
   registered sewing. [StripContact](JFlat/StripContact.lean) matches
   the support, seams and marks, including the common plane where both
   regular loci meet the web in its open edges. [StripAlignment](JFlat/StripAlignment.lean)
   transports the legal colorings and the Euler counts of the retained
   surfaces. [StripWeights](JFlat/StripWeights.lean) expands all dot
   multiplicities and compares the sums. If any coloring passes, the
   degree also agrees. Otherwise every coordinate vanishes.
   [`composed_state`](JFlat/StripCompose.lean#L54) identifies the states,
   and [`acts`](JFlat/StripAction.lean#L32) passes to the quotient by
   testing against every incoming class at the target.

**C30#2.** Zero-based edge 14 is $(7,8)$, with internal label 15
and ports $(2,14,16,17)$. [CutSpan](JFlat/CutSpan.lean) identifies
each undivided row with its single word modulo the radical.
[CutBasis](JFlat/CutBasis.lean) and [CutMatrices](JFlat/CutMatrices.lean)
give ordered bases of generic-cut states. With tests indexing rows,
their closed Gram and image entries are exactly the eight matrices of
`c30_certificate`. [CutOutcome](JFlat/CutOutcome.lean) records
the four zero products, degrees $(1,1,2,1)$, ranks and homogeneous
bases of homology. The opposite dimensions $0$ and $4$ rule out a
commuting family of isomorphisms to any diagram with equal opposite
homology. The application to instanton homology uses the cited
Kronheimer–Mrowka result.

**W4.** [CutW4Data](JFlat/CutW4Data.lean) checks the four counts
and the absence of degree $-6$ in the selected bases of $L_1$ and
$K_1$. [CutW4Grade](JFlat/CutW4Grade.lean) proves that these whole
pieces vanish. Triple insertion on a single facet acts by zero at
$E=0$. In [CutW4Join](JFlat/CutW4Join.lean) the two strips entering
$L_0$ are the adjoint of I–H and the zip. Both raise degree by one.
A state they produce in degree $-5$ therefore vanishes. The remaining
generators in that degree are generic inputs or supported words.
This proves that the entire degree $-5$ piece lies in the cut span.

[CutW4Span](JFlat/CutW4Span.lean) applies this fact to the possible
divided column 127. It uses only its homogeneous class and does not
assert that a single foam realizes the division. The lattice
alternative refers to the inclusion of the sample in the registered
one-variable family. `Oblique.both` transfers both alternatives to
the same four generic-cut quotients at zero. In both alternatives the
degree $-1$ part at $L_0$ has dimension 19 and $H(K_1)_0=0$.
[Theorem 5.6](JFlat/W4Dimension.lean) excludes the enlargement
using the finite seam incidence data at $L_0$.

## The dodecahedral dimension and the comparison maps

[Lemma 5.7](JFlat/ShortFacet.lean) concerns a regular half-foam on a
finite simple cubic graph embedded in the sphere, with no vertexless
circle components. An undotted disk on a vertexless circle would
violate the conclusion. `Counts.identity` gives the signed count
$\sum_P(4\chi(P)-k(P))=4m-2d$. Here $k(P)$ counts web sides and
interval seams with multiplicity. A seam circle with no vertices
contributes zero. `Facet.even` uses the alternating labels on an internal
boundary circuit. `Counts.short` produces a positive summand in negative
degree. `ShortFacet.reduce` descends on the number of tetrahedral points,
seam circles and facets in that order.

The inputs in `ShortFacet.Data` have mathematical content. The proof in
the paper supplies the surface counts, the alternating labels from the
colored double, sphere evaluation, the two-circle and two-digon
replacements in an internal ball, and the two boundary cuts after dot
migration. The replacements are required to preserve the closing row
in the span of smaller foams of the same degree. These facts use
[Khovanov and Robert, Proposition 2.3](https://arxiv.org/pdf/1808.09662#page=6),
[dot migration](https://arxiv.org/pdf/1808.09662#page=22) and
[ordinary specialization](https://arxiv.org/pdf/1808.09662#page=42).
The relative neighborhood and its boundary trace use
[Hudson, Theorem 2.11 and the note before Theorem 2.16](https://www.maths.ed.ac.uk/~v1ranick/surgery/hudson.pdf#page=71).
The paper identifies the complementary balls by the PL form of
[Alexander's theorem](https://math.uchicago.edu/~dannyc/books/3manifolds/3_manifolds_chapter_1.pdf#page=15).

[Dodecahedron](JFlat/Dodecahedron.lean) starts with the rotation, runs
the two incoming families at each of the 30 edges, checks the source
paths and ordinary Gram ranks, and collects 1,080 negative columns.
For each coloring it checks membership in the four-element field
and reads two binary coordinates. The blocks of size $120\times270$
and $120\times810$ have ranks 9 and 20. The tagged matrix has rank 29.
The other part of `Dodecahedron.checked` selects 60 independent I–H
words, checks the Gram ranks 60 and 58, and checks the four Gram
and image systems at the first edge. The native check supplies
the finite input to `Dodecahedron.certificate`.
The shorter exclusion of an enlargement using just the nine supports
at one edge is a second argument in the paper. The [Python verifier](../verify_jflat_theorems.py)
checks these supports and solves the ordinary and enlarged diagrams
on all 30 edges. These additional checks are outside the Lean replay.

[C20Dimension](JFlat/C20Dimension.lean) records the identification of
the finite sources, their grading, their full-rank Gram matrices and
the images of the relevant homogeneous words in `Source`. The theorem
`source_span` projects an arbitrary input to the selected source degree.
The hypothesis `Laws.read` identifies the closed rows by evaluation of
the tagged coordinates. It follows in the paper by closing against
arbitrary testers of opposite degree, when the polynomial pairing is
constant. The other inputs include symmetry, orthogonality in nonopposite
degrees and the odd Euler characteristics of the three two-color surfaces.

[Negative.bound](JFlat/Negative.lean) factors the entire closing map
through the negative span and its dual, without restricting the number
of possible input foams. Thus `Dodecahedron.upper` gives 58 as an upper
bound. `dimension_58` attains this with the ordinary Gram certificate.
`theorem_5_8` gives ranks $(35,35,11,23)$ and homology $(0,2,2,2)$
from the remaining corner bounds and the closed-pairing identifications
in `Diagram.Evidence`. The other 29 edges follow by rotations and are
also checked by Python. `Dodecahedron.lattice` proves the determinant
argument given the Gram factorization, determinant and fiber rank.

The graded dimension, the comparison to instanton homology and the
translation of roots in Corollary 5.9 use the manuscript argument.
The three-variable computations in Sections 3 and 4 are Python checks.
The regular image at zero in
[Khovanov and Robert's diagram (15)](https://arxiv.org/pdf/2011.11077#page=10)
has dimension 59. Its pairing has a one-dimensional radical, leaving
ordinary dimension 58. A single conical generator gives the larger
60-dimensional space. The intermediate image differs from the direct
tensor product of the three-variable regular module with the residue field.

## General transfer in Section 5

The main statement is
[`Exterior.section_five`](JFlat/PortSquare.lean#L47) in
`JFlat.Disk.Transfer`. It treats a cut web in the order
$L_0\to L_1\to K_0\to K_1\to L_0$, with shifts $(1,1,2,1)$.
At each position it proves exactness at $E=1$, zero composition over
$\mathbb F_2[E]$, and the dimension of the ordinary homology quotient
at $E=0$. Its inputs include the closed evaluation and gluing laws and
a saturated list of homogeneous representatives at each corner.
[`four_corners`](JFlat/PortSquare.lean#L21) gives the matrix conclusions
from the coloring columns and their graded Gram and image tables,
with as many columns as Tait colorings and full Gram rank at zero.

### Matching exterior colorings

Cut the marked edge and retain the four external legs $(a,b,c,d)$ in
the specified cyclic order. Each label must still occur in the exterior.
[PortWebCut](JFlat/PortWebCut.lean) keeps the original web at position
zero. [PortWeb](JFlat/PortWeb.lean) identifies a corner coloring with
its exterior coloring and the local extension condition. The proof
recovers the unique central color in the two trivalent corners and
expands the two pairs of merged labels at each smoothing.
[PortCases](JFlat/PortCases.lean) and [PortWeight](JFlat/PortWeight.lean)
give the following exhaustive list for exterior colorings that extend.
Here $i\ne k$ and $(x_0,x_1,x_2)=(1,\omega,\omega^2)$.

| Colors at $(a,b,c,d)$ | Corners admitting the coloring | Multiplier at $E=1$ |
|---|---|---|
| $(i,k,i,k)$ | $L_0\to L_1$ | $\sqrt{x_i+x_k}$ |
| $(i,i,k,k)$ | $L_1\to K_0$ | $\sqrt{x_i+x_k}$ |
| $(i,i,i,i)$ | $K_0\to K_1$ | $x_i$ |
| $(i,k,k,i)$ | $K_1\to L_0$ | $\sqrt{x_i+x_k}$ |

Each row gives one nonzero map between two one-dimensional spaces.
[PortFlow](JFlat/PortFlow.lean#L36) constructs a preimage for every
cycle by dividing by that multiplier. This works for an empty corner
as well. [PortColors](JFlat/PortColors.lean#L29) transports the proof
to the web colorings. [PortRank](JFlat/PortRank.lean) identifies the
rank at one with the number of exterior colorings on that arrow.

The mathematical argument has no label bound. Comparison with
`corners` uses exterior labels below 46 because of the splice array.
The [key comparison](JFlat/PortWebKeys.lean) uses four distinct legs.
[`entry_key`](JFlat/PortColors.lean#L72) recovers the matrix entry
from the expanded key and `middle`. [PortStorage](JFlat/PortStorage.lean)
proves the change from $Y(c)$ to $\omega^{d_{02}(c)}Y(c)$ and the
weighted dot product in the C++ convention. The multiplier identity
requires $\Delta_{02}+d_{02}^{\mathrm{out}}-d_{02}^{\mathrm{in}}$ even.
These comparisons specify the mathematics of the keys and weights.
The implementation of the searches and the circle counts is external.

### From a saturated pairing to the two specializations

Let $G(E)$ be the target Gram matrix and $P(E)$ the pairings of the
images with the target generators. The source and
target degrees are $a$ and $b$, and the shift is $s$. For a nonzero
entry of the coordinate matrix $D$, the exponent is
\[
  \frac{a+s-b}{6}\in\mathbb Z_{\ge 0}.
\]
The corresponding numerator for an image pairing with a test of
degree $b$ is $a+s+b$. At zero, a coordinate survives when $b=a+s$.
A pairing survives when $b=-(a+s)$.

[PortDegree](JFlat/PortDegree.lean) and [PortSolve](JFlat/PortSolve.lean)
derive the support of $D(1)$ from $G(1)D(1)=P(1)$. If a column contained a
forbidden degree, choose the greatest such degree with nonzero
coefficient. Testing at its opposite degree would put the whole
nonzero component in the kernel of $G(0)$. Saturation excludes this.
The same argument proves $G(1)$ invertible.
[PortLift](JFlat/PortLift.lean) recovers each homogeneous entry from
its degree and value at one. [PortProduct](JFlat/PortProduct.lean)
proves that the exponents add in every nonzero product term. The
reconstruction respects multiplication, $G$ has a polynomial inverse,
and the ranks of $P$ and $D$ agree at each specialization.

[PortBasis](JFlat/PortBasis.lean) proves that the selected columns
give a basis in the coloring field, then identifies the coordinate
map with the binary solve. [PortDescent](JFlat/PortDescent.lean)
takes a preimage over that field back to $\mathbb F_2$ by a linear
retraction. With $T_i$ the Tait count and $r_i$ the outgoing rank,
the conclusions at corner $i$ are
\[
  r_{i-1}(1)+r_i(1)=T_i,\qquad
  \dim_{\mathbb F_2} H_i(0)=T_i-r_{i-1}(0)-r_i(0).
\]
The first equality follows from exactness. For the second equality,
Lean proves the image lies in the kernel before taking the quotient.

### Which state spaces the argument covers

[PortClosed](JFlat/PortClosed.lean) asks for a family containing all
single foams, with homogeneous polynomial pairings. At one these
pairings must agree with the coloring dot product and at zero with
ordinary closed evaluations. [PortRank](JFlat/PortRank.lean) extracts
a principal minor of size $T_i$ from any supplied list of that
specialized rank. The resulting factorization holds against every
test in the family. It gives the Tait upper bound and the ordinary
basis. [PortRadical](JFlat/PortRadical.lean) constructs the equivalence
of the family's polynomial radical quotient with
$\mathbb F_2[E]^{T_i}$.

[PortOrdinary](JFlat/PortOrdinary.lean#L73) needs the degree, gluing
and coloring identities only for the selected images to compute
ordinary homology. [PortGluing](JFlat/PortGluing.lean#L73) uses the
identities on every homogeneous representative to identify the
polynomial map on every class. For a geometric application one must
supply the appropriate regular foams, cyclic identification, saddle
maps and Khovanov–Robert closed law. The marked proofs above specify
their own PL and evaluation inputs. The general implication does not
supply these data for the other census orbits.

## Map to the rest of the manuscript

The references below use the numbering in the reviewed TeX.
All names are in namespace `JFlat`.

| Result | What Lean verifies | What remains outside Lean |
|---|---|---|
| 1.1, 2.1 | [`lattice_monotonicity`, `pure_exponents`](JFlat/Algebra.lean) prove the inclusion lemma and the positive-exponent argument. [`recorded_census`](JFlat/Census.lean) checks 107 rows, 17 with zero deficit, 90 with positive deficit, generic ranks equal to the recorded Tait counts and $S=3\delta$. | The [engine](../jflat_foam_engine.cpp) generates the 107 lattices, checks the degree of each nonzero Gram entry and inverts the Gram matrix at one. The determinant argument and the realization as regular foams are outside Lean. |
| Remark 2.2 | [JoinRecurrence](JFlat/JoinRecurrence.lean) derives the two cut factors from cubic incidence and relabeling, the finite iteration formulas and the contradictions at 15 and 31 copies. `ten_rows` checks the ten numerical identities. | The measured C20 count and deficit, complete tallies for the cut fragments and the sampled lattice computations. |
| 1.2 | [`monomials_spec`](JFlat/Evaluation.lean) describes the index set. [`evaluation_injective`](JFlat/Algebra.lean) proves injectivity of all 22 binary evaluation maps for even weights 0 through 42. [`residue_kernel`, `residue_onto`, `completeIntersection`](JFlat/Modules.lean) give the ungraded quotient for a specified splitting and ideal membership condition. | The five determinant identities, the 28,776 cleared vectors, polynomiality, the free hull and its grading, and identification of the pivot submodule with the ideal condition for $(P,D)$. |
| Remark 3.1 | [`Symmetries.fixes_line`, `fixes_quotient`](JFlat/Symmetries.lean) prove rigidity of a stable binary line and triviality for the two generated classes given a common class of permuted cones. | Preservation of the actual realization, the generators, and the action of the graph automorphisms on the cones. |
| 1.3, Section 4 | [`kempe_census`](JFlat/Kempe.lean) enumerates 63,660 Tait colorings and 484 classes on the 92 supplied rotations. The four counts are 69 weak, 2 semi, 2 global and 1 small. Each class size and degree set is compared with the supplied table. | Exhaustiveness up to graph isomorphism, correctness of the enumeration algorithm as a general theorem, cone identities on C20, C26 and C28, the separating functional and 2,196 two-step transfers. |
| 1.4, transfer setup | [PortSquare](JFlat/PortSquare.lean#L47) proves the [general transfer argument](#general-transfer-in-section-5) in `Disk.Transfer.four_corners` and `Disk.Transfer.Exterior.section_five`. [Results](JFlat/Results.lean) checks the marked matrices in `c30_unit` and `W4Certificate.generic`. [Census](JFlat/Census.lean) checks the recorded rank sums and dimensions. | An ordinary application requires the homogeneous closed and gluing laws in the specified cyclic order, plus full specialized pairing rank on the supplied samples. The census rank sums alone do not establish exactness. |
| 1.4(1), 5.1 | [ShellCutFormula](JFlat/ShellCutFormula.lean) gives the generic-cut realization and coordinates. [StripSquare](JFlat/StripSquare.lean) identifies the maps with composition by the four strips. [CutC30](JFlat/CutC30.lean#L76) proves that the closed pairings give the eight certified matrices at edge 14. [CutOutcome](JFlat/CutOutcome.lean) gives the graded homology $(0,2,4,2)$ and excludes simultaneous intertwiners with any diagram satisfying opposite equality. | The [surface and closed-pairing hypotheses](#ordinary-states-on-generic-cuts) apply, including cyclic compatibility. The application to instanton homology uses the Kronheimer–Mrowka equality. |
| 1.4(1–2), Remark 5.2 | [Census](JFlat/Census.lean) checks 203 resolved rows, the four profile counts $142,49,10,2$, the graded lists and the three graphs with varying profiles. [CheckOrbits](CheckOrbits.lean) enumerates the 293 edge orbits under orientation-preserving automorphisms on the nine supplied rotations and tests the supplied Smith pivots at runtime. | The graph classification, engine ranks and derivation of the Smith lists from matrices are external. The other 202 resolved orbits, including the two $C_{36}$ examples of 1.4(1), have transfer evidence. Direct geometric verification there and the 90 undecided cases remain open. |
| 1.4(3), Remark 5.3, 5.4 | [Results](JFlat/Results.lean) includes the four fibers, the rank-four minor and the rank-19 block. [MarkedFoams](JFlat/MarkedFoams.lean) supplies the two-point argument. [CutW4](JFlat/CutW4.lean#L142) transfers the two remaining cases to ordinary generic-cut states with the four maps given by strip composition. Both give dimension 19 at degree $-1$ and $H(K_1)_0=0$. [W4Intrinsic](JFlat/W4Intrinsic.lean), [W4Notebook](JFlat/W4Notebook.lean) and [W4Lists](JFlat/W4Lists.lean) prove the [lattice characterization and kernel comparison](#the-intrinsic-lattice-and-the-two-quotients) following Theorem 5.6. | The same surface, orientation and closed-pairing inputs apply. The three-variable proof is separate. The [polynomial check](../supplement/polynomial_maps.py) verifies the changes of basis in Remark 5.3 outside Lean. The [saved notebook data](../supplement/README.md#optional-comparison-with-the-original-notebook) are read separately. Their application assumes homogeneous regular states in the same module, the recorded degrees and pairings, and the interpretation of the smaller kernel rank. |
| Lemma 5.5, Theorem 5.6 and 1.4(3) | [Seam](JFlat/Seam.lean) proves agreement parity. [W4Obstruction](JFlat/W4Obstruction.lean) excludes degree $-5$ for each generator. [W4Dimension](JFlat/W4Dimension.lean) gives $A=M$, $r_1/E\notin A$, $A_{-5}=0$, ordinary dimension 178 and graded marked homology. | [Finite seam incidence](#agreement-on-boundary-stars-and-the-dimension-of-w4) in addition to the marked PL, cyclic and closed-evaluation inputs. The instanton lower bound is external. |
| Lemma 5.7, Theorem 5.8 and 1.4(4) | [ShortFacet](JFlat/ShortFacet.lean), [Negative](JFlat/Negative.lean), [Dodecahedron](JFlat/Dodecahedron.lean) and [C20Dimension](JFlat/C20Dimension.lean) prove the counting and descent, the bound for arbitrary closing rows, dimension 58 and the marked diagram under the stated inputs. | The [input list](#the-dodecahedral-dimension-and-the-comparison-maps) includes PL identifications, local replacements, grading and pairing laws. The remaining edges are checked by Python. |
| Corollary 5.9 and 1.4(4) | The one-variable determinants and dimension obstructions above enter the proof. | The paper translates the three roots and identifies the regular modules using the three-variable certificates. It computes the three dodecahedral comparison diagrams. |
| 1.5(2,4) | [`surface_examples`](JFlat/Surface.lean) computes the support counts. [`k33_calculation`](JFlat/K33.lean) checks the finite outputs. [`k33_rank`](JFlat/Modules.lean) and [`KCert.rank`](JFlat/Rank101.lean) prove rank six for the printed binary matrix and the actual 81 by 12 matrix over $\mathbb F_{101}$. [`Denominator.value`, `nonpolynomial`](JFlat/Denominator.lean) prove the six-term identity and that $P/D$ lies outside the polynomial ring in independent elementary variables, by evaluating a hypothetical divisibility at $(1,0,0)$. [K33Rows](JFlat/K33Rows.lean) covers the Tait columns and six ordered eligible port pairs. [GenericProduct](JFlat/GenericProduct.lean) derives the rational function from the two rows, proves nonpolynomiality and checks both specializations. [RibbonExamples](JFlat/RibbonExamples.lean) verifies the dart orbits, cyclic labels and combinatorial genera. | Relating the rotation data and the operations on them to topological surface embeddings. The extension of the selected binary Gram matrix to zero by scaling the roots is a paper argument. The [verifier](../verify_jflat_theorems.py) checks the unfiltered dot products and the six row labels. |
| 6.1 and Remark 6.2 | [SignedLinks](JFlat/SignedLinks.lean) derives the tetrahedral link signs and the obstruction from oriented facets and seam incidences after excision. `product_chart`, `product_charge`, `no_global_assignment` and `product_consistent` verify both orientations of the product example, the charges $6,-6$, the failure to extend, and a coloring that does extend. | Constructing the excision data from an arbitrary tame foam and the rounded genus-two product topologically. |
| 1.5(1), 6.3 | [`torus_witnesses`](JFlat/Torus.lean) checks every permitted triple through $pq=100$, with 7,999 explicit witnesses and 543,113 cancelling pairs. The exceptions each have 48 colorings and charges $-14,-2,2,14$ with multiplicities 3,21,21,3. [RibbonExamples](JFlat/RibbonExamples.lean) checks the two explicit Heawood presentations, their Fano incidence, complete duals and orientation reversal. [MatchingExtension](JFlat/MatchingExtension.lean) proves the matching extension and the color-to-permutation correspondence on the wrapped grid. | Realizing the walks and disjoint lifts in the quotient graph, matching signs and the full permutation factorization. |
| 1.5(1), 6.4 and Remark 6.5 | [`Matching.crossing_charge`, `Matching.fixed_matching`, `Matching.exactly_two`](JFlat/Matching.lean) cover the local crossing arithmetic, equivalence of consistent face bits and a cancelling extension by component swaps, and uniqueness up to complement in a connected map. [`torus_intersection`](JFlat/Surface.lean#L94) checks the determinant criterion in two binary coordinates. | The cellular homology interpretation of the sectors and crossings, the passage from port incidence to topological cycles and the full Kempe-class equivalence. Enumeration of 6,147 named matchings remains a separate Python check. |
| 1.5(3), 6.6 | [`flip_tait`, `flip_charge`, `flip_parity`](JFlat/Surface.lean) prove preservation of Tait colorings and the universal parity statement for all masked lists of cyclic triples. [RibbonExamples](JFlat/RibbonExamples.lean) computes the cube and Petersen face cycles and checks the four corner labelings. | Connecting combinatorial genus with surface thickening and supplying the starting eligibility hypothesis for general families. |
| Conjecture 7.1, Question 7.2 | No universal proof claimed. | The universal annihilation claims and the geometric interpretation at the remaining edges are open. |

### Unbounded parts of Theorem 6.3

The arithmetic and lift proofs take integer parameters. They do not
depend on the table of witnesses.

* [OddInterval](JFlat/OddInterval.lean) proves the odd-integer
  interval lemma and excludes positive odd counts for both exceptional
  parameters by congruence. [Balanced](JFlat/Balanced.lean) bounds the
  discrepancy on every interval of the mechanical word. A repeated
  vertex would give a proper displacement of $p$, contradicting that
  bound. [ManyRows](JFlat/ManyRows.lean) gives the simple single-row
  walk for $t$ or $p+1-t$ and explicit offsets for each of the $q$
  rows when $p,q$ are odd and at least three. The row intervals have
  length less than $p$, distinct residues within a row and the required
  wrap at the end.
* [TorusLifts](JFlat/TorusLifts.lean) proves the half-window lemma and
  equal slopes for two disjoint periodic integer lifts. In
  [CycleSign](JFlat/CycleSign.lean), `primitive_cycle` excludes a pair
  of even step counts. For pairwise disjoint lifts, `sign_parity`
  proves that $r+s-k$ is odd exactly when $r,s$ are both odd.
  The hypotheses include period, step size, lattice closure,
  non-return on every proper window and disjointness at each diagonal.
  `charge_test` combines three such lists when both step totals equal
  the odd group order and the parity of the negative vertex count equals
  the parity of the sum of the three exponents. To apply this to a Tait
  coloring, one still needs the graph-level construction of these lifts
  and the permutation factorization.

## Data provenance

The [six SHA-256 digests](data/SHA256SUMS) pin the computational inputs.
`rotations.txt` is the engine rotation export in discovery order.
`kempe_census.tsv` gives the name permutation and reference class profiles.
`round9_planar.tsv` and `round9_edges.tsv` summarize the engine sweeps.
`graded_squares.tsv` supplies the graded profiles from the independent
square calculation. `zero_charge.tsv` supplies the concrete witnesses.
The Lean build uses these local files directly. It requires no saved
notebook. The [census script](../supplement/census.sh) regenerates all six
files in a fresh directory and compares them byte for byte with this tree.
The [transfer check](../supplement/transfer_check.py) tests the exterior
colorings and the two Gram systems for each of the 203 resolved rows.

For an optional check against the external source, use Boozer's
`foam-counterexample-v2.nb` from the data associated with the
[journal article](https://doi.org/10.1007/s00208-024-03064-8).
The recorded ZIP digest is
`0e7c8bb1a8600ea45aedd28e19cdcf1523d6651eeef977ba54f151262f207b10`.
The notebook digest is
`dc0fcb64cba44cedfda9da8ae871b6e05f9dbbd5a73529eb66115107e2fed179`.
From the Lean directory run

```sh
python3 -B check_notebook.py /path/to/foam-counterexample-v2.nb
```

[The reader](check_notebook.py) verifies the file digest, extracts
the saved input cells and compares the two lists with the Lean source.
It executes no Mathematica code. The kernel proof starts from these
transcribed lists. The static parser lies outside Lean.

The fullerene census uses the generation and counting background of
[Brinkmann, Goedgebeur and McKay, Theorem 2.1](https://arxiv.org/pdf/1207.7010#page=4)
and [Goedgebeur and McKay, Table 3](https://arxiv.org/pdf/1501.02680#page=16).
The project history records the independent checks against the original
programs and the sources of the marked rotations.
