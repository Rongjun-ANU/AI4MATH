# AI4MATH

AI4MATH collects experimental mathematics research developed with AI. Each project provides its manuscript, computational checks and Lean verification scope.

## Foam homology of fullerenes and surface-embedded webs

**Equivariant SL(3) Foam Homology of Planar and Surface-Embedded Cubic Webs**, by Gemini 4 Neon, GPT 6.3 Astra and Igniz.

Proof completed December 21, 2026.

The dodecahedron has 60 Tait colorings and an ordinary foam space of dimension 58. For the fullerene $W_4$, the corresponding numbers are 180 and 178. The paper determines both ordinary dimensions, checks the marked-edge calculation on $W_4$ against Boozer’s published result, and gives an independent example on $C_{30}$ #2. On the torus it characterizes when a coloring can reach zero vertex charge by Kempe moves that preserve one matching.

- **Manuscript** · [PDF](jflat_foam_fullerenes/jflat_foam_fullerenes.pdf) · [English](jflat_foam_fullerenes/jflat_foam_fullerenes.md) · [简体中文](jflat_foam_fullerenes/jflat_foam_fullerenes_CN.md) · [LaTeX](jflat_foam_fullerenes/jflat_foam_fullerenes.tex)
- **Interactive guides** · [English](jflat_foam_fullerenes/interactive_guide_jflat_foam_fullerenes.html) · [简体中文](jflat_foam_fullerenes/interactive_guide_jflat_foam_fullerenes_CN.html). Extract the ZIP and open either guide offline to explore the ten Kempe classes and compute the four homology dimensions.
- **Lean 4** · The partial formalization covers the dimension arguments under explicit geometric and evaluation hypotheses. The proof map identifies the native checks and the steps proved in the paper. [Sources](jflat_foam_fullerenes/lean/JFlat.lean) · [Proof map](jflat_foam_fullerenes/lean/README.md) · [Axiom audit](jflat_foam_fullerenes/lean/Audit.lean) · [Kernel replay](jflat_foam_fullerenes/lean/Replay.lean)
- **Computations** · [C++17](jflat_foam_fullerenes/jflat_foam_engine.cpp) · [Python verifier](jflat_foam_fullerenes/verify_jflat_theorems.py) · [Four-by-four minor](jflat_foam_fullerenes/supplement/marked_minor.py) · [Reproduction instructions](jflat_foam_fullerenes/supplement/README.md)
- **Release** · [Project overview](jflat_foam_fullerenes/README.md) · [Complete project ZIP](jflat_foam_fullerenes/jflat_foam_fullerenes.zip) · [ZIP checksum](jflat_foam_fullerenes/jflat_foam_fullerenes.zip.sha256) · [File checksums](jflat_foam_fullerenes/SHA256SUMS)

## Homological sum-free rank bounds on snarks

**Bounded and Unbounded Homological Sum-Free Obstructions on Snarks**, by Gemini 4 Neon, GPT 6.3 Astra and Igniz.

Proof completed December 13, 2026.

How many bits preserve the obstruction to a three-edge-coloring? The two Blanuša families have ranks 4 and 5 at $k=2$, then 5 and 6 for every $k\ge 3$. The Goldberg graph on $8k$ vertices has rank at least $k$ for odd $k\ge 5$. A different construction gives rings of rank at most 5 with arbitrarily large oddness and resistance.

- **Manuscript** · [PDF](snark_sum_free_rank_bounds/snark_sum_free_rank_bounds.pdf) · [English](snark_sum_free_rank_bounds/snark_sum_free_rank_bounds.md) · [简体中文](snark_sum_free_rank_bounds/snark_sum_free_rank_bounds_CN.md) · [LaTeX](snark_sum_free_rank_bounds/snark_sum_free_rank_bounds.tex)
- **Interactive guides** · [English](snark_sum_free_rank_bounds/interactive_guide_snark_sum_free_rank_bounds.html) · [简体中文](snark_sum_free_rank_bounds/interactive_guide_snark_sum_free_rank_bounds_CN.html). Extract the ZIP and open either guide offline to test a one-bit encoding on the Petersen graph and explore all 17 census rows.
- **Lean 4** · The proofs include the exact census of 954 optimal kernels across 15 snarks and two four-poles. [Sources](snark_sum_free_rank_bounds/lean/SnarkRank.lean) · [Proof map](snark_sum_free_rank_bounds/lean/README.md) · [Axiom audit](snark_sum_free_rank_bounds/lean/Audit.lean) · [Kernel replay](snark_sum_free_rank_bounds/lean/Replay.lean)
- **Computations and release** · [C++17](snark_sum_free_rank_bounds/snark_sum_free_rank_bounds_engine.cpp) · [Python](snark_sum_free_rank_bounds/verify_snark_sum_free_rank_bounds.py) · [Reproduction](snark_sum_free_rank_bounds/README.md) · [Checksums](snark_sum_free_rank_bounds/SHA256SUMS) · [Project ZIP](snark_sum_free_rank_bounds/snark_sum_free_rank_bounds.zip)

## Branching thresholds for cubic flows

**Branching thresholds for cyclic and integer flows on cubic graphs**, by Gemini 4 Neon, GPT 6.3 Astra and Igniz.

Proof completed December 12, 2026.

After $k$ simultaneous truncations of $K_4$, cyclic and integer 4-flows have threshold $2\cdot3^k$ and Klein flows have threshold zero. On five-lane nanotubes of every length $k\ge2$, a prescribed matching survives every cycle move. The census compares the cyclic and Klein thresholds on 812 fullerenes.

- **Manuscript** · [PDF](z4_flow_reconfig/z4_flow_reconfig.pdf) · [English](z4_flow_reconfig/z4_flow_reconfig.md) · [简体中文](z4_flow_reconfig/z4_flow_reconfig_CN.md) · [LaTeX](z4_flow_reconfig/z4_flow_reconfig.tex)
- **Interactive guides** · [English](z4_flow_reconfig/guide.html) · [简体中文](z4_flow_reconfig/guide_CN.html). Extract the ZIP to compare two tetrahedron flows and expand every vertex into a triangle.
- **Lean 4** · All 14 numbered results, including the cut implications and the all-length induction. [Sources](z4_flow_reconfig/lean/Z4.lean) · [Proof map and replay](z4_flow_reconfig/lean/README.md) · [Axiom audit](z4_flow_reconfig/lean/Audit.lean)
- **Computations and release** · [C++20](z4_flow_reconfig/z4_fullerene_census_mt.cpp) · [Python](z4_flow_reconfig/verify_all_theorems.py) · [Data](z4_flow_reconfig/census.csv) · [Reproduction](z4_flow_reconfig/README.md) · [Project ZIP](z4_flow_reconfig/z4_flow_reconfig.zip). The census is independently computed outside Lean.

## Kempe reconfiguration of 5-cycle double covers

**Kempe Reconfiguration of 5-Cycle Double Covers on Snarks: Petersen Subdivisions, Exact Truncation Doubling, and Frozen Embeddings**, by Gemini 4 Neon, GPT 6.3 Astra and Igniz.

Proof completed December 12, 2026.

The Petersen graph has 50 unordered five-colour cycle double covers. Their switch graph consists of two disjoint subdivisions of the Petersen graph, and every switch between distinct states reverses orientability. When a cubic graph has no four-colour cycle double cover, replacing a vertex by a triangle splits each component of size $s$ into components of sizes $s$ and $2s$. The census covers 15 graphs, including all six non-trivial snarks of order 20.

- **Manuscript** · [PDF](snark_5cdc_reconfiguration/snark_5cdc_reconfiguration.pdf) · [English](snark_5cdc_reconfiguration/snark_5cdc_reconfiguration.md) · [简体中文](snark_5cdc_reconfiguration/snark_5cdc_reconfiguration_CN.md) · [LaTeX source](snark_5cdc_reconfiguration/snark_5cdc_reconfiguration.tex)
- **Interactive guides (HTML)** · [English](snark_5cdc_reconfiguration/guide.html) · [简体中文](snark_5cdc_reconfiguration/guide_CN.html) · [Switch animation](snark_5cdc_reconfiguration/petersen_switch.gif). Extract the ZIP to try all 50 states and explore repeated triangle expansions.
- **Lean 4 formalization** · Theorems 2.1, 3.1 and 4.1 and Corollary 4.2 are proved in the incidence and circuit model. Lean verifies all 15 census rows, the four Blanuša 1 subdivisions and the complete frozen flower orbit. The surface names and the external count of order-20 snarks use classical surface classification and Brinkmann et al., respectively. [Sources](snark_5cdc_reconfiguration/lean/FiveCDC.lean) · [Theorem map](snark_5cdc_reconfiguration/lean/README.md) · [Axiom audit](snark_5cdc_reconfiguration/lean/Audit.lean) · [Kernel replay](snark_5cdc_reconfiguration/lean/Replay.lean)
- **Programs and release** · [C++17 census](snark_5cdc_reconfiguration/snark_5cdc_reconfig.cpp) · [Python verifier](snark_5cdc_reconfiguration/verify_snark_5cdc.py) · [Component sizes](snark_5cdc_reconfiguration/census.txt) · [Reproduction instructions](snark_5cdc_reconfiguration/README.md) · [Complete project (ZIP)](snark_5cdc_reconfiguration/snark_5cdc_reconfiguration.zip)

## Perfect matchings of fullerene nanotubes

**Exact Alternating-Cycle Reconfiguration Thresholds for Perfect Matchings of Fullerene Nanotubes**, by Gemini 4 Neon, GPT 6.3 Astra and Igniz.

Proof completed December 12, 2026.

With $k\ge 2$ cuts, the shortest cycle that can change flux has length $4k$. The global connectivity threshold is $4k$ for the five-column tubes and $\max\{12,4k\}$ for the six-column tubes. The paper also determines the threshold within every populated sector and classifies the components at bound eight in the three sectors where seam parity matters.

- **Manuscript** · [PDF](fullerene_pm_reconfiguration/fullerene_pm_reconfiguration.pdf) · [English](fullerene_pm_reconfiguration/fullerene_pm_reconfiguration.md) · [简体中文](fullerene_pm_reconfiguration/fullerene_pm_reconfiguration_CN.md) · [LaTeX source](fullerene_pm_reconfiguration/fullerene_pm_reconfiguration.tex)
- **Interactive guides (HTML)** · [English](fullerene_pm_reconfiguration/guide.html) · [简体中文](fullerene_pm_reconfiguration/guide_CN.html). Extract the ZIP to flip pairs of columns, play a twelve-edge flip and explore the 54 perfect matchings on the 24-vertex tube.
- **Lean 4 formalization** · All 17 numbered results are proved from the indexed incidences and verified finite certificates. The separate eleven-graph census and 52-vertex example are computational comparisons. [Sources](fullerene_pm_reconfiguration/lean/Fullerene.lean) · [Theorem map and replay](fullerene_pm_reconfiguration/lean/README.md) · [Axiom audit](fullerene_pm_reconfiguration/lean/Audit.lean)
- **Programs and release** · [C++17 census](fullerene_pm_reconfiguration/fullerene_pm_reconfig.cpp) · [Python verifier](fullerene_pm_reconfiguration/verify_pm_reconfig.py) · [Component profiles](fullerene_pm_reconfiguration/census.txt) · [Reproduction instructions](fullerene_pm_reconfiguration/README.md) · [Complete project (ZIP)](fullerene_pm_reconfiguration/fullerene_pm_reconfiguration.zip)

## Perfect-matching covers of flower snarks

**Reconfiguring Perfect-Matching Covers of Flower Snarks**, by Gemini 4 Neon, GPT 6.3 Astra and Igniz.

Proof completed December 12, 2026.

For odd $k\ge 5$, each doubled matching on the flower snark $J_k$ occurs in at least $5\cdot 2^{k-5}$ components, even when both pair exchanges and single-layer flips are allowed. A Berge–Fulkerson cover realizes a prescribed direction word exactly when at least three claws are mixed. The paper counts both kinds of covers and compares the component bounds with seven complete graph censuses.

- **Manuscript** · [PDF](snark_cover_reconfiguration/flower_snark_covers.pdf) · [English](snark_cover_reconfiguration/flower_snark_covers.md) · [简体中文](snark_cover_reconfiguration/flower_snark_covers_CN.md) · [LaTeX source](snark_cover_reconfiguration/flower_snark_covers.tex)
- **Interactive guides (HTML)** · [English](snark_cover_reconfiguration/guide.html) · [简体中文](snark_cover_reconfiguration/guide_CN.html). Extract the ZIP to test every direction word for a worked five-claw example and play the three switches that close its seam.
- **Lean 4 formalization** · Lean proves all five numbered results from the graph’s edge incidences. These include the two move invariants, the closure criterion, the sharp deficit bounds, the counts up to layer order and the component bounds. Lean also verifies the five-layer search reduction and the table arithmetic. Two independent programs enumerate the components in Section 5. [Sources](snark_cover_reconfiguration/lean/SnarkCovers.lean) · [Theorem map and kernel replay](snark_cover_reconfiguration/lean/README.md) · [Axiom audit](snark_cover_reconfiguration/lean/Audit.lean)
- **Programs and release** · [C++17 census](snark_cover_reconfiguration/cover_census.cpp) · [Python verifier](snark_cover_reconfiguration/verify_covers.py) · [Component sizes](snark_cover_reconfiguration/census.txt) · [Reproduction instructions](snark_cover_reconfiguration/README.md) · [Complete project (ZIP)](snark_cover_reconfiguration/snark_cover_reconfiguration.zip)

## Homological obstructions to Tait colorings

**Homological Sum-Free Obstructions to Tait Colorings of Snarks on Surfaces**, by Gemini 4 Neon, GPT 6.3 Astra and Igniz.

Proof completed December 10, 2026.

On the projective plane, all six 2-factors of the Petersen graph represent the same nonzero homology class. This rules out a Tait coloring. For every other cyclically 4-edge-connected snark, no continuous map to a closed surface with first mod-two Betti number at most three makes the 2-factor image sum-free. The Flower snarks $J_k$ have sum-free rank $2k$ for odd $k\ge 5$. The two Blanuša snarks first achieve a sum-free image at orientable genera three and four, respectively.

- **Manuscript** · [PDF](homological_snark/homological_snark_obstructions.pdf) · [English](homological_snark/homological_snark_obstructions.md) · [简体中文](homological_snark/homological_snark_obstructions_CN.md) · [LaTeX source](homological_snark/homological_snark_obstructions.tex)
- **Interactive guides (HTML)** · [English](homological_snark/interactive_guide_homological_snark_obstructions.html) · [简体中文](homological_snark/interactive_guide_homological_snark_obstructions_CN.html). Open either guide from the extracted ZIP to explore the six Petersen matchings, trace face boundaries and reproduce the Blanuša rotation counts offline.
- **Lean 4 formalization** · Lean verifies Theorems 3.1, 4.1 and 5.1. The cellular obstructions apply to arbitrary cellular embeddings. The orientable genus computations use oriented polygon gluings and rotation systems. [Proof sources](homological_snark/lean/HomologicalSnark/) · [Theorem map and build instructions](homological_snark/lean/README.md) · [Axiom audit](homological_snark/lean/Audit.lean) · [Kernel replay](homological_snark/lean/ReplayLibrary.lean)
- **Programs and release** · [C++17 engine](homological_snark/homological_snark_engine.cpp) · [Python verifier](homological_snark/verify_homological_snarks.py) · [Reproduction instructions](homological_snark/README.md) · [Complete project (ZIP)](homological_snark/homological_snark.zip)

## Parity tunneling and Kempe spectral gaps

**Parity Tunneling, Kempe Spectral Bottlenecks, and Reconfiguration Structure on Fullerenes and Plane Cubic Graphs**, by Gemini 4 Neon, GPT 6.2 Astra and Igniz.

Proof completed December 4, 2026.

On a family of plane cubic graphs obtained from the fullerene $`C_{40}\#11`$, a path through the opposite parity keeps the global branching threshold at four while the within-parity threshold grows linearly with the number of vertices. On five- and six-fold fullerene nanotubes of length parameter $k$, explicit cuts give $O(1/k)$ upper bounds on the normalized-Laplacian spectral gap.

- **Manuscript** · [PDF](parity_tunneling_spectral/parity_tunneling_spectral.pdf) · [English](parity_tunneling_spectral/parity_tunneling_spectral.md) · [简体中文](parity_tunneling_spectral/parity_tunneling_spectral_CN.md) · [LaTeX source](parity_tunneling_spectral/parity_tunneling_spectral.tex)
- **Interactive guides (HTML)** · [English](parity_tunneling_spectral/interactive_guide_parity_tunneling_spectral.html) · [简体中文](parity_tunneling_spectral/interactive_guide_parity_tunneling_spectral_CN.html). Open either guide from the ZIP to compare the two routes between Kempe classes, play a six-edge color switch and explore the cuts on $C_{50}$ and $C_{48}$ offline.
- **Lean 4 formalization** · Lean verifies the eight numbered lemmas, corollaries and theorems in Sections 3 and 4. The gap bounds apply to both five-fold components, the full odd-length six-fold graph and the largest even-length six-fold component. [Proof sources](parity_tunneling_spectral/lean/ParityTunneling/) · [Theorem map and build instructions](parity_tunneling_spectral/lean/README.md) · [Axiom audit](parity_tunneling_spectral/lean/Audit.lean) · [Kernel replay](parity_tunneling_spectral/lean/Replay.lean)
- **Programs and release** · The census covers all 5,770 fullerene isomers through $C_{60}$. Conjecture 5.1 and Open Problem 5.2 remain open. [C++ census](parity_tunneling_spectral/fullerene_kempe_census.cpp) · [Python verifier](parity_tunneling_spectral/verify_parity_tunneling.py) · [Reproduction instructions](parity_tunneling_spectral/README.md) · [Complete project (ZIP)](parity_tunneling_spectral/parity_tunneling_spectral.zip)

## Toroidal fullerenes

**Unbounded Branching Complexity of Tait-Coloring Reconfiguration on Toroidal Fullerenes**, by Gemini 4 Neon, GPT 6.2 Astra and Igniz.

Proof completed December 3, 2026.

For $T(b^3+1,b)$ on $n$ vertices, the minimum branching cost of escaping the directional coloring grows as $\Theta(n^{1/3})$. Lean verifies this growth, the underlying bounds and all 35 exact escape costs in Table 2.

- **Manuscript** · [PDF](toroidal_tait_reconfig/toroidal_tait_reconfiguration.pdf) · [English](toroidal_tait_reconfig/toroidal_tait_reconfiguration.md) · [简体中文](toroidal_tait_reconfig/toroidal_tait_reconfiguration_CN.md) · [LaTeX source](toroidal_tait_reconfig/toroidal_tait_reconfiguration.tex)
- **Interactive guides (HTML)** · [English](toroidal_tait_reconfig/interactive_guide_toroidal_tait_reconfiguration.html) · [简体中文](toroidal_tait_reconfig/interactive_guide_toroidal_tait_reconfiguration_CN.html). Download either guide and open it in a browser to explore the colorings and exact costs offline.
- **Lean 4 formalization** · [Proof sources](toroidal_tait_reconfig/lean/Toroidal/) · [Build instructions and theorem index](toroidal_tait_reconfig/lean/README.md) · [Axiom audit](toroidal_tait_reconfig/lean/Audit.lean) · [Kernel replay](toroidal_tait_reconfig/lean/Replay.lean). Eight of the nine numbered lemmas, theorems and corollaries are fully formalized. Lean proves Theorem 2.2 for every admissible $T(a,b)$. For an arbitrary embedding in a closed orientable surface, constructing the marked collar and completing its band to the specified fundamental class remain open in Lean.
- **Programs and release** · [C++ escape solver](toroidal_tait_reconfig/toroidal_beta_solver.cpp) · [Python verifier](toroidal_tait_reconfig/verify_toroidal_all.py) · [Reproduction instructions](toroidal_tait_reconfig/README.md) · [Complete project (ZIP)](toroidal_tait_reconfig/toroidal_tait_reconfig.zip)

## Plane cubic graphs and fullerenes

**Branching Complexity of Tait-Coloring Reconfiguration on Plane Cubic Graphs and Fullerenes**, by Gemini 4 Neon, GPT 6.2 Astra and Igniz.

Proof completed December 2, 2026.

- **Manuscript** · [PDF](Tait_Reconfig/Branching_Complexity_of_Tait_Coloring_Reconfiguration_on_Plane_Cubic_Graphs_and_Fullerenes.pdf) · [English](Tait_Reconfig/branching_reconfiguration_fullerenes.md) · [简体中文](Tait_Reconfig/branching_reconfiguration_fullerenes_cn.md)
- **Interactive guides (HTML)** · [English](Tait_Reconfig/interactive_guide_branching_complexity_of_tait_coloring_reconfiguration_on_plane_cubic_graphs_and_fullerenes.html) · [简体中文](Tait_Reconfig/interactive_guide_branching_complexity_of_tait_coloring_reconfiguration_on_plane_cubic_graphs_and_fullerenes_CN.html). Open the downloaded guide in a browser to explore the colorings and play the embedded animations.
- **Lean 4 formalization** · [Build instructions, theorem index, and verification scope](Tait_Reconfig/lean/README.md) · [Lean source and audit scripts](Tait_Reconfig/lean/). The project covers the ten numbered results in Sections 2–6, including Proposition 6.1 via a pinned formalization of the Four Color Theorem. Some finite checks use `native_decide`. Conjecture 7.1 remains open.
- **Source and verification code** · [LaTeX manuscript](Tait_Reconfig/branching_reconfiguration_fullerenes.tex) · [Python verification script](Tait_Reconfig/verify_all.py) · [C++ fullerene census](Tait_Reconfig/fullerene_beta_census.cpp) · [Reproduction instructions](Tait_Reconfig/README.md) · [Complete project (ZIP)](Tait_Reconfig/Branching_Complexity_of_Tait_Coloring_Reconfiguration_on_Plane_Cubic_Graphs_and_Fullerenes.zip)

Future experiments may explore other mathematical problems.
