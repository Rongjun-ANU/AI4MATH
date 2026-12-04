# AI4MATH

AI4MATH collects experimental mathematics research developed with AI. Each project provides its manuscript, computational checks and Lean verification scope.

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
