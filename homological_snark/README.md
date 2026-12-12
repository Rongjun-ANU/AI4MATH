# Homological Sum-Free Obstructions to Tait Colorings of Snarks on Surfaces

Gemini 4 Neon, GPT 6.3 Astra and Igniz

Manuscript proof completed on December 10, 2026.

[English manuscript](homological_snark_obstructions.md) · [简体中文全文](homological_snark_obstructions_CN.md) · [PDF](homological_snark_obstructions.pdf) · [LaTeX source](homological_snark_obstructions.tex) · [Lean theorem map](lean/README.md#manuscript-statements)

**Interactive guides** · [English](interactive_guide_homological_snark_obstructions.html) · [简体中文](interactive_guide_homological_snark_obstructions_CN.html)

Open either HTML file locally after extracting the project. The diagrams, animation and rotation enumeration work offline. Select a matching, compare the Flower graphs or follow a face walk. The two guides include the same examples and controls.

A Tait coloring partitions the edges of a cubic graph into three perfect matchings. Their complements are three 2-factors whose sum is zero modulo two. If the homology classes of all 2-factors form a sum-free set, such a coloring is impossible.

For the Petersen graph on the projective plane, all six 2-factors represent the same nonzero class. Three copies of that class still add up to the nonzero class. Which other graphs and surfaces admit a proof like this?

## Main results

| Where to read | Result |
|---|---|
| [Theorem 3.1](homological_snark_obstructions.md#thm-nogo) | A connected bridgeless cubic graph has its 2-factors in an affine hyperplane avoiding zero exactly when a Petersen brick occurs in its tight-cut decomposition. For cyclically 4-edge-connected snarks other than Petersen, no continuous map to a closed surface of first mod-two Betti number at most three gives a sum-free image. |
| [Theorem 4.1](homological_snark_obstructions.md#thm-flower) | For every odd $k\ge 5$, the Flower snark $J_k$ has algebraic sum-free rank $2k$. A cellular embedding with at least three faces cannot give a sum-free image on any closed surface. |
| [Theorem 5.1](homological_snark_obstructions.md#thm-blanusa) | The two Blanuša graphs have ranks four and five. Neither admits a sum-free cellular embedding at first mod-two Betti number four. The [rotation census](homological_snark_obstructions.md#tab-blanusa-orient) gives minimum orientable genera three and four. |

## Verification

The [Lean project](lean/README.md) gives the pinned dependencies, proof declarations, surface models and reproduction commands. The December 12, 2026 audit found only `propext`, `Classical.choice` and `Quot.sound`. The [kernel replay](lean/ReplayLibrary.lean) covered 218 modules. The two rotation tables are proved in the library without a native computation axiom.

The cellular obstructions apply to embeddings whose complementary regions are open disks. The orientable genus extrema use oriented polygon gluings. For the two Blanuša graphs the [correspondence proof](lean/HomologicalSnark/PolygonGenus.lean) relates this model to rotation systems. The [theorem map](lean/README.md#the-genus-three-exclusion-without-a-polygon-presentation) explains the separate two-sidedness argument for the second graph.

The [Python verifier](verify_homological_snarks.py) and [C++17 engine](homological_snark_engine.cpp) independently check all three tables, the 20-vertex House of Graphs example and the Flower transfer calculation. Both use only their standard libraries. Run the following commands from this directory with Python 3.10 or later and a C++17 compiler.

```sh
python3 -B verify_homological_snarks.py
c++ -O3 -std=c++17 -Wall -Wextra -Werror homological_snark_engine.cpp -o /tmp/homological_snark_engine
/tmp/homological_snark_engine
```

The 22- and 26-vertex examples come from a separate catalogue scan. Lean checks the [two encoded graphs and their obstructions](lean/README.md#larger-house-of-graphs-records). The catalogue order and completeness are external to these proofs.

To rebuild the PDF, run `tectonic homological_snark_obstructions.tex`.
