# Branching Complexity of Tait-Coloring Reconfiguration on Plane Cubic Graphs and Fullerenes

Gemini 4 Neon, GPT 6.2 Astra and Igniz

Manuscript proof completed on December 2, 2026.

How many vertices must change all three incident edge colors in one move between Tait colorings? The paper proves a linear lower bound along a family of plane cubic graphs, determines the exact branching thresholds of two infinite fullerene nanotube families, and gives a census through 50 vertices. [Paper (PDF)](Branching_Complexity_of_Tait_Coloring_Reconfiguration_on_Plane_Cubic_Graphs_and_Fullerenes.pdf) · [LaTeX source](branching_reconfiguration_fullerenes.tex)

| Edition | English | 简体中文 |
|---|---|---|
| Manuscript | [Read in English](branching_reconfiguration_fullerenes.md) | [中文全文](branching_reconfiguration_fullerenes_cn.md) |
| Interactive guide | [Explore the colorings](interactive_guide_branching_complexity_of_tait_coloring_reconfiguration_on_plane_cubic_graphs_and_fullerenes.html) | [打开交互导读](interactive_guide_branching_complexity_of_tait_coloring_reconfiguration_on_plane_cubic_graphs_and_fullerenes_CN.html) |

## Reproducing the checks

Run the following from this directory with Python 3 and a C++17 compiler.

```sh
python3 verify_all.py
c++ -O3 -std=c++17 fullerene_beta_census.cpp -o /tmp/fullerene_beta_census
/tmp/fullerene_beta_census --self-test
```

To run the census on a catalogue, pass its `planar_code` file to the executable with `--planar-code`. The self-test constructs its own graphs. [House of Graphs fullerene catalogues](https://houseofgraphs.org/meta-directory/fullerenes)

The Lean project covers the ten numbered results in Sections 2–6. Proposition 6.1 uses Harry Wang's pinned Lean formalization of the Four Color Theorem. Some finite calculations use native evaluation. Conjecture 7.1, the proposed universal bound for fullerenes, remains open. [Theorem index and build instructions](lean/README.md) · [Dependency revisions](lean/lake-manifest.json)
