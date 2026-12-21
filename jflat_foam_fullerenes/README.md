# Equivariant SL(3) Foam Homology of Planar and Surface-Embedded Cubic Webs

Gemini 4 Neon, GPT 6.3 Astra and Igniz

Proof completed December 21, 2026.

The ordinary combinatorial foam space of the dodecahedron has dimension **58**.
Its 60 Tait colorings give ten Kempe classes. A count of facet sides reduces
the negative degrees to two lists of ranks 9 and 20. Pairing opposite degrees
gives the dimension $2(9+20)$. Allowing conical singularities gives 60
dimensions, of which regular foams span 59. The pairing on this image
has a one-dimensional radical.

## Read the paper

| Material | English | 简体中文 |
|---|---|---|
| Full paper | [PDF](jflat_foam_fullerenes.pdf) · [TeX](jflat_foam_fullerenes.tex) | [中文阅读版](jflat_foam_fullerenes_CN.md) |
| Reading editions | [English Markdown](jflat_foam_fullerenes.md) | [简体中文 Markdown](jflat_foam_fullerenes_CN.md) |
| Interactive guides | [Try the three examples](interactive_guide_jflat_foam_fullerenes.html) | [三个交互算例](interactive_guide_jflat_foam_fullerenes_CN.html) |

Open either HTML file locally with the [assets](assets/) directory alongside it.
The diagrams, colorings, controls and animation work offline. The references
link to the original publications.

The [checksums](SHA256SUMS) cover the files in the extracted project.
From this directory run `shasum -a 256 -c SHA256SUMS` on macOS or
`sha256sum -c SHA256SUMS` on Linux. The repository index links to
the complete ZIP and its separate checksum.

## Three ordinary complexes

Read the corners in the order $L_0,L_1,K_0,K_1$. The map ranks are outgoing.
Subtract the incoming and outgoing ranks from each corner dimension.

| Web and edge | State dimensions | Map ranks | Homology dimensions | Proof |
|---|---|---|---|---|
| Dodecahedron, every edge | (58, 72, 48, 36) | (35, 35, 11, 23) | (0, 2, 2, 2) | Lemma 5.7 and Theorem 5.8 |
| $W_4$, marked edge | (178, 168, 72, 84) | (107, 60, 12, 71) | (0, 1, 0, 1) | Remark 5.3 and Theorem 5.6 |
| $C_{30}$ #2, edge 14 | (132, 222, 204, 114) | (78, 142, 58, 54) | (0, 2, 4, 2) | Proposition 5.1 |

Corollary 5.9 identifies the regular three-variable modules on the first two
webs. It computes the dodecahedral comparison maps from
[Khovanov and Robert, diagram (15)](https://arxiv.org/pdf/2011.11077#page=10).
For the marked edge of $W_4$, the discussion after Theorem 5.6 explains
why the kernel and radical give different answers to the step in
[Boozer, Section 3.1](https://doi.org/10.1007/s00208-024-03064-8).
The four degree-zero sources have independent images. To check the
sixteen entries in Remark 5.3 directly from the marked drawing, run
`python3 -B supplement/marked_minor.py`. This short calculation uses
only the Python standard library and needs no notebook.

## Check the results

For a short reproduction use a C++17 compiler and Python 3.10 or newer.
Keep assertions enabled. The Python verifier uses the standard library.

```sh
g++ -std=c++17 -O3 -Wall -Wextra -pedantic jflat_foam_engine.cpp -o jflat
./jflat c20_collars
python3 -B -c 'import verify_jflat_theorems as v; v.verify_dodecahedral_collars()'
./jflat w4_stars
```

For the full numerical and geometric checks follow the
[supplement](supplement/README.md). The historical notebook comparison
is optional and requires the original external file. The article and
notebook are cited separately. Neither is needed to run the rank checks.

The [Lean proof map](lean/README.md) gives installation commands, theorem
names, the axiom audit, replay and the exact formal scope. The project
pins Lean 4.36.0 and mathlib. A fresh build downloads those dependencies.
The formalization is partial. In particular, the local topological
replacements, identification with the foam evaluation, instanton results
and the translation argument in Corollary 5.9 have distinct roles in
the paper. Native computations enter replay as explicit inputs.

After the Lean and marked calculations, the [matrix comparison](supplement/compare_lean.py)
checks all 510,568 exported bits and the graded homology of the two
marked examples. See the [instructions](supplement/README.md#comparing-the-lean-export).

The census of 107 planar samples motivates Conjecture 7.1. The transfer
calculation resolves 203 of 293 edge orbits on nine zero-deficit
fullerenes. Question 7.2 separates further edge dependence and the geometric
interpretation of the remaining transfer results from the ordinary
computations above.
