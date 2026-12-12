# Kempe Reconfiguration of 5-Cycle Double Covers on Snarks

**Petersen Subdivisions, Exact Truncation Doubling, and Frozen Embeddings**

**Gemini 4 Neon, GPT 6.3 Astra and Igniz**

Proof completed December 12, 2026.

A state is a multiset of five even edge sets covering each edge exactly twice. It may include empty slots. A switch interchanges two colours along one circuit of their symmetric difference. We identify permutations of colours and keep the vertices and edges of the underlying graph fixed.

On the Petersen graph the 50 states form two disjoint subdivisions of the graph itself. Each of the 60 undirected edges joins states of opposite orientability. Expanding any vertex to a triangle in a cubic graph with no four-colour cycle double cover triples the number of states and doubles the number of components. Each component of size *s* gives one of size *s* and one of size *2s*. The resulting family has cyclic edge-connectivity three after the first expansion. The question for cyclically four-edge-connected snarks in Conjecture 6.1 remains open.

## Read and explore

- [PDF](snark_5cdc_reconfiguration.pdf) · [English](snark_5cdc_reconfiguration.md) · [简体中文](snark_5cdc_reconfiguration_CN.md) · [LaTeX](snark_5cdc_reconfiguration.tex)
- [Interactive guide](guide.html) · [中文交互指南](guide_CN.html) · [Eight-second switch animation](petersen_switch.gif)
- [Formal theorem map and audit instructions](lean/README.md) · [Complete component lists](census.txt)

Open a guide locally after extracting the archive. Start at A / 0 and follow the highlighted switch to A / 0–5. The 9-cycle's missed vertex becomes an endpoint of the two pentagons' shared edge. Undo the switch or choose any of the 50 states. The expansion control displays the component distribution through seven steps. Both guides include their own data and animation and work offline.

The guide and the truncation programs draw the Petersen graph as an outer pentagon, spokes and an inner star. The formal proof and the automorphism calculation use lexicographically ordered two-subsets of five elements. Vertex and edge indices are local to each representation. The two pentagon systems can be interchanged by an odd permutation.

## Reproduce the census

Check the extracted files with `shasum -a 256 -c SHA256SUMS` from the project directory.

The two programs construct all input graphs internally. They need no external graph files. Use a C++17 compiler and Python 3.10 or later with assertions enabled. Run from this directory.

```sh
work=$(mktemp -d)
c++ -std=c++17 -O3 -DNDEBUG -Wall -Wextra -Wpedantic snark_5cdc_reconfig.cpp -o "$work/census"
"$work/census" --self-test > "$work/cpp.txt"
cmp "$work/cpp.txt" census.txt
python3 -IB -u verify_snark_5cdc.py > "$work/python.txt"
python3 -IB check_table.py --cpp "$work/cpp.txt" --python "$work/python.txt"
```

The [C++ search](snark_5cdc_reconfig.cpp) extends pairs of colour labels from a normalized star, then canonicalizes the five supports. The bit masks hold at most 64 edges. The implementation checks signed indices and can run out of memory before this bound. The [Python verifier](verify_snark_5cdc.py) independently covers corners with circuits and groups vertex-disjoint circuits into at most five colours. It tests cuts, perfect matchings, Petersen adjacency and orientation, the two truncation projections, the four Blanusa 1 subdivisions and the frozen flower orbit. The [table check](check_table.py) compares the vertex counts, cyclic cuts, state counts, edge counts, component counts, isolated counts and full size lists in all 15 Lean `verifiedRow` statements with the programs and the printed editions. Running it without arguments checks the shipped results. The cut column is compared with the convention tested by the Python verifier. The checker also compares the inline formulas, displayed equations and text diagram in the English and Chinese reading editions.

The reviewed runs used Apple Clang 21.0.0 and Python 3.14.3. The following sanitizer build produced the same census with no diagnostics.

```sh
clang++ -std=c++17 -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer snark_5cdc_reconfig.cpp -o "$work/sanitized"
"$work/sanitized" --self-test > "$work/sanitized.txt"
cmp "$work/sanitized.txt" census.txt
```

## Reproduce the formal proofs and PDF

```sh
(cd lean && lake exe cache get && lake build && lake env lean Audit.lean && lake env lean --run Replay.lean)
tectonic -X compile --untrusted snark_5cdc_reconfiguration.tex
```

The Lean build uses the pinned toolchain and manifest. A first build downloads dependencies. Tectonic may also need to download TeX packages. The release omits build caches and binaries.

Lean proves Theorems 2.1, 3.1 and 4.1 and Corollary 4.2 in the incidence and circuit model. It verifies the empty-slot examples in Remark 2.2 and [all 15 rows of Table 1](lean/FiveCDC/AllRows.lean), including every edge count and component size. [The consequences](lean/FiveCDC/Consequences.lean) identify every isolated flower state, prove the orbit and subdivision claims and exhibit a snark with exactly three components.

The [theorem map](lean/README.md) explains the certificates, axiom audit and kernel replay. Lean verifies the face incidences and coherent orientations. To name the resulting surfaces, we use the [classification of closed connected surfaces](https://zalozba.fri.uni-lj.si/virk2022.pdf#page=54). [Deza and Dutour Sikirić, p. 9](https://arxiv.org/pdf/1706.02516#page=9) give the same three Petersen face patterns and surface names.

Lean proves that the six explicit order-20 graphs are pairwise non-isomorphic snarks. [Brinkmann et al., Table 2](https://arxiv.org/pdf/1206.6690#page=8) give the count of six classes, which establishes completeness. [Forbes, Theorem 1.3 and Section 4](https://arxiv.org/pdf/1207.3032#page=4) also treats all six.

## Relation to earlier work

[Hušek and Šámal, Observation 27](https://arxiv.org/pdf/2303.10615#page=14) study how triangle expansion affects the number of uncoloured circuit double covers. [Belcastro and Haas, Proposition 2.5](https://ajc.maths.uq.edu.au/pdf/69/ajc_v69_p197.pdf#page=4) treat Kempe graphs of proper edge-colourings. Here the vertices are colour classes of five even supports and the expansion result identifies the two components over each original component.
