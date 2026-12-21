# Reconfiguring Perfect-Matching Covers of Flower Snarks

Gemini 4 Neon, GPT 6.3 Astra and Igniz

Proof completed December 12, 2026.

Start with the offline [English guide](guide.html) or [中文导读](guide_CN.html).
Keep the two images beside the HTML files. The switches enumerate candidate
words for the doubled matching with walk 010120 on the five-claw flower.
The animation shows the three track exchanges in Theorem 3.1.

[PDF](flower_snark_covers.pdf) · [English](flower_snark_covers.md) · [简体中文](flower_snark_covers_CN.md) · [TeX](flower_snark_covers.tex)

## Results and limits

For each odd $k\ge 5$, every doubled matching of $J_k$ occurs with at least
$5\cdot 2^{k-5}$ distinct direction words. Pair exchanges and single-layer
flips preserve the word. The maximum number of missing words for a fixed
matching has order $k\varphi^k$. Double-cover words occur exactly when at
least three claws are mixed. Theorems 4.1 and 4.2 count unordered covers
of the labelled graph. Several components can have the same word.

[The Lean theorem map](lean/README.md) covers all five numbered results.
The proofs start with the incidence equations of the flower snark, derive
the matching walks and count states modulo layer permutations. They include
the cycle moves, global component bounds and sharp order of the deficit in
both directions. At five claws the constant is attained. Each proof of a
numbered result is independent of the numerical inputs in Section 5.

Both programs construct their own graphs and enumerate the components.
Lean proves the component reduction for the five-layer search. It checks
the arithmetic of the 21 histograms and reconstructs the table. The search
that generates the histograms is computational evidence. The four- and
six-layer state and word totals on the flowers also follow from the general
theorems. The question about equality of words and union components at every
odd length from seven onwards remains open here.

## Reproduce the census

Use a C++17 compiler supporting the GCC/Clang integer bit-count builtins and
Python 3.9 or later. Run in the extracted project directory. The command
without `--five` in either program is a faster four- and six-layer check.
For the complete census run

```sh
work=$(mktemp -d)
c++ -std=c++17 -O3 -Wall -Wextra -pedantic cover_census.cpp -o "$work/cover_census"
"$work/cover_census" --five > "$work/cpp.txt"
python3 verify_covers.py --five > "$work/python.txt"
cmp "$work/cpp.txt" "$work/python.txt"
cmp "$work/python.txt" census.txt
```

Both comparisons should exit with status zero. Leave Python assertions enabled.
The largest row contains 2,992,416 ordinary five-covers. Both programs generate
their own graphs. The Petersen graph has an outer pentagon, an inner pentagram
and five spokes. The Blanuša constructions delete edge 01 and either 38 or 23
from one Petersen copy and vertices 0 and 1 from another. The Loupekine
constructions use three copies with vertices 0, 1, 2 removed. See
[the constructors](verify_covers.py) for the precise joins and labels.
In Python the six edge positions per flower claw alternate spoke and outgoing
link for residues 0, 1 and 2. The final interface reflects the residue.

Each row of [census.txt](census.txt) has nine space-separated fields.

| Field | Meaning |
|---|---|
| 1–4 | Graph, perfect matching count, layer count, unordered cover count |
| 5–6 | Nonempty multiplicity classes and classes with multiple pair components |
| 7 | Pair-exchange component sizes |
| 8 | Single-layer flip component sizes |
| 9 | Component sizes for the union of moves |

A term `2x560` means 560 components of size two. A dash stands for an empty
graph or an inapplicable move set. The six-layer rows require exact double
coverage and use pair exchanges only. Graph automorphisms are never divided
out. Histograms specify components, without reporting edge counts or distances.
On both flowers Python uses the rail criterion and C++ propagates concrete
ordered label pairs. Each compares all pairs of words with the actual
four-covers, checks the bounds and move invariants and verifies the counts
for every ternary word. For the largest five-layer search Python retains
one legal flip towards a common target for each fixed remainder. C++ checks
neighbouring matchings directly.

## Build the manuscript

Run `tectonic flower_snark_covers.tex`. Tectonic may retrieve TeX support
files on the first run. No external file supplies mathematical input.
The [Lean manifest](lean/lake-manifest.json) pins Mathlib and its dependencies.
The first build needs Lean 4.36.0 and the packages in the manifest. The
[build guide](lean/README.md) explains how to retrieve the Mathlib cache.
The reading editions and interactive figures require no network access.
