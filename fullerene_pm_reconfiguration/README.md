# Exact Alternating-Cycle Reconfiguration Thresholds for Perfect Matchings of Fullerene Nanotubes

**Gemini 4 Neon, GPT 6.3 Astra and Igniz**  
Proof completed December 12, 2026.

How long must a single alternating cycle be allowed to get from any perfect matching to any other? With $k \ge 2$ cuts, the two thresholds are $4k$ on the five-column tube and $\max\{12,4k\}$ on the six-column tube. The first flux-changing flip always has length $4k$. The 24-vertex tube shows why the two questions differ.

## Read and explore

- [Paper (PDF)](fullerene_pm_reconfiguration.pdf) · [English](fullerene_pm_reconfiguration.md) · [简体中文](fullerene_pm_reconfiguration_CN.md) · [LaTeX source](fullerene_pm_reconfiguration.tex)
- [Interactive guide](guide.html) · [中文交互指南](guide_CN.html). Extract the whole ZIP before opening either file. The guides work offline in a modern browser. Try changing a pair of columns, playing the twelve-edge flip and switching between free and fixed flux in the 54-matching example. The second diagram computes the components in your browser.
- [Lean theorem map, verification scope and replay instructions](lean/README.md) · [Library](lean/Fullerene.lean) · [Axiom audit](lean/Audit.lean)
- [C++17 census](fullerene_pm_reconfig.cpp) · [Python verifier](verify_pm_reconfig.py) · [Expected profiles](census.txt)

## Reproduce the computations

The eleven graphs are constructed directly in both programs. No graph catalogue, precomputed matching list or downloaded numerical data are required. Work in the extracted project directory. To check the file digests before making any changes, run `shasum -a 256 -c SHA256SUMS` or `sha256sum -c SHA256SUMS`.

### C++17

Use Clang or GCC with unsigned 128-bit integer support. The reference run used Apple Clang 21. The program enumerates perfect matchings by backtracking, follows alternating cycles and merges components in increasing order of the permitted length. A second partition records the components that stay within each flux. The program limits its edge masks to 128 edges. All eleven graphs fit.

```sh
work=$(mktemp -d)
c++ -O3 -std=c++17 -Wall -Wextra -Wpedantic fullerene_pm_reconfig.cpp -o "$work/pm"
"$work/pm" --self-test > "$work/census.txt"
diff -u census.txt "$work/census.txt"
```

The last line of the output reports the self-test result. With `-DNDEBUG` the checks remain active. The profiles give the component counts from four through the first connected bound at successive even lengths. Sectors give the flux, population and threshold. Zero denotes the singleton sector.

### Python

The reference run used Python 3.14.3, NumPy 2.5.5 and SymPy 1.14.0. Install the two libraries if needed. Python must have assertions enabled.

```sh
work=$(mktemp -d)
python3 -m venv "$work/env"
"$work/env/bin/python" -m pip install numpy==2.5.5 sympy==1.14.0
"$work/env/bin/python" -B verify_pm_reconfig.py
```

Expect `[ALL 6 VERIFICATION GROUPS PASSED]`. The verifier uses exact cover to enumerate matchings, then checks pairwise edge differences and connectivity of the changed support. It tests the transfer formulas, a fivefold column sweep, the disjoint bridges, all eleven profiles, the shortest-path inequalities, the 24-vertex exception, the separate 52-vertex cubic example and both prefix inductions. Some tests illustrate alternative constructions. The induction proofs themselves are in Lean. For the two 60-vertex tubes expect 151 and 248 components at six. The icosahedral example has 583.

### Proofs and typesetting

```sh
(cd lean && lake build && lake env lean Audit.lean && lake env sh replay.sh)
work=$(mktemp -d)
tectonic -X compile --untrusted --outdir "$work" fullerene_pm_reconfiguration.tex
```

The proof uses Lean 4.36.0 with no additional Lake packages. Tectonic 0.17.0 may fetch TeX packages or fonts on first use. Lean, Tectonic, the compiler and the Python packages are external tools. The archive includes the complete proof sources and checked certificates. The verifier and census can be run independently of Lean.

## Scope

The [theorem map](lean/README.md) covers every numbered mathematical result in the paper. The formal model uses the actual cap, ring and cut incidences. It verifies the distinction between a single cycle and a union of cycles, proves the thresholds for unbounded length and determines the finer connectivity at eight in the three parity-sensitive sectors. The eleven component profiles, the additional cubic example and the conventional symmetry labels are separate computational or bibliographic material. The extremal problem over arbitrary fullerenes remains open.
