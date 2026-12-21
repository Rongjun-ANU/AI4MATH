# Parity Tunneling, Kempe Spectral Bottlenecks, and Reconfiguration Structure on Fullerenes and Plane Cubic Graphs

Gemini 4 Neon, GPT 6.2 Astra and Igniz

Proof completed December 4, 2026.

A pair of Kempe classes can be cheaper to connect by passing through the opposite Vigneron parity. For the protected truncations of the fullerene $`C_{40}\#11`$, the global branching threshold stays at four while the threshold within one parity grows linearly with the number of vertices. Inside a single Kempe class, polar cuts on five- and six-fold nanotubes give normalized-Laplacian spectral gaps tending to zero. [Manuscript PDF](parity_tunneling_spectral.pdf) · [LaTeX source](parity_tunneling_spectral.tex)

| | English | 简体中文 |
| --- | --- | --- |
| Full manuscript, proofs, tables and references | [English edition](parity_tunneling_spectral.md) | [中文全文](parity_tunneling_spectral_CN.md) |
| Interactive guide | [Open the guide](interactive_guide_parity_tunneling_spectral.html) | [打开交互导读](interactive_guide_parity_tunneling_spectral_CN.html) |

Open either HTML file directly in a browser. Each guide includes a class graph with adjustable truncation depth, an eight-second film of an actual Kempe switch on $`C_{40}\#11`$, and a comparison of two exact polar cuts. All scripts, styles and media are embedded for offline use.

## Verification scope

| Results | Evidence |
| --- | --- |
| The eight numbered lemmas, corollaries and theorems in Sections 3 and 4, the secondary protected seeds in Remark 3.4, and the indicated finite polar cuts | The [Lean theorem map](lean/README.md) gives the statements, hypotheses and declarations. Both five-fold components have the inverse-length gap bound. The six-fold bounds apply to the full graph at odd lengths and the largest balanced component at even lengths. |
| Exact census through $C_{60}$ | The [C++17 census](fullerene_kempe_census.cpp) enumerates all 5,770 isomers across the 20 input catalogues. Section 5 reports 5,185 with fragmentation and 110 with strict tunneling. |
| Numerical spectra and finite certificates | The [Python verifier](verify_parity_tunneling.py) runs six groups of finite checks. Its catalogue mode uses the C++ exporter and computes every tied maximum-size component. Through $C_{54}$, 1,828 isomers contribute 1,838 nontrivial maximum-size components. The paper also reports six $C_{60}$ benchmarks. |
| Conjecture 5.1 and Open Problem 5.2 | The saturation bound on all cyclically five-edge-connected plane cubic graphs and the uniform within-parity bound on fullerenes remain open. |

## Run the programs

Use a C++17 compiler and Python 3.10 or later with NumPy, SciPy and SymPy. In the extracted project directory, run the eight C++ self-tests and the six Python groups. Both commands generate their own graph inputs.

~~~sh
c++ -std=c++17 -O3 fullerene_kempe_census.cpp -o fullerene_kempe_census
./fullerene_kempe_census --self-test
python3 verify_parity_tunneling.py
~~~

For the catalogue computations, download the binary planar-code files from House of Graphs and preserve their original vertex and record order. The following example runs the exact census for the 116 isomers at order 46 and computes both gaps for the tied largest components of record 59. The record indices start at one. [House of Graphs fullerene catalogues](https://houseofgraphs.org/meta-directory/fullerenes)

~~~sh
curl -fLO https://houseofgraphs.org/data/fullerenes/Fullerenes_46
./fullerene_kempe_census --planar-code Fullerenes_46
python3 verify_parity_tunneling.py --catalogue-spectra ./fullerene_kempe_census Fullerenes_46 59
~~~

The complete census uses `Fullerenes_20` and the even orders from 24 through 60. Concatenating these 20 original files in ascending order gives SHA-256 `c7a6532072c0ce7403757b278c5286af5a82820b02289af40eb914f491e2abb3`. For the numerical survey, omit the record index to process all records through order 54. At order 60 pass the six indices `598 937 1221 1374 1477 1812`.

## Rebuild the formalization and PDF

The Lean sources, build configuration, toolchain pin and dependency manifest are in `lean/`. A fresh checkout with the Lean toolchain manager (elan) downloads Lean 4.36.0 and the pinned dependencies, including mathlib, Paper I and its Four Color Theorem dependency. The audited results use standard Lean axioms and native computation certificates for finite checks. The replay driver rechecks the compiled project declarations in dependency order. [Build and audit details](lean/README.md) · [Dependency manifest](lean/lake-manifest.json)

~~~sh
cd lean
lake build
lake env lean Audit.lean
lake env lean Replay.lean
~~~

To typeset the PDF, run `tectonic parity_tunneling_spectral.tex` from the manuscript directory. The Bibliography is part of the TeX source.
