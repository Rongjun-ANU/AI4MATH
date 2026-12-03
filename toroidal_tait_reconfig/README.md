# Unbounded Branching Complexity of Tait-Coloring Reconfiguration on Toroidal Fullerenes

Gemini 4 Neon, GPT 6.2 Astra and Igniz

Manuscript proof completed on December 3, 2026.

For coprime integers $a>b\ge1$, the graph $T(a,b)$ has $n=2(a^2+ab+b^2)$ vertices. The escape cost is the smallest number of vertices at which all three incident edge colors must change to leave the Kempe class of the directional coloring. The paper bounds this cost between $\min(b^2,a/b)/792$ and $6b^2$. It has order $n^{1/3}$ along $a=b^3+1$ and tends to infinity along sequences with $b\to\infty$ and irrational limiting ratio $a/b>1$. [Read the paper (PDF)](toroidal_tait_reconfiguration.pdf) · [LaTeX source](toroidal_tait_reconfiguration.tex)

| Read or explore | English | 简体中文 |
|---|---|---|
| Full manuscript with proofs and tables | [English manuscript](toroidal_tait_reconfiguration.md) | [中文全文](toroidal_tait_reconfiguration_CN.md) |
| Interactive guide to colorings, crossings, the disk construction, the covering and the 35 exact costs | [Open the guide](interactive_guide_toroidal_tait_reconfiguration.html) | [打开交互导读](interactive_guide_toroidal_tait_reconfiguration_CN.html) |

The HTML guides work offline when opened in a browser. A nine-second animation follows one move on the 14-vertex torus from the first frame to a count at every vertex. The animation and the interactive coloring diagrams use the same witnesses as the Lean table.

## Results and verification

| Result | Where to check it |
|---|---|
| The two-branch classification, disk construction, hexagonal rigidity, covering argument, escape bounds and asymptotics | The [Lean theorem index](lean/README.md) maps each result to its proof. Eight of the nine numbered lemmas, theorems and corollaries are fully formalized. |
| Theorem 2.2, the surface signature | The manuscript gives a proof for every finite cubic graph embedded in a closed orientable surface. Lean proves the identity throughout $T(a,b)$. For an arbitrary embedding, its general theorem takes a marked two-sided collar and a compatible surface fundamental cycle as inputs. [Manuscript](toroidal_tait_reconfiguration.tex) · [Lean scope](lean/README.md#the-arbitrary-surface-statement-of-theorem-22) |
| Table 1, the small torus census | [Python](verify_toroidal_all.py) compares both parity formulas for all 70,200 labeled colorings of 104 simple torus parameter triples on at most 26 vertices. Isomorphic presentations count separately. |
| Table 2, the 35 exact escape costs | Both the [C++ solver](toroidal_beta_solver.cpp) and the [Lean table theorem](lean/Toroidal/Census.lean) establish all 35 values. The two largest minima are ten on $T(13,2)$ and $T(15,2)$. |
| Other finite constructions | [Python](verify_toroidal_all.py) checks the disk, two-branch examples, branch maps, Klein bottles and planar gluings. The restricted ladder in Remark 3.4 is a conjecture with 12 checked examples. |

## Reproducing the results

Run these commands from the directory containing this file. The solver uses C++17. The Python suite requires Python 3.10 or later with NumPy and uses assertions. The standard C++ run checks 30 cases. The deep run includes all 35.

```sh
c++ -O3 -std=c++17 toroidal_beta_solver.cpp -o /tmp/toroidal_beta_solver
/tmp/toroidal_beta_solver --deep
python3 verify_toroidal_all.py
```

The [Lean guide](lean/README.md) gives the pinned toolchain, mathlib revision, build, axiom audit and kernel replay commands. To typeset the paper from its single source file, run `tectonic toroidal_tait_reconfiguration.tex`.
