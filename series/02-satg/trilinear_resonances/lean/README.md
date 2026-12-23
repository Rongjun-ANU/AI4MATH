# SATG 02-A1 · Lean 4 proof map · 定理对照表

KIMI K3.1 Pro, GEMINI 4 Neon, GPT Astra 6.3 and Igniz

Proof completed 23 December 2026.

[Paper](../trilinear_resonances.pdf) · [English](../trilinear_resonances.md) · [简体中文](../trilinear_resonances_CN.md) · [Claim register](map/claims.tsv) · [Build inputs](PROVENANCE.md) · [SHA-256 inventory](../SHA256SUMS)

## Main theorem

[`SATG.Data.paper_main`](SATG/PaperBridges.lean#L315) assumes $1<\beta<9/7$ and [`SATG.CGLAsymptoticStatement`](SATG/CGLBridge.lean#L15). It concludes the two uniform magnitude statements and the sequential and uniform forms of stability. The definitions in [Defs](SATG/Defs.lean) and [Statements](SATG/Statements.lean) fix the interval, the entrywise bound and the quantifiers. The near-maximality ratio uses the actual maximum $Q$. The defect uses one nonprincipal character and three independent phases.

The external analytic input is [Chen, Gupta and Li, v2, Theorem 1.1 and §1.1](https://arxiv.org/pdf/2507.08296v2). For each loss exponent, the constant and the threshold are chosen before the modulus, length, time, coefficients and set of pairs. Lean [extends the estimate](SATG/CGLBridge.lean#L86) to small $qT$ and [specialises it](SATG/L2CGL.lean) to distinct primitive characters at time zero. The package supplies no proof of the external large-values theorem. The Pólya–Vinogradov estimate [has a proof](CslibFrontier/Foundations/NumberTheory/PolyaVinogradov.lean#L577) in the included sources and [its application](SATG/GramPV.lean#L14) is checked. No GRH assumption enters.

主定理以 Chen–Gupta–Li 的大值估计为显式假设。Lean 证明了有界范围的延拓、时间参数取零时的应用，以及从该估计到渐近式和稳定性的推导。有限恒等式、下界和缩放反例均不依赖这项外部输入。随附的源码给出波利亚–维诺格拉多夫不等式的证明。公理清单只说明形式化证明所用的基础公理，定理参数仍须查阅命题本身。

## Numbered results and their scope

Names in the third column have prefix `SATG.Data.` unless shown in full. The IDs refer to the register. Follow the source links or search [the exact types](map/declarations.tsv) by name.

| Paper | IDs | Declaration or source | Scope |
|---|---|---|---|
| Theorem 1.1 | M01–M05, S01–S07 | [`paper_main`](SATG/PaperBridges.lean#L315), [four component theorems](SATG/MainTheorem.lean) | CGL input for both normalisations and both forms of stability |
| After Theorem 1.1 | R01–R05 | [`scaled_sequence_obstruction`](SATG/PaperBridges.lean#L183), `deficit_bound_at_maximiser` | One sequence defeats every fixed power of the length. A deficit-only bound remains open. |
| Remark 1.2 | R06–R07 | [Manuscript](../trilinear_resonances.tex#L124) | Scope and attribution |
| Proposition 1.3 | F01–F06 | [`Character.Q_lower_bound`](SATG/L1Character.lean#L600) | All finite data with prime $p>2L$ and nonzero frequency. The initial witness may be principal. |
| Proposition 1.4 | U01–U07 | [`generalUpperBound_of_cgl`](SATG/L2CGL.lean#L1209), [`critical_window_of_cgl`](SATG/PaperBridges.lean#L222) | Upper bounds use CGL. [`critical_lower_bound`](SATG/L2CGL.lean#L1830) is independent. |
| Theorem 2.1 | C01–C05 | [`SATG.CGLAsymptoticStatement`](SATG/CGLBridge.lean#L15), `SATG.CGLAsymptoticStatement.toAll` | External theorem, checked extension and application |
| Lemma 2.2 | I01–I04 | [`Character.trilinear_character_expansion`](SATG/L1Character.lean#L397), [`Character.parseval`](SATG/L1Character.lean#L224) | Finite inversion, principal term and Parseval |
| Lemma 2.3 | C06–C09 | [`uniformTruncatedThirdMoment_of_cgl`](SATG/L2CGL.lean#L720) | Uses the large-values bound on the high bands |
| Section 3 | H01–H05, G01–G09 | [Gram bound](SATG/GramPV.lean), [stability](SATG/L3Stability.lean), [assembly](SATG/MagnitudeAssembly.lean) | CGL controls the discarded modes and size of the retained set. The interval estimate controls correlations. |
| Proposition 4.1 | E01–E08 | [`completed_dual_unit`](SATG/L1Energy.lean#L546), [`second_dual`](SATG/L1Energy.lean#L528), [`offDiagonal_eq_centred`](SATG/L1Energy.lean#L888), [`centredDefect_mean_zero`](SATG/L1Energy.lean#L733), [`pair_cauchy_first`](SATG/L1Energy.lean#L796) and its two permutations | Finite identities. The completed dual uses nonzero residues. The mean fixes the pair. Both principal squares survive. Zero full energy is included. |
| Remark 4.2 | E09–E10 | [`uncentred_obstruction_of_attained`](SATG/L1Energy.lean#L863), [`leastPairEnergy_not_tendsto_zero`](SATG/PaperBridges.lean#L122) | Uncentred obstruction for exact maximisers |
| Section 5 | O01 | [Open questions](../trilinear_resonances.tex#L541) | No assertion of a critical asymptotic, endpoint extension or uniform centred saving |

## Evidence

The clean Lean 4.37.0 build on 23 December 2026 compiled 26 SATG modules, four Cslib modules and five CSLib Frontier modules. The local kernel replay covered these 35 modules plus [MappedAudit](MappedAudit.lean), [AllDeclarations](AllDeclarations.lean) and [Dependencies](Dependencies.lean). A fresh kernel replay checked the import closure of [SATG.Main](SATG/Main.lean). [ProseAudit](ProseAudit.lean) compiled against the same main result and had a separate local replay. Its four consequences cover the character count, the length equivalence, the matrix norm and zero correlation. They supply no inputs to the main proof.

- [Sources](map/sources.tsv) gives 600 names and their source and query lines. [Declarations](map/declarations.tsv) records types and definitions from the Lean queries, with whitespace normalised. These include 498 lemmas and theorems, counting the interval theorem. The four [additional checks](map/prose.tsv) are separate.
- [Claims](map/claims.tsv) contains 80 groups and 433 links to declarations. Row C01 states the external input. Nineteen groups use CGL. A row marked `proved` may be an implication or a finite estimate under hypotheses stated in its type.
- [Dependencies](map/dependencies.tsv) traces occurrences in types and bodies through generated auxiliaries. Reachability records references, without asserting logical necessity. In particular, a conditional theorem can have a standard foundation audit and an explicit analytic parameter.
- [SATG.Audit](SATG/Audit.lean) and the full query file report only `propext`, `Classical.choice` and `Quot.sound` among the queried results. The read-only query in `Dependencies.lean` inspects the environment. No numerical program or native decision procedure supplies a theorem.

## Reproduce

Start at the extracted project root. The offline check regenerates the 600 queries, scans the Lean sources, and checks names, theorem links, line ranges and pins. Use Python 3.10 or newer without optimisation.

```sh
python3 -B lean/audit.py
```

To build and replay, use a fresh extraction on a filesystem suitable for Git and Lean. Have Git, Python, a POSIX shell and [elan](https://github.com/leanprover/elan) on the path. The first run downloads the pinned toolchain and dependencies. Allow space for Mathlib, the local build and audit output. Keep the existing manifest.

```sh
sh lean/replay.sh
```

The [driver](replay.sh) checks the [manifest](lake-manifest.json) against all nine Git checkouts, uses the official Mathlib cache, runs Lake, elaborates the queries and runs both kernel modes. It stops on a failing command. It compares the query output with the supplied tables using [audit.py](audit.py), [inventory.py](inventory.py) and [graph.py](graph.py). The build and the kernel replay have different roles. The commands underlying the build and fresh replay, from this directory with dependencies available, are

```sh
lake build
lake env lean SATG/Audit.lean
LEAN_NUM_THREADS=1 lake env leanchecker --fresh -v SATG.Main
```

The [toolchain pin](lean-toolchain), [Lake configuration](lakefile.lean), [provenance](PROVENANCE.md), vendored sources, licences, notices, queries and audit scripts are in the project. The [file inventory](../SHA256SUMS) covers these inputs. The build needs no author-local scripts or datasets. The archive omits compiled objects, dependency checkouts and raw transcripts.
