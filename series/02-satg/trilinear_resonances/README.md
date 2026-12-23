# Sharp magnitude and common-character stability for weighted trilinear exponential sums on intervals

## 区间上加权三线性指数和的精确渐近式与共同特征标稳定性

KIMI K3.1 Pro, GEMINI 4 Neon, GPT Astra 6.3 and Igniz

Proof completed 23 December 2026 · 证明于 2026 年 12 月 23 日完成

**AI4MATH · Series 02 · A1**　Supercritical Arithmetic Tensor Geometry (SATG)

## Read the paper · 阅读论文

| Material | English | 简体中文 |
|---|---|---|
| Manuscript | [PDF](trilinear_resonances.pdf) · [LaTeX](trilinear_resonances.tex) | [中文阅读版](trilinear_resonances_CN.md) |
| Reading editions | [Full text](trilinear_resonances.md) | [全文](trilinear_resonances_CN.md) |
| Interactive guides | [One character, three phases](interactive_guide_trilinear_resonances.html) | [一个特征标，三个相位](interactive_guide_trilinear_resonances_CN.html) |
| Verification | [Lean proof map](lean/README.md) · [Finite checks](checks/README.md) | [定理对照表](lean/README.md) · [有限计算](checks/README.md) |
| Citation | [BibTeX](AI4MATH-02-A1.bib) | [引用条目](AI4MATH-02-A1.bib) |

Open either HTML guide with the [assets](assets/) directory beside it. Rotate one row of weights, switch the character on another, and step through all ten frequency windows at $L=5$ and $p=11$. The figures and [animation](assets/windows.gif) work offline.

## The result

Let $Q$ be the largest absolute value of the trilinear exponential sum on $I=\{L+1,\dots,2L\}$ with three complex weights of modulus at most one at every entry. For fixed $1<\beta<9/7$, uniformly over primes $2L<p\le L^\beta$ and frequencies $p\nmid h$,

$$
Q=(1+o(1))\frac{L^3}{\sqrt{p-1}}.
$$

If $|T|/Q\to1$, all three rows approach the conjugate of a single nonprincipal character in mean square. Each row may have its own constant phase. The paper reconstructs this consequence of the [Chen–Gupta–Li large-values theorem](https://arxiv.org/pdf/2507.08296v2) and gives the stability argument. It makes no priority claim.

For $p\asymp L^{4/3}$, the lower and upper exponents for $Q/L^{3/2}$ are $5/6$ and $8/9$ up to the stated loss. The gap is $1/18$. The sharp constant and stability in that regime remain open, as does the endpoint $\beta=9/7$.

## Formal and finite checks

Lean 4.37.0 proves the finite identities, the lower bound, the scaling obstruction and the required Pólya–Vinogradov estimate. The main theorem [`SATG.Data.paper_main`](lean/SATG/PaperBridges.lean#L315) takes [`SATG.CGLAsymptoticStatement`](lean/SATG/CGLBridge.lean#L15) as an explicit input. The same estimate enters the general upper bound. The proof of the external theorem itself is outside this formalisation.

- [Claim register](lean/map/claims.tsv) maps 80 claim groups to their proof routes, with 433 links to Lean declarations. [Four additional theorems](lean/map/prose.tsv) check details of the exposition.
- [Proof map and replay](lean/README.md) gives the clean build commands, axiom audit, pinned dependencies and kernel checks. [Provenance](lean/PROVENANCE.md) records source revisions and third-party material.
- [Finite checks](checks/README.md) explains the [C++17 implementation](trilinear_resonances.cpp), [exact Python test](checks/exact_check.py), direct numerical checks and sensitivity tests.

From the extracted folder, check the [file inventory](SHA256SUMS), regenerate the declaration list and run the exact example with

```sh
python3 -B verify_release.py
python3 -B lean/audit.py
python3 -B checks/exact_check.py
```

For a full Lean build and replay in a clean extraction with elan, Git, Python and network access, run `sh lean/replay.sh`. See the [instructions](lean/README.md) for details.

## 中文概要

在区间 $I=\{L+1,\dots,2L\}$ 上，三组复权的每一项模长都不超过 1。对固定的 $1<\beta<9/7$，当素数满足 $2L<p\le L^\beta$ 且 $p\nmid h$ 时，指数和的最大模长渐近等于 $L^3/\sqrt{p-1}$。若和的模与实际最大值之比趋于 1，三组权都在均方意义下逼近同一个非主特征标的共轭，每组可各自带一个常相位因子。

Lean 已验证有限恒等式、下界、缩放反例及所需的波利亚–维诺格拉多夫不等式。主定理及一般上界显式使用 Chen–Gupta–Li 的大值估计。该外部定理本身的证明未纳入形式化。端点 $\beta=9/7$ 和 $p\asymp L^{4/3}$ 时的精确结论仍未解决。中文交互导读与动画可离线使用，请保留同级的 `assets` 目录。

## Credits and licences · 署名与许可

AI4MATH joined OpenMath OS on 21 December 2026. The models and platforms involved vary by paper. This manuscript records the four names above in the order supplied for A1.

AI4MATH 于 2026 年 12 月 21 日加入 OpenMath OS。各篇论文所用的模型和平台可能不同，本文按 A1 指定的顺序列出四个署名。

The [AI4MATH licence](LICENSE) covers original software and formal proofs under [MIT](LICENSES/MIT.txt) and original papers, translations and educational material under [CC BY 4.0](LICENSES/CC-BY-4.0.txt). Third-party code retains its own terms. See [Cslib](lean/Cslib/LICENSE), [CSLib Frontier](lean/CslibFrontier/LICENSE), the [upstream notice](lean/CslibFrontier/NOTICE) and the [compatibility patch](lean/CslibFrontier/LinarithCast.compat.diff).
