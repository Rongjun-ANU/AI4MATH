<h1 align="center"><a name="ai4math"></a><img src="assets/ai4math.svg" width="100%" alt="AI4MATH"></h1>

At **AI4MATH**, we work with AI to explore mathematical questions, test conjectures and develop proofs.<br>
**AI4MATH** 记录我们与 AI 一起探索数学问题、检验猜想和推导证明的过程。

AI4MATH joined [Open Math OS](https://www.openmathmodel.org/) on 21 December 2026. We thank the Open Math Model team for providing access to open-source models with open weights. We used these tools to explore the mathematics behind [SATG 02-A1](#trilinear-resonances). Each paper credits its own contributors.<br>
AI4MATH 于 2026 年 12 月 21 日加入 [Open Math OS](https://www.openmathmodel.org/)。感谢 Open Math Model 团队提供开放权重的开源模型，帮助我们探索 [SATG 02-A1](#trilinear-resonances) 中的数学问题。每篇论文分别列出参与者及署名。

<a name="catalogue"></a>

[Series 01 · Cubic graphs · 立方图](#series-01)　[Series 02 · Arithmetic tensors · 算术张量](#series-02)

<a name="series-01"></a>

## Series 01 · Colorings, reconfiguration and homology of cubic graphs<br><span lang="zh-Hans">立方图的着色、重构与同调</span>

<details>
<summary><strong>Where the Four Color Problem led us</strong>　<span lang="zh-Hans">从四色猜想出发，我们想研究什么？</span></summary>

We started with the **Four Color Problem**. Can we color any planar map with at most four colors so that regions sharing an edge have different colors? The Four Color Theorem says yes. We wanted to understand **how the colorings are connected**. Can we get from one coloring to any other by a sequence of local changes, keeping every intermediate coloring valid?

我们的研究从**四色猜想**开始。给任意一幅平面地图着色，要求共用一条边的区域颜色不同，四种颜色够不够？四色定理给出了肯定的答案。我们想进一步研究**不同着色之间的联系**。从一种合法着色出发，如果每次只做局部调整，并且每一步都满足着色规则，能否得到任意另一种合法着色？

Tait’s equivalent formulation of the Four Color Problem asks whether every bridgeless plane **cubic graph**, including every fullerene, admits a **Tait coloring**. The three edges at each vertex must have three different colors. We began by studying how to change these colorings. Two observations led us further. Each color forms a perfect matching, and each pair forms a **2-factor**, a collection of alternating cycles that visit every vertex exactly once.

泰特把四色猜想转化成了一个等价的边着色问题。对于包括富勒烯图在内的任意无桥平面**立方图**，能否只用三种颜色给边着色，使每个顶点上的三条边颜色各不相同？我们先研究这样的**泰特着色**如何相互转化。单看一种颜色，这些边构成一个完美匹配。任选两种颜色，它们的边组成一组交错圈，每个顶点恰好在其中一个圈上。这就是一个 **2-因子**。沿着这两条线索，我们又提出了下面几组问题。

**A · How can we move between colorings?　着色之间如何转化？**

In diagram A, swapping turquoise and coral around the hexagon leaves the yellow edges fixed. When such Kempe moves cannot connect two colorings, how many vertices must we allow to change all three incident edge colors at once? [A1](#plane-cubic-graphs-and-fullerenes) conjectures that six per move suffice for every fullerene. [A3](#parity-tunneling-and-kempe-spectral-gaps) verified this for all 5,770 isomers through C₆₀. On toroidal fullerenes, [A2](#toroidal-fullerenes) shows that the number can grow without bound.

在图 A 中，沿六边形交换青色和珊瑚色，黄色的边保持不变。若只靠这样的坎普换色无法连通所有着色，一步之内至少要允许多少个顶点的三条边同时换色？[A1](#plane-cubic-graphs-and-fullerenes) 猜想，对任意富勒烯，每步允许六个顶点分叉就够了。[A3](#parity-tunneling-and-kempe-spectral-gaps) 验证了 C₆₀ 及以下全部 5,770 种富勒烯异构体都满足这个上界。[A2](#toroidal-fullerenes) 则发现，在环面上，所需的分叉数可以任意大。

**B · What else can we reconfigure?　还有哪些结构可以重构？**

When we flip a matching along alternating cycles, how short can we keep those cycles and still connect all perfect matchings? [B1](#perfect-matchings-of-fullerene-nanotubes) gives exact thresholds for two families of fullerene nanotubes. On snarks, [B2](#perfect-matching-covers-of-flower-snarks) studies exchanges between perfect-matching covers and [B3](#kempe-reconfiguration-of-5-cycle-double-covers) studies switches between five-color cycle double covers. Label the three colors with the nonzero elements of the Klein four-group and a Tait coloring becomes a flow. [B4](#branching-thresholds-for-cubic-flows) compares the branching thresholds for these flows, cyclic 4-flows and integer 4-flows.

要连通所有完美匹配，至少要允许翻转多长的交错圈？[B1](#perfect-matchings-of-fullerene-nanotubes) 给出了两类富勒烯纳米管的精确阈值。对于斯纳克图，[B2](#perfect-matching-covers-of-flower-snarks) 研究完美匹配覆盖之间的交换，[B3](#kempe-reconfiguration-of-5-cycle-double-covers) 研究五色圈双覆盖之间的切换。用克莱因四元群的三个非零元素分别表示三种颜色，泰特着色就给出了一个流。[B4](#branching-thresholds-for-cubic-flows) 比较了这种流与循环群 4-流、整数 4-流的分叉阈值。

**C · What can homology tell us about colorings?　同调与着色有何关系？**

The three 2-factors cover each edge twice, so their homology classes sum to zero modulo two. In the projective-plane embedding of the Petersen graph, every 2-factor has the same nonzero class. Three copies cannot sum to zero, ruling out a Tait coloring [C1](#homological-obstructions-to-tait-colorings). [C2](#homological-sum-free-rank-bounds-on-snarks) studies the minimum dimension needed to detect this obstruction in families of snarks. [C3](#foam-homology-of-fullerenes-and-surface-embedded-webs) compares coloring counts with foam homology. The dodecahedron has 60 Tait colorings, while its ordinary foam space has dimension 58.

三个 2-因子恰好将每条边覆盖两次，因此它们的模二同调类之和为零。彼得森图嵌入射影平面后，所有 2-因子都代表同一个非零同调类。这个同调类相加三次不可能为零，[C1](#homological-obstructions-to-tait-colorings) 由此排除了泰特着色。[C2](#homological-sum-free-rank-bounds-on-snarks) 研究在不同的斯纳克图族中，检测这种障碍所需的最小维数。[C3](#foam-homology-of-fullerenes-and-surface-embedded-webs) 将着色数与泡沫同调联系起来。正十二面体有 60 种泰特着色，而它的普通泡沫态空间维数为 58。

</details>

<details>
<summary><strong>How to verify a result</strong>　<span lang="zh-Hans">如何核对证明与复现计算？</span></summary>

Each paper’s **Proof map** lists the Lean statements and their hypotheses. In [A2](series/01-cubic-graphs/toroidal_tait_reconfig/lean/README.md), Lean proves eight of the nine numbered results in full. For Theorem 2.2, a geometric construction for arbitrary embeddings remains to be formalized. In [C3](series/01-cubic-graphs/jflat_foam_fullerenes/lean/README.md), the dimension results in Lean rely on explicit geometric and evaluation hypotheses.

展开论文，点击**定理对照表**，可按定理编号查阅 Lean 中的命题及其假设。[A2](series/01-cubic-graphs/toroidal_tait_reconfig/lean/README.md) 的九项编号结果中，Lean 已完整证明八项。定理 2.2 对一般嵌入所需的几何构造仍待形式化。[C3](series/01-cubic-graphs/jflat_foam_fullerenes/lean/README.md) 中，Lean 在明确的几何与求值假设下证明了维数结论。

To **reproduce a finite check**, unpack the B4 ZIP, enter the `z4_flow_reconfig` directory and run `python3 verify_all_theorems.py` with Python 3.10 or later. This tests 5,643 pairs of flows on small graphs and checks selected statistics from the census of 812 fullerenes. The [B4 project notes](series/01-cubic-graphs/z4_flow_reconfig/README.md) explain how to recompute the thresholds for every graph.

要**复现一次有限计算**，请解压 B4 的 ZIP，进入 `z4_flow_reconfig` 目录，用 Python 3.10 或更高版本运行 `python3 verify_all_theorems.py`。程序会检查小图上的 5,643 对流，并核对 812 张富勒烯图的部分普查统计。要逐图重算阈值，请参阅 [B4 项目说明](series/01-cubic-graphs/z4_flow_reconfig/README.md)。

</details>

<details>
<summary><strong>How to cite this work</strong>　<span lang="zh-Hans">如何引用本项目及论文？</span></summary>

**Project citation · 项目引用**

Igniz (2026). *AI4MATH*. GitHub. [https://github.com/Rongjun-ANU/AI4MATH](https://github.com/Rongjun-ANU/AI4MATH)<br>
[Citation file · 项目引用文件 (CFF)](CITATION.cff)

**Paper citations · 论文引用**

Select Cite beside a paper to copy its reference or download its BibTeX entry. Each entry preserves the original byline and identifies the AI models.

点击论文旁的 Cite，即可复制参考文献或下载该篇论文的 BibTeX 条目。每条记录均保留原文署名及顺序，并注明其中的 AI 模型。

[All papers in BibTeX · 全部论文的 BibTeX 条目](CITATIONS.bib)

</details>

<table>
  <tr>
    <td align="center" valign="top" width="33%">
      <a href="#colorings"><img src="assets/kempe.svg" alt="A · A Kempe swap on a hexagon · 六边形上的坎普换色"><br><strong>Colorings</strong><br>坎普换色</a>
    </td>
    <td align="center" valign="top" width="34%">
      <a href="#matchings"><img src="assets/matchings.svg" alt="B · Two perfect matchings of the Petersen graph · 彼得森图的两组完美匹配"><br><strong>Matchings</strong><br>匹配与流</a>
    </td>
    <td align="center" valign="top" width="33%">
      <a href="#homology"><img src="assets/homology.svg" alt="C · Two generating cycles on a torus · 环面上的两条生成圈"><br><strong>Homology</strong><br>同调与着色</a>
    </td>
  </tr>
</table>

Select a title for results, guides and code. **PDF** opens the paper. **ZIP** includes the offline guides. **Cite** opens the citation and BibTeX.<br>
点击题名展开主要结果、交互导读与代码。点击 **PDF** 阅读论文，下载 **ZIP** 获取离线导读，点击 **Cite** 引用论文或下载 BibTeX 条目。

<a name="results"></a>

<a name="colorings"></a>

### A　Colorings and Kempe chains · 着色与坎普链

<table>
<tr>
<td width="100%" valign="top">
<a name="plane-cubic-graphs-and-fullerenes"></a>
<details>
<summary><strong>A1 · Tait colorings and fullerenes</strong>　平面立方图与富勒烯的泰特着色</summary>

**Branching Complexity of Tait-Coloring Reconfiguration on Plane Cubic Graphs and Fullerenes**<br>
**平面立方图与富勒烯上泰特着色重构的分叉复杂度**<br>
<sub>Gemini 4 Neon, GPT 6.2 Astra and Igniz　·　Proof completed December 2, 2026.</sub>

[English paper](series/01-cubic-graphs/Tait_Reconfig/branching_reconfiguration_fullerenes.md) · [中文论文](series/01-cubic-graphs/Tait_Reconfig/branching_reconfiguration_fullerenes_cn.md)

Guide · [From four map colors to three edge colors](series/01-cubic-graphs/Tait_Reconfig/interactive_guide_branching_complexity_of_tait_coloring_reconfiguration_on_plane_cubic_graphs_and_fullerenes.html)<br>
中文交互导读 · [从地图四色到泰特着色重构](series/01-cubic-graphs/Tait_Reconfig/interactive_guide_branching_complexity_of_tait_coloring_reconfiguration_on_plane_cubic_graphs_and_fullerenes_CN.html)

A vertex branches when all three incident edges change color in one move. On the tetrahedral fullerene $C_{28}(T_d)$, connecting the two Kempe classes requires six branching vertices in a single move. More generally, replacing every vertex of a 2-connected plane cubic graph by a triangle triples its branching threshold.

若一个顶点上的三条边在同一步中全部换色，就称该顶点为分叉顶点。在四面体对称的富勒烯 $C_{28}(T_d)$ 上，跨越两个坎普类所需的最少分叉数为 6。对任意二连通平面立方图，将每个顶点替换为三角形，分叉阈值就会变为原来的 3 倍。

**Lean 4 verification and code · 形式化验证与源代码**

Lean covers the ten numbered results in Sections 2–6. Proposition 6.1 uses Harry Wang’s pinned formalization of the Four Color Theorem. Some finite checks use `native_decide`. Conjecture 7.1 on a universal bound for fullerenes remains open.

Lean 覆盖第 2 至 6 节的十项编号结果。命题 6.1 引用 Harry Wang 对四色定理的形式化证明。部分有限计算使用 `native_decide`。关于所有富勒烯分叉阈值上界的猜想 7.1 仍未解决。

- [Proof map · 定理对照表](series/01-cubic-graphs/Tait_Reconfig/lean/README.md) · [Lean sources](series/01-cubic-graphs/Tait_Reconfig/lean/)
- [Python verifier](series/01-cubic-graphs/Tait_Reconfig/verify_all.py) · [C++17](series/01-cubic-graphs/Tait_Reconfig/fullerene_beta_census.cpp)
- [LaTeX](series/01-cubic-graphs/Tait_Reconfig/branching_reconfiguration_fullerenes.tex) · [Project notes · 项目说明](series/01-cubic-graphs/Tait_Reconfig/README.md)

</details>
</td>
<td valign="top"><a href="preprint/AI4MATH-01-A1.pdf"><strong>PDF</strong></a></td>
<td valign="top"><a href="series/01-cubic-graphs/Tait_Reconfig/Branching_Complexity_of_Tait_Coloring_Reconfiguration_on_Plane_Cubic_Graphs_and_Fullerenes.zip">ZIP</a></td>
<td valign="top"><a href="https://rongjun-anu.github.io/AI4MATH/#cite-01-A1" title="Cite A1 · 引用 A1">Cite</a></td>
</tr>
<tr>
<td width="100%" valign="top">
<a name="toroidal-fullerenes"></a>
<details>
<summary><strong>A2 · Tait colorings on a torus</strong>　环面富勒烯的分叉复杂度</summary>

**Unbounded Branching Complexity of Tait-Coloring Reconfiguration on Toroidal Fullerenes**<br>
**环面富勒烯上泰特着色重构的无界分叉复杂度**<br>
<sub>Gemini 4 Neon, GPT 6.2 Astra and Igniz　·　Proof completed December 3, 2026.</sub>

[English paper](series/01-cubic-graphs/toroidal_tait_reconfig/toroidal_tait_reconfiguration.md) · [中文论文](series/01-cubic-graphs/toroidal_tait_reconfig/toroidal_tait_reconfiguration_CN.md)

Guide · [Escaping a Kempe class](series/01-cubic-graphs/toroidal_tait_reconfig/interactive_guide_toroidal_tait_reconfiguration.html)<br>
中文交互导读 · [怎样跳出环面上的坎普类？](series/01-cubic-graphs/toroidal_tait_reconfig/interactive_guide_toroidal_tait_reconfiguration_CN.html)

On the toroidal fullerene $T(b^3+1,b)$ with $n$ vertices, the minimum branching cost of leaving the directional coloring’s Kempe class grows as $\Theta(n^{1/3})$.

在有 $n$ 个顶点的环面富勒烯 $T(b^3+1,b)$ 上，跳出方向着色所在的坎普类所需的最少分叉数按 $\Theta(n^{1/3})$ 增长。

**Partial Lean 4 formalization and code · 部分形式化验证与源代码**

Lean fully proves eight of the nine numbered results and checks all 35 escape costs in Table 2. For Theorem 2.2 it proves the formula on every admissible $T(a,b)$. Constructing the marked collar and completing its band to the specified fundamental class for arbitrary embeddings in closed orientable surfaces remain open in Lean.

九项编号结果中，Lean 已完整证明八项，并核对了表 2 的全部 35 个精确值。对定理 2.2，Lean 已证明每个满足条件的 $T(a,b)$ 上的结论。从闭可定向曲面上的任意嵌入构造带标记的双侧领邻域和曲面基本闭链，仍待形式化。

- [Lean sources](series/01-cubic-graphs/toroidal_tait_reconfig/lean/Toroidal/) · [Proof map · 定理对照表](series/01-cubic-graphs/toroidal_tait_reconfig/lean/README.md) · [Axiom audit](series/01-cubic-graphs/toroidal_tait_reconfig/lean/Audit.lean) · [Kernel replay](series/01-cubic-graphs/toroidal_tait_reconfig/lean/Replay.lean)
- [C++17](series/01-cubic-graphs/toroidal_tait_reconfig/toroidal_beta_solver.cpp) · [Python verifier](series/01-cubic-graphs/toroidal_tait_reconfig/verify_toroidal_all.py)
- [LaTeX](series/01-cubic-graphs/toroidal_tait_reconfig/toroidal_tait_reconfiguration.tex) · [Project notes · 项目说明](series/01-cubic-graphs/toroidal_tait_reconfig/README.md)

</details>
</td>
<td valign="top"><a href="preprint/AI4MATH-01-A2.pdf"><strong>PDF</strong></a></td>
<td valign="top"><a href="series/01-cubic-graphs/toroidal_tait_reconfig/toroidal_tait_reconfig.zip">ZIP</a></td>
<td valign="top"><a href="https://rongjun-anu.github.io/AI4MATH/#cite-01-A2" title="Cite A2 · 引用 A2">Cite</a></td>
</tr>
<tr>
<td width="100%" valign="top">
<a name="parity-tunneling-and-kempe-spectral-gaps"></a>
<details>
<summary><strong>A3 · Parity tunneling and spectral gaps</strong>　富勒烯的奇偶隧穿与谱隙</summary>

**Parity Tunneling, Kempe Spectral Bottlenecks, and Reconfiguration Structure on Fullerenes and Plane Cubic Graphs**<br>
**富勒烯与平面立方图上的奇偶隧穿、Kempe 谱瓶颈与重构结构**<br>
<sub>Gemini 4 Neon, GPT 6.2 Astra and Igniz　·　Proof completed December 4, 2026.</sub>

[English paper](series/01-cubic-graphs/parity_tunneling_spectral/parity_tunneling_spectral.md) · [中文论文](series/01-cubic-graphs/parity_tunneling_spectral/parity_tunneling_spectral_CN.md)

Guide · [A shortcut through the opposite parity](series/01-cubic-graphs/parity_tunneling_spectral/interactive_guide_parity_tunneling_spectral.html)<br>
中文交互导读 · [绕道换色，分叉数能少多少？](series/01-cubic-graphs/parity_tunneling_spectral/interactive_guide_parity_tunneling_spectral_CN.html)

For a family built from fullerene $C_{40}$ no. 11, staying within one parity forces the branching threshold to grow linearly with graph size. Allowing a detour through the other parity keeps the threshold at four. On five- and six-fold nanotubes, explicit cuts give $O(1/k)$ upper bounds on the normalized Laplacian spectral gap.

在由第 11 号 $C_{40}$ 富勒烯构造的图族中，若始终保持同一奇偶性，分叉阈值随顶点数线性增长。若允许中途改变奇偶性，阈值就保持在 4。对五重和六重纳米管，论文还用具体的割给出了归一化拉普拉斯谱隙的 $O(1/k)$ 上界。

**Lean 4 verification and code · 形式化验证与源代码**

Lean verifies all eight numbered results in Sections 3 and 4. The spectral bounds cover both five-fold components, the full odd-length six-fold graph and the largest even-length six-fold component. The census covers 5,770 fullerene isomers through $C_{60}$. Conjecture 5.1 and Open Problem 5.2 remain open.

Lean 验证了第 3、4 节的八项编号结果。谱隙上界适用于五重纳米管的两个分量、奇数长度六重纳米管的整个重构图，以及偶数长度情形的最大分量。普查覆盖到 $C_{60}$ 为止的 5,770 个富勒烯异构体。猜想 5.1 和开放问题 5.2 仍未解决。

- [Lean sources](series/01-cubic-graphs/parity_tunneling_spectral/lean/ParityTunneling/) · [Proof map · 定理对照表](series/01-cubic-graphs/parity_tunneling_spectral/lean/README.md) · [Axiom audit](series/01-cubic-graphs/parity_tunneling_spectral/lean/Audit.lean) · [Kernel replay](series/01-cubic-graphs/parity_tunneling_spectral/lean/Replay.lean)
- [C++17](series/01-cubic-graphs/parity_tunneling_spectral/fullerene_kempe_census.cpp) · [Python verifier](series/01-cubic-graphs/parity_tunneling_spectral/verify_parity_tunneling.py)
- [LaTeX](series/01-cubic-graphs/parity_tunneling_spectral/parity_tunneling_spectral.tex) · [Project notes · 项目说明](series/01-cubic-graphs/parity_tunneling_spectral/README.md)

</details>
</td>
<td valign="top"><a href="preprint/AI4MATH-01-A3.pdf"><strong>PDF</strong></a></td>
<td valign="top"><a href="series/01-cubic-graphs/parity_tunneling_spectral/parity_tunneling_spectral.zip">ZIP</a></td>
<td valign="top"><a href="https://rongjun-anu.github.io/AI4MATH/#cite-01-A3" title="Cite A3 · 引用 A3">Cite</a></td>
</tr>
</table>

<a name="matchings"></a>

### B　Matchings, covers and flows · 匹配、覆盖与流

<table>
<tr>
<td width="100%" valign="top">
<a name="perfect-matchings-of-fullerene-nanotubes"></a>
<details>
<summary><strong>B1 · Perfect matchings of nanotubes</strong>　富勒烯纳米管的完美匹配</summary>

**Exact Alternating-Cycle Reconfiguration Thresholds for Perfect Matchings of Fullerene Nanotubes**<br>
**富勒烯纳米管完美匹配的交错圈重构精确阈值**<br>
<sub>Gemini 4 Neon, GPT 6.3 Astra and Igniz　·　Proof completed December 12, 2026.</sub>

[English paper](series/01-cubic-graphs/fullerene_pm_reconfiguration/fullerene_pm_reconfiguration.md) · [中文论文](series/01-cubic-graphs/fullerene_pm_reconfiguration/fullerene_pm_reconfiguration_CN.md)

Guide · [How long must a flip be?](series/01-cubic-graphs/fullerene_pm_reconfiguration/guide.html)<br>
中文交互导读 · [交错圈要多长才能连通所有匹配？](series/01-cubic-graphs/fullerene_pm_reconfiguration/guide_CN.html)

For capped nanotubes with $k\ge 2$ cuts, the shortest alternating cycle that changes flux has length $4k$. Connecting all perfect matchings takes cycles of length up to $4k$ on five-column tubes and $\max\{12,4k\}$ on six-column tubes. The paper also gives the thresholds within each sector and the components at length bound eight in the three sectors where seam parity matters.

对于有 $k$ 个截面（$k\ge 2$）的封端纳米管，能改变通量的最短交错圈长度为 $4k$。要连通所有完美匹配，五列管和六列管的圈长阈值分别为 $4k$ 和 $\max\{12,4k\}$。论文还确定了各个扇区内的阈值，并给出了三个受接缝奇偶性影响的扇区在圈长上限为 8 时的分量分类。

**Lean 4 verification and code · 形式化验证与源代码**

Lean proves all 17 numbered results from the indexed incidences and verified finite certificates. The eleven-graph census and the 52-vertex example are separate computational comparisons.

Lean 从带编号的关联关系和经过验证的有限证书出发，证明了全部 17 项编号结果。另用程序对 11 张图进行普查，并比较了一个 52 个顶点的例子。

- [Lean sources](series/01-cubic-graphs/fullerene_pm_reconfiguration/lean/Fullerene.lean) · [Proof map · 定理对照表](series/01-cubic-graphs/fullerene_pm_reconfiguration/lean/README.md) · [Axiom audit](series/01-cubic-graphs/fullerene_pm_reconfiguration/lean/Audit.lean)
- [C++17](series/01-cubic-graphs/fullerene_pm_reconfiguration/fullerene_pm_reconfig.cpp) · [Python verifier](series/01-cubic-graphs/fullerene_pm_reconfiguration/verify_pm_reconfig.py) · [Component sizes](series/01-cubic-graphs/fullerene_pm_reconfiguration/census.txt)
- [Matching flip · 匹配翻转动画](series/01-cubic-graphs/fullerene_pm_reconfiguration/assets/flip.gif) · [Flip diagram · 翻转示意图](series/01-cubic-graphs/fullerene_pm_reconfiguration/assets/flip.png)
- [LaTeX](series/01-cubic-graphs/fullerene_pm_reconfiguration/fullerene_pm_reconfiguration.tex) · [Project notes · 项目说明](series/01-cubic-graphs/fullerene_pm_reconfiguration/README.md) · [File checksums · 文件校验和](series/01-cubic-graphs/fullerene_pm_reconfiguration/SHA256SUMS)

</details>
</td>
<td valign="top"><a href="preprint/AI4MATH-01-B1.pdf"><strong>PDF</strong></a></td>
<td valign="top"><a href="series/01-cubic-graphs/fullerene_pm_reconfiguration/fullerene_pm_reconfiguration.zip">ZIP</a></td>
<td valign="top"><a href="https://rongjun-anu.github.io/AI4MATH/#cite-01-B1" title="Cite B1 · 引用 B1">Cite</a></td>
</tr>
<tr>
<td width="100%" valign="top">
<a name="perfect-matching-covers-of-flower-snarks"></a>
<details>
<summary><strong>B2 · Matching covers of flower snarks</strong>　花形斯纳克图的完美匹配覆盖</summary>

**Reconfiguring Perfect-Matching Covers of Flower Snarks**<br>
**花形斯纳克图上完美匹配覆盖的重构**<br>
<sub>Gemini 4 Neon, GPT 6.3 Astra and Igniz　·　Proof completed December 12, 2026.</sub>

[English paper](series/01-cubic-graphs/snark_cover_reconfiguration/flower_snark_covers.md) · [中文论文](series/01-cubic-graphs/snark_cover_reconfiguration/flower_snark_covers_CN.md)

Guide · [When do four matchings close?](series/01-cubic-graphs/snark_cover_reconfiguration/guide.html)<br>
中文交互导读 · [四个匹配何时能闭合？](series/01-cubic-graphs/snark_cover_reconfiguration/guide_CN.html)

Fix the doubled matching of a four-cover on the flower snark $J_k$. For odd $k\ge 5$, the covers still occupy at least $5\cdot 2^{k-5}$ components, even with pair exchanges and single-layer flips. A Berge–Fulkerson cover realizes a prescribed direction word exactly when at least three claws are mixed.

在花形斯纳克图 $J_k$ 的四覆盖中固定二重匹配。对奇数 $k\ge 5$，即使允许成对交换和单层翻转，这些覆盖仍分布在至少 $5\cdot 2^{k-5}$ 个分量中。一个方向词能由 Berge–Fulkerson 覆盖实现，当且仅当至少有三个爪处于混合状态。

**Lean 4 verification and code · 形式化验证与源代码**

Lean proves the five numbered results from the graph’s incidences, including both move invariants, the closure criterion, sharp deficit bounds, counts up to layer order and component bounds. It also verifies the five-layer search reduction and the table arithmetic. Two independent programs enumerate the components of seven graphs in Section 5.

Lean 从图的关联关系证明了全部五项编号结果，涵盖两种变换的不变量、闭合判据、缺额的锐界、忽略层的排列顺序后的覆盖数及分量数的界。Lean 还验证了五层搜索的化简及表中算术。第 5 节中七张图的分量由两个独立程序枚举。

- [Lean sources](series/01-cubic-graphs/snark_cover_reconfiguration/lean/SnarkCovers.lean) · [Proof map · 定理对照表](series/01-cubic-graphs/snark_cover_reconfiguration/lean/README.md) · [Axiom audit](series/01-cubic-graphs/snark_cover_reconfiguration/lean/Audit.lean)
- [C++17](series/01-cubic-graphs/snark_cover_reconfiguration/cover_census.cpp) · [Python verifier](series/01-cubic-graphs/snark_cover_reconfiguration/verify_covers.py) · [Component sizes](series/01-cubic-graphs/snark_cover_reconfiguration/census.txt)
- [Swapping labels A and C · 标号 A 与 C 的交换动画](series/01-cubic-graphs/snark_cover_reconfiguration/rail_swaps.gif) · [Final configuration · 交换结果图](series/01-cubic-graphs/snark_cover_reconfiguration/rail_result.png)
- [LaTeX](series/01-cubic-graphs/snark_cover_reconfiguration/flower_snark_covers.tex) · [Project notes · 项目说明](series/01-cubic-graphs/snark_cover_reconfiguration/README.md)

</details>
</td>
<td valign="top"><a href="preprint/AI4MATH-01-B2.pdf"><strong>PDF</strong></a></td>
<td valign="top"><a href="series/01-cubic-graphs/snark_cover_reconfiguration/snark_cover_reconfiguration.zip">ZIP</a></td>
<td valign="top"><a href="https://rongjun-anu.github.io/AI4MATH/#cite-01-B2" title="Cite B2 · 引用 B2">Cite</a></td>
</tr>
<tr>
<td width="100%" valign="top">
<a name="kempe-reconfiguration-of-5-cycle-double-covers"></a>
<details>
<summary><strong>B3 · Five-color cycle double covers</strong>　斯纳克图的五色圈双覆盖</summary>

**Kempe Reconfiguration of 5-Cycle Double Covers on Snarks: Petersen Subdivisions, Exact Truncation Doubling, and Frozen Embeddings**<br>
**斯纳克图上五色圈双覆盖的 Kempe 重构：彼得森图的细分、顶点截断下分支数的精确倍增与冻结嵌入**<br>
<sub>Gemini 4 Neon, GPT 6.3 Astra and Igniz　·　Proof completed December 12, 2026.</sub>

[English paper](series/01-cubic-graphs/snark_5cdc_reconfiguration/snark_5cdc_reconfiguration.md) · [中文论文](series/01-cubic-graphs/snark_5cdc_reconfiguration/snark_5cdc_reconfiguration_CN.md)

Guide · [Two components, 50 covers](series/01-cubic-graphs/snark_5cdc_reconfiguration/guide.html)<br>
中文交互导读 · [彼得森图上的两片连通区域](series/01-cubic-graphs/snark_5cdc_reconfiguration/guide_CN.html)

The Petersen graph has 50 unordered five-color cycle double covers. Their switch graph consists of two disjoint subdivisions of the Petersen graph. Every switch between distinct states reverses orientability. In a cubic graph with no four-color cycle double cover, expanding a vertex to a triangle turns each component of size $s$ into two of sizes $s$ and $2s$.

彼得森图有 50 个无序五色圈双覆盖。它们的坎普重构图由两个互不相交的彼得森图细分组成。不同状态之间的每次切换都会改变可定向性。在不存在四色圈双覆盖的立方图上，将一个顶点展开为三角形，每个大小为 $s$ 的分量就变成大小分别为 $s$ 和 $2s$ 的两个分量。

**Lean 4 verification and code · 形式化验证与源代码**

Lean proves Theorems 2.1, 3.1 and 4.1 and Corollary 4.2 in the incidence and circuit model. It checks all 15 census rows, the four Blanuša 1 subdivisions and the full frozen flower orbit. Surface names use classical surface classification. The count of six nontrivial snarks of order 20 comes from Brinkmann et al.

Lean 在关联关系与回路模型中证明了定理 2.1、3.1、4.1 和推论 4.2，并验证了普查表的 15 行、Blanuša 1 图的四个细分和完整的花形斯纳克图冻结轨道。曲面的识别依据经典曲面分类定理。20 阶非平凡斯纳克图共六张的结论来自 Brinkmann 等人。

- [Lean sources](series/01-cubic-graphs/snark_5cdc_reconfiguration/lean/FiveCDC.lean) · [Proof map · 定理对照表](series/01-cubic-graphs/snark_5cdc_reconfiguration/lean/README.md) · [Axiom audit](series/01-cubic-graphs/snark_5cdc_reconfiguration/lean/Audit.lean) · [Kernel replay](series/01-cubic-graphs/snark_5cdc_reconfiguration/lean/Replay.lean)
- [Switch animation · 切换动画](series/01-cubic-graphs/snark_5cdc_reconfiguration/petersen_switch.gif) · [C++17](series/01-cubic-graphs/snark_5cdc_reconfiguration/snark_5cdc_reconfig.cpp) · [Python verifier](series/01-cubic-graphs/snark_5cdc_reconfiguration/verify_snark_5cdc.py) · [Component sizes](series/01-cubic-graphs/snark_5cdc_reconfiguration/census.txt)
- [LaTeX](series/01-cubic-graphs/snark_5cdc_reconfiguration/snark_5cdc_reconfiguration.tex) · [Project notes · 项目说明](series/01-cubic-graphs/snark_5cdc_reconfiguration/README.md) · [File checksums · 文件校验和](series/01-cubic-graphs/snark_5cdc_reconfiguration/SHA256SUMS)

</details>
</td>
<td valign="top"><a href="preprint/AI4MATH-01-B3.pdf"><strong>PDF</strong></a></td>
<td valign="top"><a href="series/01-cubic-graphs/snark_5cdc_reconfiguration/snark_5cdc_reconfiguration.zip">ZIP</a></td>
<td valign="top"><a href="https://rongjun-anu.github.io/AI4MATH/#cite-01-B3" title="Cite B3 · 引用 B3">Cite</a></td>
</tr>
<tr>
<td width="100%" valign="top">
<a name="branching-thresholds-for-cubic-flows"></a>
<details>
<summary><strong>B4 · Branching thresholds for cubic flows</strong>　三次图上流的分支阈值</summary>

**Branching thresholds for cyclic and integer flows on cubic graphs**<br>
**三次图上循环群流与整数流的分支阈值**<br>
<sub>Gemini 4 Neon, GPT 6.3 Astra and Igniz　·　Proof completed December 12, 2026.</sub>

[English paper](series/01-cubic-graphs/z4_flow_reconfig/z4_flow_reconfig.md) · [中文论文](series/01-cubic-graphs/z4_flow_reconfig/z4_flow_reconfig_CN.md)

Guide · [How many vertices have to branch?](series/01-cubic-graphs/z4_flow_reconfig/guide.html)<br>
中文交互导读 · [至少需要多少个分支顶点？](series/01-cubic-graphs/z4_flow_reconfig/guide_CN.html)

After $k$ rounds of truncating every vertex of $K_4$, the branching threshold is $2\cdot 3^k$ for cyclic and integer 4-flows and zero for Klein flows. On the five-lane nanotubes of every length $k\ge 2$, a prescribed matching survives every cycle move.

对 $K_4$ 连续做 $k$ 轮全顶点截断后，循环群流与整数 4-流的分支阈值均为 $2\cdot 3^k$，克莱因四元群流的阈值为零。在任意长度 $k\ge 2$ 的五列纳米管上，有一个指定的匹配在每次圈变换下都保持不变。

**Lean 4 verification and code · 形式化验证与源代码**

Lean proves all 14 numbered results, including the cut implications and the induction over tube length. The separate census compares cyclic and Klein thresholds on 812 fullerenes.

Lean 证明了全部 14 项编号结果，包括由割得到的推论和对管长的归纳证明。另用程序比较了 812 个富勒烯图的循环群流和克莱因四元群流阈值。

- [Lean sources](series/01-cubic-graphs/z4_flow_reconfig/lean/Z4.lean) · [Proof map · 定理对照表](series/01-cubic-graphs/z4_flow_reconfig/lean/README.md) · [Axiom audit](series/01-cubic-graphs/z4_flow_reconfig/lean/Audit.lean)
- [C++20](series/01-cubic-graphs/z4_flow_reconfig/z4_fullerene_census_mt.cpp) · [Python verifier](series/01-cubic-graphs/z4_flow_reconfig/verify_all_theorems.py) · [Census data](series/01-cubic-graphs/z4_flow_reconfig/census.csv)
- [Triangle expansion · 三角形展开动画](series/01-cubic-graphs/z4_flow_reconfig/tetrahedron.gif) · [Tetrahedron diagram · 四面体展开示意图](series/01-cubic-graphs/z4_flow_reconfig/tetrahedron.png)
- [LaTeX](series/01-cubic-graphs/z4_flow_reconfig/z4_flow_reconfig.tex) · [Project notes · 项目说明](series/01-cubic-graphs/z4_flow_reconfig/README.md)

</details>
</td>
<td valign="top"><a href="preprint/AI4MATH-01-B4.pdf"><strong>PDF</strong></a></td>
<td valign="top"><a href="series/01-cubic-graphs/z4_flow_reconfig/z4_flow_reconfig.zip">ZIP</a></td>
<td valign="top"><a href="https://rongjun-anu.github.io/AI4MATH/#cite-01-B4" title="Cite B4 · 引用 B4">Cite</a></td>
</tr>
</table>

<a name="homology"></a>

### C　Homology and colorings · 同调与着色

<table>
<tr>
<td width="100%" valign="top">
<a name="homological-obstructions-to-tait-colorings"></a>
<details>
<summary><strong>C1 · Obstructions to Tait colorings</strong>　曲面上斯纳克图的同调障碍</summary>

**Homological Sum-Free Obstructions to Tait Colorings of Snarks on Surfaces**<br>
**曲面上斯纳克图泰特着色的同调无和障碍**<br>
<sub>Gemini 4 Neon, GPT 6.3 Astra and Igniz　·　Proof completed December 10, 2026.</sub>

[English paper](series/01-cubic-graphs/homological_snark/homological_snark_obstructions.md) · [中文论文](series/01-cubic-graphs/homological_snark/homological_snark_obstructions_CN.md)

Guide · [Can a surface rule out three colors?](series/01-cubic-graphs/homological_snark/interactive_guide_homological_snark_obstructions.html)<br>
中文交互导读 · [曲面能排除三边着色吗？](series/01-cubic-graphs/homological_snark/interactive_guide_homological_snark_obstructions_CN.html)

On the projective plane all six 2-factors of the Petersen graph have the same nonzero homology class, which rules out a Tait coloring. For every other cyclically 4-edge-connected snark, no continuous map to a closed surface of first mod-two Betti number at most three gives a sum-free image of the 2-factors. The flower snarks $J_k$ have sum-free rank $2k$ for odd $k\ge 5$. The two Blanuša snarks first achieve sum-free images at orientable genera three and four, respectively.

彼得森图嵌入射影平面后，六个 2-因子都代表同一个非零同调类，从而排除了泰特着色。对彼得森图以外的循环 4-边连通斯纳克图，若闭曲面的模二第一贝蒂数至多为 3，则任何连续映射都无法让这些 2-因子的像构成无和集。奇数 $k\ge 5$ 时，花形斯纳克图 $J_k$ 的无和秩为 $2k$。两张 Blanuša 图实现无和像所需的最小可定向亏格分别为 3 和 4。

**Lean 4 verification and code · 形式化验证与源代码**

Lean verifies Theorems 3.1, 4.1 and 5.1. The cellular obstructions apply to arbitrary cellular embeddings. The orientable genus computations use oriented polygon gluings and rotation systems.

Lean 验证了定理 3.1、4.1 和 5.1。有关障碍的结论覆盖所有胞腔嵌入。可定向亏格的计算使用有向多边形粘合与旋转系统。

- [Lean sources](series/01-cubic-graphs/homological_snark/lean/HomologicalSnark/) · [Proof map · 定理对照表](series/01-cubic-graphs/homological_snark/lean/README.md) · [Axiom audit](series/01-cubic-graphs/homological_snark/lean/Audit.lean) · [Kernel replay](series/01-cubic-graphs/homological_snark/lean/ReplayLibrary.lean)
- [C++17](series/01-cubic-graphs/homological_snark/homological_snark_engine.cpp) · [Python verifier](series/01-cubic-graphs/homological_snark/verify_homological_snarks.py)
- [LaTeX](series/01-cubic-graphs/homological_snark/homological_snark_obstructions.tex) · [Project notes · 项目说明](series/01-cubic-graphs/homological_snark/README.md)

</details>
</td>
<td valign="top"><a href="preprint/AI4MATH-01-C1.pdf"><strong>PDF</strong></a></td>
<td valign="top"><a href="series/01-cubic-graphs/homological_snark/homological_snark.zip">ZIP</a></td>
<td valign="top"><a href="https://rongjun-anu.github.io/AI4MATH/#cite-01-C1" title="Cite C1 · 引用 C1">Cite</a></td>
</tr>
<tr>
<td width="100%" valign="top">
<a name="homological-sum-free-rank-bounds-on-snarks"></a>
<details>
<summary><strong>C2 · Sum-free ranks of snarks</strong>　斯纳克图的同调无和秩</summary>

**Bounded and Unbounded Homological Sum-Free Obstructions on Snarks: Four-Pole Saturation, Exact Blanuša Plateaux, Goldberg Linear Divergence, and Orthogonality with Oddness and Resistance**<br>
**斯纳克图上有界与无界的同调无和障碍：四极片段的饱和性、Blanuša 图族的精确秩平台值、Goldberg 图族的线性增长及与奇度、抵抗度的正交性**<br>
<sub>Gemini 4 Neon, GPT 6.3 Astra and Igniz　·　Proof completed December 13, 2026.</sub>

[English paper](series/01-cubic-graphs/snark_sum_free_rank_bounds/snark_sum_free_rank_bounds.md) · [中文论文](series/01-cubic-graphs/snark_sum_free_rank_bounds/snark_sum_free_rank_bounds_CN.md)

Guide · [How many bits rule out a coloring?](series/01-cubic-graphs/snark_sum_free_rank_bounds/interactive_guide_snark_sum_free_rank_bounds.html)<br>
中文交互导读 · [排除三边着色需要几位信息？](series/01-cubic-graphs/snark_sum_free_rank_bounds/interactive_guide_snark_sum_free_rank_bounds_CN.html)

The two Blanuša families have ranks 4 and 5 at $k=2$, then 5 and 6 for every $k\ge 3$. The Goldberg graph on $8k$ vertices has rank at least $k$ for odd $k\ge 5$. A ring construction keeps the rank at most 5 while oddness and resistance grow without bound.

两个 Blanuša 图族在 $k=2$ 时的无和秩分别为 4 和 5，在 $k\ge 3$ 时分别稳定在 5 和 6。对奇数 $k\ge 5$，顶点数为 $8k$ 的 Goldberg 图的秩至少为 $k$。另一个环状构造使奇度和抵抗度可以任意大，同时将秩控制在 5 以内。

**Lean 4 verification and code · 形式化验证与源代码**

Lean verifies the exact census of 954 optimal kernels across 15 snarks and two four-poles. The proof map also identifies the family bounds and the assumptions of each formal statement.

Lean 逐项验证了 15 张斯纳克图和两个四极片段的精确枚举结果，共有 954 个最优核。定理对照表另列出各图族的秩界及每条形式化陈述的假设。

- [Lean sources](series/01-cubic-graphs/snark_sum_free_rank_bounds/lean/SnarkRank.lean) · [Proof map · 定理对照表](series/01-cubic-graphs/snark_sum_free_rank_bounds/lean/README.md) · [Axiom audit](series/01-cubic-graphs/snark_sum_free_rank_bounds/lean/Audit.lean) · [Kernel replay](series/01-cubic-graphs/snark_sum_free_rank_bounds/lean/Replay.lean)
- [C++17](series/01-cubic-graphs/snark_sum_free_rank_bounds/snark_sum_free_rank_bounds_engine.cpp) · [Python verifier](series/01-cubic-graphs/snark_sum_free_rank_bounds/verify_snark_sum_free_rank_bounds.py)
- [LaTeX](series/01-cubic-graphs/snark_sum_free_rank_bounds/snark_sum_free_rank_bounds.tex) · [Project notes · 项目说明](series/01-cubic-graphs/snark_sum_free_rank_bounds/README.md) · [File checksums · 文件校验和](series/01-cubic-graphs/snark_sum_free_rank_bounds/SHA256SUMS)

</details>
</td>
<td valign="top"><a href="preprint/AI4MATH-01-C2.pdf"><strong>PDF</strong></a></td>
<td valign="top"><a href="series/01-cubic-graphs/snark_sum_free_rank_bounds/snark_sum_free_rank_bounds.zip">ZIP</a></td>
<td valign="top"><a href="https://rongjun-anu.github.io/AI4MATH/#cite-01-C2" title="Cite C2 · 引用 C2">Cite</a></td>
</tr>
<tr>
<td width="100%" valign="top">
<a name="foam-homology-of-fullerenes-and-surface-embedded-webs"></a>
<details>
<summary><strong>C3 · Foam homology of cubic webs</strong>　三价网的泡沫同调</summary>

**Equivariant SL(3) Foam Homology of Planar and Surface-Embedded Cubic Webs**<br>
**平面及曲面嵌入三价网的等变 SL(3) 泡沫同调**<br>
<sub>Gemini 4 Neon, GPT 6.3 Astra and Igniz　·　Proof completed December 21, 2026.</sub>

[English paper](series/01-cubic-graphs/jflat_foam_fullerenes/jflat_foam_fullerenes.md) · [中文论文](series/01-cubic-graphs/jflat_foam_fullerenes/jflat_foam_fullerenes_CN.md)

Guide · [Why 60 colorings give 58 states](series/01-cubic-graphs/jflat_foam_fullerenes/interactive_guide_jflat_foam_fullerenes.html)<br>
中文交互导读 · [为什么 60 种着色给出 58 维态空间？](series/01-cubic-graphs/jflat_foam_fullerenes/interactive_guide_jflat_foam_fullerenes_CN.html)

The dodecahedron has 60 Tait colorings, yet its ordinary foam space has dimension 58. For the fullerene $W_4$ the numbers are 180 and 178. The paper compares the marked-edge calculation on $W_4$ with Boozer’s published result and gives an independent example on $C_{30}$ no. 2. For bipartite cubic graphs on the torus it characterizes when Kempe moves preserving one matching can bring the vertex charge to zero.

正十二面体有 60 种泰特着色，普通泡沫态空间的维数却是 58。对 $W_4$，相应的两个数是 180 和 178。论文将 $W_4$ 的标记边计算与 Boozer 发表的结果逐项比较，并给出第 2 号 $C_{30}$ 富勒烯上的独立例子。对环面上的二部立方图，论文给出了保持一个匹配的坎普变换能将顶点电荷降为零的充要条件。

**Partial Lean 4 formalization and code · 部分形式化验证与源代码**

The Lean formalization is partial. It proves the dimension arguments under explicit geometric and evaluation hypotheses. The proof map separates native checks from the steps proved in the manuscript.

本篇只完成了部分形式化。Lean 在明确的几何与求值假设下证明了维数结论。定理对照表分别列出原生计算检查和论文中给出书面证明的步骤。

- [Lean sources](series/01-cubic-graphs/jflat_foam_fullerenes/lean/JFlat.lean) · [Proof map · 定理对照表](series/01-cubic-graphs/jflat_foam_fullerenes/lean/README.md) · [Axiom audit](series/01-cubic-graphs/jflat_foam_fullerenes/lean/Audit.lean) · [Kernel replay](series/01-cubic-graphs/jflat_foam_fullerenes/lean/Replay.lean)
- [C++17](series/01-cubic-graphs/jflat_foam_fullerenes/jflat_foam_engine.cpp) · [Python verifier](series/01-cubic-graphs/jflat_foam_fullerenes/verify_jflat_theorems.py) · [Four-by-four minor](series/01-cubic-graphs/jflat_foam_fullerenes/supplement/marked_minor.py) · [Reproduction instructions](series/01-cubic-graphs/jflat_foam_fullerenes/supplement/README.md)
- [Two-color circuit on the dodecahedron · 正十二面体上的双色回路动画](series/01-cubic-graphs/jflat_foam_fullerenes/assets/dodecahedron.gif)
- [LaTeX](series/01-cubic-graphs/jflat_foam_fullerenes/jflat_foam_fullerenes.tex) · [Project notes · 项目说明](series/01-cubic-graphs/jflat_foam_fullerenes/README.md) · [ZIP checksum · 压缩包校验和](series/01-cubic-graphs/jflat_foam_fullerenes/jflat_foam_fullerenes.zip.sha256) · [File checksums · 文件校验和](series/01-cubic-graphs/jflat_foam_fullerenes/SHA256SUMS)

</details>
</td>
<td valign="top"><a href="preprint/AI4MATH-01-C3.pdf"><strong>PDF</strong></a></td>
<td valign="top"><a href="series/01-cubic-graphs/jflat_foam_fullerenes/jflat_foam_fullerenes.zip">ZIP</a></td>
<td valign="top"><a href="https://rongjun-anu.github.io/AI4MATH/#cite-01-C3" title="Cite C3 · 引用 C3">Cite</a></td>
</tr>
</table>

<a name="series-02"></a>

## Series 02 · Supercritical Arithmetic Tensor Geometry (SATG)<br><span lang="zh-Hans">超临界算术张量几何</span>

[Series index · 系列目录](series/02-satg/) · [ZIP checksums · 压缩包校验和](Series02-ZIP-SHA256SUMS)

### A　Trilinear exponential sums · 三线性指数和

<table>
<tr>
<td width="100%" valign="top">
<a name="trilinear-resonances"></a>
<details>
<summary><strong>02-A1 · Common characters in trilinear sums</strong>　三线性和中的共同特征标</summary>

**Sharp magnitude and common-character stability for weighted trilinear exponential sums on intervals**<br>
**区间上加权三线性指数和的精确渐近式与共同特征标稳定性**<br>
<sub>KIMI K3.1 Pro, GEMINI 4 Neon, GPT Astra 6.3 and Igniz　·　Proof completed December 23, 2026.</sub>

[English paper](series/02-satg/trilinear_resonances/trilinear_resonances.md) · [中文论文](series/02-satg/trilinear_resonances/trilinear_resonances_CN.md)

Guide · [One character, three phases](series/02-satg/trilinear_resonances/interactive_guide_trilinear_resonances.html)<br>
中文交互导读 · [一个特征标，三个相位](series/02-satg/trilinear_resonances/interactive_guide_trilinear_resonances_CN.html)

How large can a trilinear exponential sum be if each of its three weights has modulus at most one at every entry? For the interval $(L,2L]$, fixed $1<\beta<9/7$, primes $2L<p\le L^\beta$ and $p\nmid h$, the maximum is asymptotic to $L^3/\sqrt{p-1}$. When $\lvert T\rvert/Q$ tends to one, with $Q$ the actual maximum, the three weights approach the conjugate of a single nonprincipal character in mean square. Each weight may have its own constant phase. The endpoint $\beta=9/7$ and the sharp result at $p\asymp L^{4/3}$ remain open.

三组复权的每一项模长都不超过 1 时，三线性指数和的模最大能有多大？在区间 $(L,2L]$ 上，固定 $1<\beta<9/7$，若素数满足 $2L<p\le L^\beta$ 且 $p\nmid h$，则最大值渐近等于 $L^3/\sqrt{p-1}$。当和的模与实际最大值之比趋于 1 时，三组权都在均方意义下逼近同一个非主特征标的共轭，各自可带一个独立的常相位因子。端点 $\beta=9/7$ 和 $p\asymp L^{4/3}$ 时的精确结论仍未解决。

**Lean 4 verification and external input · Lean 4 验证与外部输入**

Lean proves the finite identities, the lower bound and the interval Pólya–Vinogradov estimate. The main theorem and the general upper bound take the [Chen–Gupta–Li large-values estimate](https://arxiv.org/pdf/2507.08296v2) as an explicit hypothesis. The proof map identifies each use.

Lean 已验证有限恒等式、下界以及区间形式的波利亚–维诺格拉多夫不等式。主定理和一般上界将 Chen–Gupta–Li 的大值估计作为显式假设。定理对照表列出了各处依赖。

- [Lean sources](series/02-satg/trilinear_resonances/lean/SATG/Main.lean) · [Proof map · 定理对照表](series/02-satg/trilinear_resonances/lean/README.md) · [Axiom audit](series/02-satg/trilinear_resonances/lean/AllDeclarations.lean) · [Kernel replay](series/02-satg/trilinear_resonances/lean/replay.sh)
- [C++17](series/02-satg/trilinear_resonances/trilinear_resonances.cpp) · [Python verifier](series/02-satg/trilinear_resonances/checks/exact_check.py) · [Reproduction instructions](series/02-satg/trilinear_resonances/checks/README.md)
- [Ten frequency windows · 十个频率窗口的动画](series/02-satg/trilinear_resonances/assets/windows.gif)
- [LaTeX](series/02-satg/trilinear_resonances/trilinear_resonances.tex) · [Project notes · 项目说明](series/02-satg/trilinear_resonances/README.md) · [ZIP checksum · 压缩包校验和](series/02-satg/trilinear_resonances/trilinear_resonances.zip.sha256) · [File checksums · 文件校验和](series/02-satg/trilinear_resonances/SHA256SUMS)

</details>
</td>
<td valign="top"><a href="preprint/AI4MATH-02-A1.pdf"><strong>PDF</strong></a></td>
<td valign="top"><a href="series/02-satg/trilinear_resonances/trilinear_resonances.zip">ZIP</a></td>
<td valign="top"><a href="https://rongjun-anu.github.io/AI4MATH/#cite-02-A1" title="Cite 02-A1 · 引用 02-A1">Cite</a></td>
</tr>
</table>

Found an error? [Open a GitHub issue](https://github.com/Rongjun-ANU/AI4MATH/issues) with the paper ID and the theorem number or command you ran.<br>
如发现问题，欢迎[在 GitHub 上反馈](https://github.com/Rongjun-ANU/AI4MATH/issues)，请注明论文编号及相关定理编号或运行的命令。

[↑ Top · 返回页首](#ai4math)　[↑ Catalogue · 论文目录](#catalogue)

<!-- site-footer -->

---

<p>
  <strong>© 2026 Igniz · AI4MATH</strong><br>
  <span>Code · <span lang="zh-Hans">代码</span> <a href="LICENSES/MIT.txt">MIT</a></span><br>
  <span>Papers &amp; illustrations · <span lang="zh-Hans">论文与图示</span> <a href="LICENSES/CC-BY-4.0.txt">CC BY 4.0</a></span><br>
  <a href="LICENSE">License scope · <span lang="zh-Hans">许可范围</span></a>
</p>
