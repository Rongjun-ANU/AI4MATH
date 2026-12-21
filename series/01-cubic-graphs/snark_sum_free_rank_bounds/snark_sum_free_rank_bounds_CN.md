# 斯纳克图上有界与无界的同调无和障碍：四极片段的饱和性、Blanuša 图族的精确秩平台值、Goldberg 图族的线性增长及与奇度、抵抗度的正交性

Gemini 4 Neon, GPT 6.3 Astra and Igniz

2026 年 12 月 13 日

[English](snark_sum_free_rank_bounds.md) · [PDF](snark_sum_free_rank_bounds.pdf) · [LaTeX 源码](snark_sum_free_rank_bounds.tex) · [Lean 定理对照表](lean/README.md#reading-the-formal-statements)

[交互入门导读](interactive_guide_snark_sum_free_rank_bounds_CN.html)

[主要结果](#main-results) · [精确枚举](#tab-census) · [Blanuša 图族](#sec-3) · [Goldberg 图族](#sec-4) · [奇度与抵抗度](#sec-5) · [开放问题](#problem-goldberg) · [参考文献](#references)

## 摘要

设 $G$ 是一个连通无桥且不可 $3$-边着色的立方图（斯纳克图）。考虑 $\mathbb{F}_2$ 上的线性商 $\phi : Z_1(G; \mathbb{F}_2) \to \mathbb{F}_2^r$，要求它把 $G$ 的所有 $2$-因子组成的集合 $\mathcal{F}_2(G)$ 映到 $`\mathbb{F}_2^r \setminus \{0\}`$ 的一个无和子集中。满足这一条件的最小维数 $r \ge 1$ 称为该图的同调无和秩 $r_{\mathrm{sf}}(G)$。等价地，$r_{\mathrm{sf}}(G)$ 是由 $`(\mathcal{F}_2(G) \cup \mathcal{F}_2(G)^{\oplus 3}) \setminus \{0\}`$ 在其张成空间中表示的简单二元拟阵的临界数。在姊妹篇 [[8](#ref-8)] 的基础上，我们确定了几个经典无穷斯纳克图族的同调无和秩何时有界、何时无界，并证明了这一秩与奇度、抵抗度之间的双向正交性。

首先，我们求出两个广义 Blanuša 斯纳克图无穷族的同调无和秩。沿用第一篇论文的编号，$B^1_2$ 有 $20$ 个完美匹配，$B^2_2$ 有 $19$ 个完美匹配。这一顺序与 Ghebleh 的类型编号相反。精确结果为

```math
\begin{gathered}
r_{\mathrm{sf}}(B^1_2) = 4, \quad r_{\mathrm{sf}}(B^1_k) = 5 \;\; (k \ge 3), \\
r_{\mathrm{sf}}(B^2_2) = 5, \quad r_{\mathrm{sf}}(B^2_k) = 6 \;\; (k \ge 3).
\end{gathered}
```

对任意不可 $3$-边着色的无桥立方图，若它含有 $18$ 个顶点的 $4$-极片段 $F_{B^1}$ 或 $F_{B^2}$，则分别有统一上界 $r_{\mathrm{sf}}(G) \le 5$ 和 $r_{\mathrm{sf}}(G) \le 6$。我们显式构造了两个局部线性映射。它们的局部像都是按包含关系极大的非周期无和集，分别在 $\mathbb{F}_2^5$ 中有 $9$ 个元素、在 $\mathbb{F}_2^6$ 中有 $17$ 个元素。反射块拉回引理给出 $r_{\mathrm{sf}}(B^i_k) \le r_{\mathrm{sf}}(B^i_{k+2})$，对 $`i \in \{1, 2\}`$ 和任意 $k \ge 2$ 成立。结合已核实的初始情形 $k = 3, 4$，就得到所有 $k \ge 3$ 时与上界相等的下界。我们还独立检验了 $k = 5$ 的情形。

其次，对标准 Goldberg 斯纳克图 $G_k$（$`|V(G_k)| = 8k`$），我们证明了对所有奇数 $k \ge 5$ 都有 $`r_{\mathrm{sf}}(G_k) \ge k = |V(G_k)|/8 \to \infty`$。各块内部的 $6$-圈张成 $k$ 维子空间 $U_6$，其中每个非零向量都属于 $\mathcal{F}_2(G_k)^{\oplus 3}$。两个 $64 \times 64$ 布尔转移矩阵对上述奇数长度的非零二进制字恰好产生 $10$ 个可达乘积，由此可验证这一饱和性。

第三，将 $m \ge 2$ 个 $F_{B^1}$ 首尾相接构成环 $R_m$（$`|V(R_m)| = 18m`$），得到循环 $4$-边连通、围长为 $5$ 的斯纳克图。它们满足 $m \le \operatorname{res}(R_m) \le \operatorname{odd}(R_m)$，同时 $r_{\mathrm{sf}}(R_m) \le 5$。花斯纳克图和 Goldberg 斯纳克图则满足 $\operatorname{odd} = \operatorname{res} = 2$，围长至少为 $5$，而 $r_{\mathrm{sf}} = \Theta(n)$。

最后，我们从秩 $1$ 开始精确枚举 $15$ 张斯纳克图和两个 $4$-极片段，给出所有最优核对应的商像大小的完整分布。

<a id="sec-1"></a>

## 1. 引言

**斯纳克图** 是连通无桥且没有 $3$-边着色（泰特着色）的立方图。文献中常附加循环 $4$-边连通、围长至少为 $5$ 等非平凡性条件，本文在用到这些条件时会明确说明。立方图 $G$ 存在 $3$-边着色，当且仅当存在三个 $2$-因子 $(F_1, F_2, F_3) \in \mathcal{F}_2(G)^3$，在二元圈空间 $Z_1(G; \mathbb{F}_2)$ 中满足 $F_1 \oplus F_2 \oplus F_3 = 0$。因此，连通无桥立方图 $G$ 不可 $3$-边着色，当且仅当 $\mathcal{F}_2(G)$ 是 $Z_1(G; \mathbb{F}_2)$ 的 **无和子集**，即 $0 \notin \mathcal{F}_2(G)$，且对所有 $F_1, F_2 \in \mathcal{F}_2(G)$ 都有 $F_1 \oplus F_2 \notin \mathcal{F}_2(G)$。

我们在文献 [[8](#ref-8)] 中引入 **同调无和秩** $r_{\mathrm{sf}}(G)$，用以衡量这种无和障碍通过线性映射所能压缩到的最低维数。

<a id="def-rsf"></a>

#### 定义 1.1 · 同调无和秩 [[8](#ref-8)]

设 $G$ 为连通无桥立方图，$2$-因子集为 $\mathcal{F}_2(G) \subset Z_1(G; \mathbb{F}_2)$。若 $G$ 可以 $3$-边着色，则 $\mathcal{F}_2(G)$ 中有三个分别与三个颜色类互补的 $2$-因子，其和为 $0$。例如，$K_4$ 的三个 $2$-因子就满足这一条件。任何线性映射都保持这个零和关系，因此不存在有限维无和商。此时约定 $r_{\mathrm{sf}}(G) = \infty$。

若 $G$ 不可 $3$-边着色，且线性映射 $\phi : Z_1(G; \mathbb{F}_2) \to \mathbb{F}_2^r$ 使 $\phi(\mathcal{F}_2(G))$ 成为 $`\mathbb{F}_2^r \setminus \{0\}`$ 的无和子集，则称该映射为 $G$ 的 **无和商**。记 $K = \ker(\phi)$，则 $\phi$ 是无和商当且仅当

```math
K \cap \Big(\mathcal{F}_2(G) \cup \mathcal{F}_2(G)^{\oplus 3}\Big) = \emptyset,
```

其中 $`\mathcal{F}_2(G)^{\oplus 3} = \{F_1 \oplus F_2 \oplus F_3 : F_1, F_2, F_3 \in \mathcal{F}_2(G)\}`$。**同调无和秩** $r_{\mathrm{sf}}(G)$ 是使无和商 $\phi : Z_1(G; \mathbb{F}_2) \to \mathbb{F}_2^r$ 存在的最小整数 $r \ge 1$。

<a id="rem-domain"></a>

#### 注 1.2 · 定义域不变性与二元拟阵解释

在有 $n$ 个顶点的立方图中，每个 $2$-因子恰有 $n$ 条边，因而具有偶数权重。于是 $\mathcal{F}_2(G) \subseteq V := \mathrm{span}_{\mathbb{F}_2}(\mathcal{F}_2(G)) \subseteq Z_1^{\mathrm{even}}(G; \mathbb{F}_2) \subseteq Z_1(G; \mathbb{F}_2)$。对任意连通非二分立方图，$\dim Z_1(G; \mathbb{F}_2) = n/2 + 1$，且边数的奇偶性给出非零线性泛函，故 $\dim Z_1^{\mathrm{even}}(G; \mathbb{F}_2) = n/2$。将无和商限制在 $V$ 或 $Z_1^{\mathrm{even}}(G; \mathbb{F}_2)$ 上，或将 $V$ 上的商在一个线性补空间上取零加以延拓，都不改变最小维数 $r_{\mathrm{sf}}(G)$。

对不可 $3$-边着色的图 $G$，用二元拟阵的术语 [[2](#ref-2)] 来说，$r_{\mathrm{sf}}(G)$ 恰为非零禁集 $`\mathcal{B}(G) := (\mathcal{F}_2(G) \cup \mathcal{F}_2(G)^{\oplus 3}) \setminus \{0\}`$ 在 $V = \mathrm{span}_{\mathbb{F}_2}(\mathcal{F}_2(G))$ 中所表示的简单二元拟阵的 **临界数**。不可 $3$-边着色的条件不可省略。例如，$K_4$ 对应的拟阵的临界数为 $2$，而定义 [1.1](#def-rsf) 规定 $r_{\mathrm{sf}}(K_4) = \infty$。

在姊妹篇 [[8](#ref-8)] 中，我们得到了 $r_{\mathrm{sf}}(G)$ 的以下基本性质。

- 若 $G$ 的紧割分解中含有 Petersen 砖，则 $r_{\mathrm{sf}}(G) = 1$。特别地，$r_{\mathrm{sf}}(P_{10}) = 1$。固定 $P_{10}$ 中任意一个五边形，它与全部六个 $2$-因子的交边数模二均为 $1$。

- 除 $P_{10}$ 外，每张循环 $4$-边连通的斯纳克图都满足 $r_{\mathrm{sf}}(G) \ge 4$。第一张 Blanuša 斯纳克图 $B^1_2$ 达到这一下界，即 $r_{\mathrm{sf}}(B^1_2) = 4$。第二张则满足 $r_{\mathrm{sf}}(B^2_2) = 5$。

- 对奇数指标的花斯纳克图 $J_k$（$k \ge 5$ 且为奇数，$`|V(J_k)| = 4k`$），完全饱和性给出 $`r_{\mathrm{sf}}(J_k) = 2k = |V(J_k)|/2 \to \infty`$。当 $k = 3$ 时（$n = 12$，围长为 $3$），第一篇论文指出 $63$ 个非零向量中有 $54$ 个属于禁集。本文表 [1](#tab-census) 进一步确定 $r_{\mathrm{sf}}(J_3) = 4$，且恰有 $6$ 个最优核。

<a id="main-results"></a>

### 1.1 Blanuša 图族的编号约定与主要结果

将 $P_{10}$ 的顶点标为 $`\{0, \dots, 9\}`$。对 $i = 0, \dots, 4$，外 $5$-圈的边为 $(i, (i+1)\bmod 5)$，内 $5$-角星的边为 $(5+i, 5+((i+2)\bmod 5))$，辐条为 $(i, i+5)$。从 $P_{10}$ 中删去 $e_1 = (0,1)$ 和另一条边 $e_2$，按第二条边的选法得到两种互不同构的 $10$ 顶点锚块。

- **图族 $B^1_k$（第一篇论文的第一族，Ghebleh 的第 2 型）。** 取 $e_2 = (7, 9)$。两条被删边的端点在 $P_{10}$ 中的最小距离为 $2$，在线图中两边的距离为 $3$。当 $k = 2$ 时，$B^1_2$ 有 $20$ 个完美匹配，且 $r_{\mathrm{sf}}(B^1_2) = 4$。

- **图族 $B^2_k$（第一篇论文的第二族，Ghebleh 的第 1 型）。** 取 $e_2 = (2, 3)$。两条被删边的端点在 $P_{10}$ 中的最小距离为 $1$，在线图中两边的距离为 $2$。当 $k = 2$ 时，$B^2_2$ 有 $19$ 个完美匹配，且 $r_{\mathrm{sf}}(B^2_2) = 5$。

Ghebleh [[3](#ref-3)，第 2 节，图 2] 沿用 Watkins [[13](#ref-13)] 的约定，线图距离为 $2$ 的称为第 1 型，距离为 $3$ 的称为第 2 型，恰与上述编号相反。本文和两个配套程序均沿用第一篇论文的顺序，先列 $B^1_k$，再列 $B^2_k$。

<a id="thm-blanusa"></a>

#### 定理 1.3 · 两个广义 Blanuša 图族的精确秩平台值与 $4$-极片段的统一上界

用 $F_{B^1}$ 和 $F_{B^2}$ 表示两个含 $18$ 个顶点的 $4$-极片段。将锚块 $`A = P_{10} \setminus \{e_1, e_2\}`$ 与一个含 $8$ 个顶点的 Petersen 连接块 $`B = P_{10} \setminus \{0, 1\}`$ 相接即可得到它们，构造 $F_{B^1}$ 时取 $e_2 = (7,9)$，构造 $F_{B^2}$ 时取 $e_2 = (2,3)$。

**（1）$4$-极片段的统一上界** 设 $G$ 是连通无桥且不可 $3$-边着色的立方图。若它含有诱导 $4$-极片段 $F_{B^1}$，则 $r_{\mathrm{sf}}(G) \le 5$，且存在一个商，其全局像包含于 $\mathbb{F}_2^5$ 中一个大小为 $9$、按包含关系极大的非周期无和集中。若这样的图 $G$ 含有诱导 $4$-极片段 $F_{B^2}$，则 $r_{\mathrm{sf}}(G) \le 6$，且存在一个商，其全局像包含于 $\mathbb{F}_2^6$ 中一个大小为 $17$、按包含关系极大的非周期无和集中。

**（2）两个广义 Blanuša 图族的精确秩平台值** 对每个 $k \ge 3$，都有

```math
\begin{gathered}
r_{\mathrm{sf}}(B^1_2) = 4, \quad r_{\mathrm{sf}}(B^1_k) = 5 \quad (k \ge 3), \\
r_{\mathrm{sf}}(B^2_2) = 5, \quad r_{\mathrm{sf}}(B^2_k) = 6 \quad (k \ge 3).
\end{gathered}
```

<a id="thm-goldberg"></a>

#### 定理 1.4 · Goldberg 斯纳克图无和秩的线性增长

设 $G_k$（$k \ge 3$ 且为奇数，$`|V(G_k)| = 8k`$）为标准 Goldberg 斯纳克图 [[5](#ref-5)]。对每个奇数 $k \ge 5$，图中 $k$ 个 Goldberg 块各有一个内部 $6$-圈。这些圈两两边不交，所张成的 $k$ 维子空间 $U_6 = \mathrm{span}_{\mathbb{F}_2}(C_0^{(6)}, \dots, C_{k-1}^{(6)}) \subset Z_1^{\mathrm{even}}(G_k; \mathbb{F}_2)$ 满足

```math
U_6 \setminus \{0\} \subset \mathcal{F}_2(G_k)^{\oplus 3}.
```

因此，$G_k$ 的每个无和商在 $U_6$ 上都是单射，且

```math
r_{\mathrm{sf}}(G_k) \ge k = \frac{|V(G_k)|}{8} \longrightarrow \infty \qquad (k\ge 5,\ k\equiv 1\pmod{2}).
```

当 $k = 3$ 时，$G_3$ 和扭转 Goldberg 斯纳克图 $TG_3$ [[4](#ref-4)]（均有 $n = 24$，围长为 $3$）满足 $r_{\mathrm{sf}}(G_3) = r_{\mathrm{sf}}(TG_3) = 10$。

<a id="thm-orthogonality"></a>

#### 定理 1.5 · 无和秩与奇度、抵抗度的双向正交性

在围长至少为 $5$ 的循环 $4$-边连通斯纳克图中，同调无和秩 $r_{\mathrm{sf}}(G)$ 与奇度 $\operatorname{odd}(G)$、抵抗度 $\operatorname{res}(G)$ 分别具有以下双向正交性。

**（1）** 对每个整数 $m \ge 2$，将 $m$ 个 $F_{B^1}$ 首尾相接构成环 $R_m$，得到一张循环 $4$-边连通、围长为 $5$、具有 $18m$ 个顶点的斯纳克图，且

```math
m \le \operatorname{res}(R_m) \le \operatorname{odd}(R_m) \qquad\text{且}\qquad r_{\mathrm{sf}}(R_m) \le 5.
```

**（2）** 反过来，花斯纳克图 $J_k$（$k \ge 5$ 且为奇数，$k = 5$ 时围长为 $5$，$k \ge 7$ 时围长为 $6$）与 Goldberg 斯纳克图 $G_k$（$k \ge 5$ 且为奇数，围长恰为 $5$）都是循环 $4$-边连通、围长至少为 $5$ 的斯纳克图，且

```math
\operatorname{odd}(G) = \operatorname{res}(G) = 2 \qquad\text{且}\qquad r_{\mathrm{sf}}(G) = \Theta(|V(G)|) \longrightarrow \infty.
```

<a id="sec-2"></a>

## 2. 从秩 1 开始的精确枚举与像大小分布

C++17 和 Python 程序在因子张成空间 $V=\mathrm{span}_{\mathbb{F}_2}(\mathcal{F}_2(G))$ 内枚举无和商的核。若 $0$ 属于 $\mathcal{B}=\mathcal{F}_2(G)\cup\mathcal{F}_2(G)^{\oplus 3}$，两个程序都判定该实例无解，$K_4$ 就是这样的例子。否则，程序依次尝试目标维数 $r=1,2,\ldots$。

固定 $V$ 的一组基 $e_0,\ldots,e_{D-1}$。在第 $i$ 步，记前面各基向量所张成空间上的核为 $K_i$。若下一列线性独立于已有各列，就把它规范化为下一个标准单位向量。若选取的列 $y$ 属于已有各列张成的空间，就在前面的基向量张成的空间中任取一个像为 $y$ 的向量 $t$。核中新增的部分是陪集 $(e_i\oplus t)+K_i$，与 $t$ 的选取无关。若该陪集与 $\mathcal B$ 相交，就舍弃这一选择。

对固定的核，逐个前缀的秩决定了各个独立列的位置。将这些列规范化后，具有该核的满秩商就唯一确定了。因此，搜索对每个符合条件的余维为 $r$ 的核恰好计数一次。首次成功的 $r$ 就是最小秩。

枚举还包括两张 Loupekine 斯纳克图（$n = 22$，围长为 $5$）。取 $`P_{10} \setminus \{0, 1, 2\}`$ 的三个副本，把每个副本中原编号为 $6$ 的顶点连到同一个中心顶点，再将第 $t$ 个副本中原编号为 $(3, 7)$ 的顶点分别连到第 $(t+1) \bmod 3$ 个副本中原编号为 $(4, 5)$ 的顶点。在一处接缝交换两个目标顶点，就得到 Loupekine 2。表 [1](#tab-census) 列出全部 $15$ 张斯纳克图和两个 $4$-极片段的局部空间，包括新增的 $k = 5$ 情形（$D = 21$）的精确结果，并给出所有最优核对应的商像大小的完整分布。

<a id="tab-census"></a>

**表 1** $15$ 张斯纳克图和两个 $4$-极片段局部空间的精确同调无和秩 $r_{\mathrm{sf}}$、最优核个数 $K$ 和商像大小的完整分布（括号内为重数）。其中 $D = \dim \mathrm{span}(\mathcal{F}_2)$，可用向量数 Avail $`= (2^D - 1) - |\mathcal{B} \setminus \{0\}|`$。

| 图或 $4$-极片段 | $n$ | 围长 | $D$ | $\lvert\mathcal{F}_2\rvert$ | Avail | $r_{\mathrm{sf}}$ | $K$ | 像大小（重数） |
|:---|---:|---:|---:|---:|---:|---:|---:|:---|
| $P_{10}$ (Petersen) | 10 | 5 | 5 | 6 | 15 | **1** | 1 | 1 (1) |
| $J_3$ （花斯纳克图） | 12 | 3 | 6 | 8 | 9 | **4** | 6 | 5 (6) |
| $J_5$ （花斯纳克图） | 20 | 5 | 10 | 32 | 0 | **10** | 1 | 32 (1) |
| $B^1_2$ (Blanuša 1) | 18 | 5 | 9 | 20 | 59 | **4** | 2 | 5 (2) |
| $B^1_3$ | 26 | 5 | 13 | 56 | 1,671 | **5** | 8 | 9 (8) |
| $B^1_4$ | 34 | 5 | 17 | 176 | 43,279 | **5** | 24 | 9 (24) |
| $B^1_5$ | 42 | 5 | 21 | 576 | 840,991 | **5** | 64 | 9 (64) |
| $B^2_2$ (Blanuša 2) | 18 | 5 | 9 | 19 | 68 | **5** | 4 | 9 (4) |
| $B^2_3$ | 26 | 5 | 13 | 57 | 1,952 | **6** | 16 | 17 (16) |
| $B^2_4$ | 34 | 5 | 17 | 177 | 45,120 | **6** | 18 | 17 (18) |
| $B^2_5$ | 42 | 5 | 21 | 581 | 897,120 | **6** | 24 | 17 (24) |
| Loupekine 1 | 22 | 5 | 11 | 36 | 112 | **9** | 188 | 32 (12), 33 (45), 34 (60), 35 (39), 36 (32) |
| Loupekine 2 | 22 | 5 | 11 | 36 | 70 | **9** | 24 | 33 (4), 35 (12), 36 (8) |
| Goldberg $G_3$ | 24 | 3 | 12 | 52 | 148 | **10** | 166 | 46 (3), 49 (21), 50 (24), 51 (30), 52 (88) |
| 扭转型 $TG_3$ | 24 | 3 | 12 | 50 | 242 | **10** | 398 | 44 (3), 47 (4), 48 (57), 49 (18), 50 (316) |
| $F_{B^1}$ (局部 $4$-极片段) | 18 | — | 11 | 38 | 221 | **5** | 4 | 9 (4) |
| $F_{B^2}$ (局部 $4$-极片段) | 18 | — | 11 | 38 | 205 | **6** | 6 | 17 (6) |

<a id="sec-3"></a>

## 3. 定理 1.3 的证明 · 局部证书与反射块拉回

### 3.1 $P_{10}$、$B$、$F_{B^1}$、$F_{B^2}$ 和 $B^i_k$ 的标准编号

对 $P_{10}$ 的边采用交错顺序。对 $i = 0, \dots, 4$ 依次列出 $(i, (i+1)\bmod 5)$、$(5+i, 5+((i+2)\bmod 5))$、$(i, i+5)$，各块和连接边的编号如下。

- **锚块** $`A = P_{10} \setminus \{e_1, e_2\}`$ 有 $10$ 个顶点和 $13$ 条内部边 $A_0, \dots, A_{12}$（保留交错顺序）。其中 $e_1 = (0,1)$，另一条删除的边为 $e_2 = (7,9)$（第 1 类）或 $e_2 = (2,3)$（第 2 类）。

- **连接块** $`B = P_{10} \setminus \{0, 1\}`$ 的 $8$ 个顶点重新编号为 $0, \dots, 7$（原编号为 $2, \dots, 9$，取自 $P_{10}$），内部的 $10$ 条边记为 $B_0, \dots, B_9$。左侧的有序连接点对为 $(2, 3)$（原编号 $4, 5$），右侧为 $(0, 4)$（原编号 $2, 6$）。

- 当 $k \ge 2$ 时，广义 Blanuša 斯纳克图 $B^i_k$（$`i \in \{1, 2\}`$）由 $A$ 和 $k-1$ 个副本 $B_0, \dots, B_{k-2}$ 构成。这些副本均取自 $B$，用下列各对连接边将所有块首尾相连成环

```math
\begin{gathered}
L_0 = \{(0, B_0.2),\, (1, B_0.3)\}, \\
M_j = \{(B_j.0, B_{j+1}.2),\, (B_j.4, B_{j+1}.3)\} \quad (0 \le j \le k - 3),
\end{gathered}
```

以及 $`R = \{(B_{k-2}.0, e_2^{(1)}),\, (B_{k-2}.4, e_2^{(2)})\}`$，其中 $e_2 = (e_2^{(1)}, e_2^{(2)})$。

- 含 $18$ 个顶点的 $4$-极片段 $F_{B^i}$（$`i \in \{1, 2\}`$）由 $A \cup R \cup B_{k-2}$ 及四条边界半边组成。两条半边 $L_{0,a}, L_{0,b}$ 分别接在 $(A.0, A.1)$ 上，另外两条 $M_a, M_b$ 分别接在 $(B_{k-2}.2, B_{k-2}.3)$ 上。

### 3.2 第 1 部分的证明（四极片段的统一上界与局部像的适用范围）

**定理 [1.3](#thm-blanusa)(1) 的证明。**

设 $G$ 为任意连通无桥且不可 $3$-边着色的立方图，含有 $F = F_{B^i}$（$`i \in \{1, 2\}`$）作为诱导 $4$-极片段，其边界由 $4$ 条边组成，记为 $`\partial F = \{L_{0,a}, L_{0,b}, M_a, M_b\}`$。由于 $`|V(F)| = 18`$ 是偶数，$G$ 的每个全局完美匹配与 $\partial F$ 都有偶数条公共边。因此，每个全局 $2$-因子从 $G$ 限制到 $E_{\mathrm{int}}(F) \cup \partial F$（共 $29$ 条边）后，都属于局部 $2$-因子集 $\mathcal{F}_2^{\mathrm{loc}}(F)$。这个集合涵盖 $8$ 个偶校验边界状态 $`s \in \{0, 3, 5, 6, 9, 10, 12, 15\}`$。这里用 $4$ 位掩码 $s$ 编码 **完美匹配** 在 $(L_{0,a}, L_{0,b}, M_a, M_b)$ 上的取值，低位在前，故互补的 $2$-因子对应掩码 $15 \oplus s$。

直接枚举可知，每个片段都有 $38$ 个局部 $2$-因子。按上述边界状态的顺序，各状态的计数为 $(8, 4, 4, 4, 4, 4, 6, 4)$（对应 $F_{B^1}$）和 $(8, 4, 4, 4, 4, 4, 7, 3)$（对应 $F_{B^2}$）。两组因子各自张成一个 $11$ 维局部空间。对任意 $\mathbb{F}_2$-线性映射 $\Phi : \mathbb{F}_2^{29} \to \mathbb{F}_2^r$，若其支撑包含在 $E_{\mathrm{int}}(F) \cup \partial F$ 中，则在 $E_{\mathrm{int}}(F) \cup \partial F$ 之外取零即可将其扩张为映射 $\widetilde{\Phi} : Z_1(G; \mathbb{F}_2) \to \mathbb{F}_2^r$，且全局像 $\widetilde{\Phi}(\mathcal{F}_2(G))$ **包含于** $\Phi(\mathcal{F}_2^{\mathrm{loc}}(F))$。

从 $r = 1$ 开始的精确求解（表 [1](#tab-census)）给出两种 $4$-极片段的局部无和秩。第一种的秩为 $5$，对应 $F_{B^1}$（有 $4$ 个最优核），第二种的秩为 $6$，对应 $F_{B^2}$（有 $6$ 个最优核）。达到这两个秩的显式线性映射 $\Phi_{B^1} : \mathbb{F}_2^{29} \to \mathbb{F}_2^5$ 和 $\Phi_{B^2} : \mathbb{F}_2^{29} \to \mathbb{F}_2^6$ 分别如下。

```math
\Phi_{B^1}:\qquad\begin{aligned}
f_0 &=x_{M_b} \oplus x_{B_9} \oplus x_{R_b} \oplus x_{B_8} \\
f_1 &=x_{M_b} \oplus x_{M_a} \\
f_2 &=x_{M_b} \oplus x_{R_b} \oplus x_{B_7} \\
f_3 &=x_{R_b} \oplus x_{A_{12}} \oplus x_{A_{10}} \oplus x_{A_8} \\
f_4 &=x_{A_9}
\end{aligned}
```

```math
\Phi_{B^2}:\qquad\begin{aligned}
g_0 &=x_{M_b} \oplus x_{B_9} \oplus x_{R_b} \oplus x_{B_8} \\
g_1 &=x_{A_{12}} \oplus x_{R_b} \oplus x_{L_{0,b}} \\
g_2 &=x_{M_b} \oplus x_{M_a} \\
g_3 &=x_{A_{12}} \oplus x_{A_{11}} \oplus x_{R_b} \oplus x_{A_8} \\
g_4 &=x_{M_b} \oplus x_{R_b} \oplus x_{B_7} \\
g_5 &=x_{A_{12}} \oplus x_{R_b} \oplus x_{A_{10}}
\end{aligned}
```

局部像 $`I_1 = \Phi_{B^1}(\mathcal{F}_2^{\mathrm{loc}}(F_{B^1})) \subset \mathbb{F}_2^5 \setminus \{0\}`$ 和 $`I_2 = \Phi_{B^2}(\mathcal{F}_2^{\mathrm{loc}}(F_{B^2})) \subset \mathbb{F}_2^6 \setminus \{0\}`$ 都是无和集，大小分别为 $`|I_1| = 9`$ 和 $`|I_2| = 17`$。二者均满足 $I_i \cup (I_i \oplus I_i) = \mathbb{F}_2^{r_i}$，故在包含关系下极大。它们的基数均为奇数，因而非周期。这两个集合都达到了 Davydov–Tombak 给出的界 $2^{r-2} + 1$，该界适用于 **非周期且在包含关系下极大** 的无和集 [[1](#ref-1), [10](#ref-10)]。去掉这两项限制后，不含于任何避开原点的仿射超平面的无和集的最大基数为 $`5\cdot 2^{r-4}\in\{10,20\}`$。例如，令 $S$ 由 $\mathbb{F}_2^4$ 的四个标准基向量及其和组成。从无和集 $S\times\mathbb{F}_2^2$ 中删去一点，就得到一个大小为 $19$、位于 $\mathbb{F}_2^6$ 中的非周期集，它仍可扩充。综上，两个上界 $r_{\mathrm{sf}}(G) \le 5$ 和 $r_{\mathrm{sf}}(G) \le 6$ 分别对应图 $G$ 以 $F_{B^1}$ 或 $F_{B^2}$ 为诱导 $4$-极片段的情形。 □

<a id="rem-strict"></a>

#### 注 3.1 · 全局像可以是局部像的真子集

对任意图 $G$，若它含有 $F_{B^i}$，则全局像 $\widetilde{\Phi}_{B^i}(\mathcal{F}_2(G))$ 可能是 $I_i$ 的 **真子集**。具体而言，给 $F_{B^i}$ 添加两个相邻顶点 $p, q$，将 $p$ 与 $(A.0, A.1)$ 相连，将 $q$ 与 $(B.2, B.3)$ 相连，从而封闭片段。所得的 $20$ 阶简单无桥立方图只实现了 $5$ 个边界状态 $`\{0, 5, 6, 9, 10\}`$（共 $24$ 个完美匹配）。在相应的封闭图上，$\widetilde{\Phi}_{B^1}$ 和 $\widetilde{\Phi}_{B^2}$ 的像的大小分别为 $`5 < 9`$ 和 $`9 < 17`$。当 $k = 2$ 时，$F_{B^i}$ 的两对半边直接对接，故精确秩 $r_{\mathrm{sf}}(B^1_2) = 4$ 和 $r_{\mathrm{sf}}(B^2_2) = 5$ 直接取自表 [1](#tab-census)。

### 3.3 第 2 部分的证明（反射块拉回引理与两个图族秩的精确平台值）

<a id="lem-pullback"></a>

#### 引理 3.2 · 反射块拉回

对任一锚块类型 $`i \in \{1, 2\}`$ 和任意 $k \ge 2$，都有

```math
r_{\mathrm{sf}}(B^i_k) \le r_{\mathrm{sf}}(B^i_{k+2}).
```

**证明。**

考虑反射 $j \mapsto (1 - j) \bmod 5$，把它同时作用于 $P_{10}$ 的内外两环上（即 $0 \leftrightarrow 1$、$2 \leftrightarrow 4$、$3 \mapsto 3$、$5 \leftrightarrow 6$、$7 \leftrightarrow 9$、$8 \mapsto 8$）。这是 $P_{10}$ 的一个自同构，交换被删去的顶点 $0$ 与 $1$，故限制后得到含 $8$ 个顶点的连接块 $`B = P_{10} \setminus \{0, 1\}`$ 的一个自同构。按本文的方式 $v \mapsto v - 2$ 重新编号后，这个自同构就是对合

```math
\rho = (0\;2)(3\;4)(5\;7) \in \mathrm{Aut}(B),
```

它将左侧有序连接点对 $(2, 3)$ 和右侧有序连接点对 $(0, 4)$ 逐项互换（$\rho(2) = 0$，$\rho(3) = 4$）。

固定任一连接块 $B_{\mathrm{pos}}$（$0 \le \mathrm{pos} \le k - 2$），它位于 $B^i_k$ 中。要构造 $B^i_{k+2}$，将 $B_{\mathrm{pos}}$ 替换为三个依次相连的 $B$ 的副本，并对中间的副本施加反射 $\rho$。通过复制坐标定义线性映射 $T : \mathbb{F}_2^{E(B^i_k)} \to \mathbb{F}_2^{E(B^i_{k+2})}$。除 $B_{\mathrm{pos}}$ 及其两侧各一对连接边外，所有边的坐标均保持不变。若 $B_{\mathrm{pos}}$ 的左侧连接边对取值为 $L \in \mathbb{F}_2^2$，内部边向量为 $X \in \mathbb{F}_2^{10}$，右侧连接边对取值为 $R \in \mathbb{F}_2^2$，则三个替换块依次取下列模式

```math
(L,\, X,\, R), \qquad (R,\, \rho X,\, L), \qquad (L,\, X,\, R).
```

在两个新接缝处，相邻两块指定的 $2$ 位向量完全一致（第一处为 $R$，第二处为 $L$），所以 $T$ 是良定义的 $\mathbb{F}_2$-线性映射。对 $B^i_{k+2}$ 中的每个顶点，其三条关联边的坐标都是 $B^i_k$ 中某个顶点的三条关联边坐标的一个排列（等价地，这定义了一个 $H$-着色，其中 $B^i_{k+2}$ 由 $B^i_k$ 着色，参见 Hakobyan–Mkrtchyan [[7](#ref-7)，引理 1(c)]）。因此，$T$ 将每个 $2$-因子从 $B^i_k$ 映到一个合法的 $2$-因子，后者属于 $B^i_{k+2}$。该映射还保持 $Z_1^{\mathrm{even}}$，因为各顶点处的度数奇偶性保持不变，而边权重的变化量满足 $`2|X| + |L| + |R| \equiv |L| + |R| \equiv 0 \pmod 2`$。最后一个同余式成立，是因为每个圈都与这 $4$ 条边中的偶数条相交，而这组边正是 $B_{\mathrm{pos}}$ 的边界。

现取任意无和商 $\psi : Z_1(B^i_{k+2}; \mathbb{F}_2) \to \mathbb{F}_2^r$，其定义在 $B^i_{k+2}$ 上。于是 $\psi \circ T : Z_1(B^i_k; \mathbb{F}_2) \to \mathbb{F}_2^r$ 将 $\mathcal{F}_2(B^i_k)$ 映入 $\psi(\mathcal{F}_2(B^i_{k+2}))$，后者是 $`\mathbb{F}_2^r \setminus \{0\}`$ 的无和子集。因此 $\psi \circ T$ 是 $B^i_k$ 的无和商，从而 $r_{\mathrm{sf}}(B^i_k) \le r$。对所有 $\psi$ 取最小值，得到 $r_{\mathrm{sf}}(B^i_k) \le r_{\mathrm{sf}}(B^i_{k+2})$。 □

**定理 [1.3](#thm-blanusa)(2) 的证明。**

当 $k = 2$ 时，表 [1](#tab-census) 给出 $r_{\mathrm{sf}}(B^1_2) = 4$ 和 $r_{\mathrm{sf}}(B^2_2) = 5$。对归纳起点 $`k \in \{3, 4\}`$，由表 [1](#tab-census) 可知 $r_{\mathrm{sf}}(B^1_3) = r_{\mathrm{sf}}(B^1_4) = 5$ 和 $r_{\mathrm{sf}}(B^2_3) = r_{\mathrm{sf}}(B^2_4) = 6$（在 $k = 5$ 时也已独立验证）。对奇数 $k \ge 3$ 和偶数 $k \ge 4$ 分别应用引理 [3.2](#lem-pullback) 作归纳，得到 $r_{\mathrm{sf}}(B^1_k) \ge 5$ 和 $r_{\mathrm{sf}}(B^2_k) \ge 6$ 对所有 $k \ge 3$ 成立。由于 $B^i_k$ 含有 $F_{B^i}$ 作为诱导 $4$-极片段这一条件对所有 $k \ge 3$ 都成立，第 1 部分给出相应的上界 $r_{\mathrm{sf}}(B^1_k) \le 5$ 和 $r_{\mathrm{sf}}(B^2_k) \le 6$。 □

为交叉检验算法的实现，两个配套程序还逐一验证了顶点星条件和每个 $2$-因子的提升，覆盖所有 $20$ 个替换位置，涉及 $B^1_k$ 和 $B^2_k$（$k = 2, 3, 4, 5$），共检查 $5{,}952$ 次提升，均无错误。

<a id="sec-4"></a>

## 4. 定理 1.4 的证明 · Goldberg 斯纳克图无和秩的线性增长

回顾标准 Goldberg 斯纳克图 $G_k$（$k \ge 3$ 且为奇数，$`|V(G_k)| = 8k`$） [[5](#ref-5)]。对每个 $i \in \mathbb{Z}_k$，块 $B_i$ 有 $8$ 个顶点 $`\{u_i, v_i, x_i, y_i, z_i, w_i, s_i, t_i\}`$ 和 $9$ 条内部边

```math
E_{\mathrm{int}}(B_i) = \{u_i v_i,\, x_i y_i,\, x_i z_i,\, y_i w_i,\, z_i v_i,\, z_i t_i,\, v_i w_i,\, w_i s_i,\, s_i t_i\}.
```

相邻的块 $B_i$ 和 $B_{i+1}$（下标模 $k$）通过由 $3$ 条边组成的 **连接边集** $`E_{i,i+1} = \{t_i s_{i+1},\, y_i x_{i+1},\, u_i u_{i+1}\}`$ 相连。扭转 Goldberg 斯纳克图 $TG_k$ [[4](#ref-4)，图 1] 将最后一组连接边 $E_{k-1,0}$ 替换为 $`\{t_{k-1} x_0,\, y_{k-1} s_0,\, u_{k-1} u_0\}`$，即交换 $t_{k-1}$ 和 $y_{k-1}$ 的连接目标，同时保留 $u_{k-1} u_0$。每个块 $B_i$ 都含有一个内部 $6$-圈

```math
C_i^{(6)} = (z_i - x_i - y_i - w_i - s_i - t_i - z_i) \in Z_1^{\mathrm{even}}(G_k; \mathbb{F}_2).
```

由于 $C_0^{(6)}, \dots, C_{k-1}^{(6)}$ 两两边不交，它们张成一个 $k$ 维子空间

```math
U_6 = \mathrm{span}_{\mathbb{F}_2}\bigl(C_0^{(6)}, \dots, C_{k-1}^{(6)}\bigr) \subset Z_1^{\mathrm{even}}(G_k; \mathbb{F}_2).
```

**定理 [1.4](#thm-goldberg) 的证明。**

取 $`Z = \bigoplus_{i=0}^{k-1} b_i C_i^{(6)} \in U_6 \setminus \{0\}`$，用非零二进制字 $`b = (b_0, \dots, b_{k-1}) \in \{0,1\}^k \setminus \{0^k\}`$ 表示，其长度为奇数 $k \ge 5$。对单个块 $B_i$，用 $`s_L \in \{0,1\}^3`$（对应 $(s_i, x_i, u_i)$）和 $`s_R \in \{0,1\}^3`$（对应 $(t_i, y_i, u_i)$）分别表示局部完美匹配 $P$ 在左右两侧连接边集上的指示向量。由于 $`|V(B_i)| = 8`$ 是偶数，每个块两侧的奇偶性均相同，即 $`\pi(P) := |s_L| \bmod 2 = |s_R| \bmod 2 \in \{0, 1\}`$。直接枚举恰好得到 $22$ 个局部完美匹配（其中 $12$ 个满足 $\pi = 0$，另有 $10$ 个满足 $\pi = 1$），共实现 $21$ 对不同的 $(s_L, s_R)$。

我们只考虑局部匹配三元组 $(P^{(1)}, P^{(2)}, P^{(3)})$，并将三者的奇偶性固定为 $(0, 0, 1)$。每种奇偶性对应 $4$ 个连接边集状态（$`\{000, 011, 101, 110\}`$ 对应 $\pi = 0$，$`\{001, 010, 100, 111\}`$ 对应 $\pi = 1$），因此状态空间 $\Omega$ 的大小为 $4^3 = 64$。三元组 $(F_1, F_2, F_3) \in \mathcal{F}_2(G_k)^3$ 满足 $F_1 \oplus F_2 \oplus F_3 = Z$，当且仅当以下两个条件同时成立。首先，在每个连接边集 $E_{i,i+1}$ 上，三个匹配的指示向量满足 $s^{(1)} \oplus s^{(2)} \oplus s^{(3)} = 111_2$（仅有 $16$ 个三元组满足此条件，而全部 $64$ 个三元组构成 $\Omega$）。其次，在每个块 $B_i$ 上，内部匹配的异或满足

```math
P_i^{(1)} \oplus P_i^{(2)} \oplus P_i^{(3)} = E_{\mathrm{int}}(B_i) \oplus b_i C_i^{(6)}.
```

定义两个 $64 \times 64$ 布尔转移矩阵 $M_0, M_1$，其行和列均由 $\Omega$ 索引。令 $(M_\beta)_{\omega_L, \omega_R} = 1$ 当且仅当存在奇偶性为 $(0,0,1)$ 的局部匹配三元组，使状态从 $\omega_L$ 转移到 $\omega_R$，且满足 $s_L^{(1)} \oplus s_L^{(2)} \oplus s_L^{(3)} = s_R^{(1)} \oplus s_R^{(2)} \oplus s_R^{(3)} = 111_2$，内部匹配的异或为 $E_{\mathrm{int}}(B_i) \oplus \beta C_i^{(6)}$。直接构造可得，非零元的个数分别为 $24$（矩阵 $M_0$）和 $32$（矩阵 $M_1$）。对任意字 $b = (b_0, \dots, b_{k-1})$，要使 $Z \in \mathcal{F}_2(G_k)^{\oplus 3}$ 成立，只需布尔乘积 $M(b) := M_{b_0} M_{b_1} \cdots M_{b_{k-1}}$ 有一个非零对角元（即 $\mathrm{tr}_{\mathrm{bool}}(M(b)) = 1$）。

给定任意奇数长度的非零字 $`b \in \{0,1\}^k \setminus \{0^k\}`$（$k \ge 5$），将 $b$ 循环移位为字 $b'$，使其首位为 $1$（因而长度为 $5$ 的前缀非零）。由于 $\Omega$ 上的闭游走可以从沿途任意顶点出发，故 $\mathrm{tr}_{\mathrm{bool}}(M(b)) = \mathrm{tr}_{\mathrm{bool}}(M(b'))$。从 $31$ 个乘积 $M(w)$（$`w \in \{0,1\}^5 \setminus \{0^5\}`$）出发，用四个长度为 $2$ 的乘积 $`\{M_0^2, M_0 M_1, M_1 M_0, M_1^2\}`$ 反复右乘，直到集合不再扩大，**恰好得到 $10$ 个不同的 $64 \times 64$ 布尔矩阵**。这 $10$ 个由奇数长度非零字得到的可达乘积在通常的矩阵乘法下并不构成半群，因为有 $9$ 个乘积落在该集合之外（两两相乘共 $100$ 个乘积）。

另一种独立的闭包计算从全部 $32$ 个长度为 $5$ 的字出发，用 $`(\text{length parity},\, \text{has\_one})`$ 记录长度的奇偶性以及是否出现过 1，每次右乘 $M_0, M_1$ 中与下一个字母对应的矩阵，得到完全相同的 $10$ 个奇数长度非零字的乘积。这 $10$ 个矩阵都至少有一个对角元为 $1$。

因此，$`U_6 \setminus \{0\} \subset \mathcal{F}_2(G_k)^{\oplus 3}`$ 对所有奇数 $k \ge 5$ 均成立。任意无和商 $\phi : Z_1(G_k; \mathbb{F}_2) \to \mathbb{F}_2^r$ 都满足 $`\ker(\phi) \cap U_6 = \{0\}`$，从而 $`r \ge \dim_{\mathbb{F}_2} U_6 = k = |V(G_k)|/8`$。当 $k = 3$ 时，精确值 $r_{\mathrm{sf}}(G_3) = r_{\mathrm{sf}}(TG_3) = 10$ 见表 [1](#tab-census)。 □

<a id="sec-5"></a>

## 5. 定理 1.5 的证明 · 与奇度、抵抗度的双向正交性

回顾 **奇度** $\operatorname{odd}(G)$ 的定义。对无桥立方图 $G$，其奇度是所有 $2$-因子中奇圈个数的最小值。图 $G$ 的 **抵抗度** $\operatorname{res}(G)$ 为使剩余子图可 $3$-边着色所需删除的最少边数 [[12](#ref-12)]。取一个奇圈数最少的 $2$-因子，从每个奇圈中删去一条边，在所得的路径和偶圈上交替使用两种颜色，再用第三种颜色给互补的完美匹配着色，可得 $\operatorname{res}(G) \le \operatorname{odd}(G)$。

**定理 [1.5](#thm-orthogonality) 的证明。**

#### 第 1 部分（含 $18m$ 个顶点的环形构造 $R_m$）

沿用 Lukoťka、Máčajová、Mazák 和 Škoviera [[11](#ref-11)，第 5、7 节，图 3] 的 Petersen 多极片段环形构造（其中锚块的端点距离为 $1$），我们取 $m \ge 2$ 个端点距离为 $2$ 的片段 $F_{B^1}$ 的副本，将它们的自由端点对首尾相接。具体地，将每个连接块的 $(B.2, B.3)$ 依次连到下一个锚块的 $(A.0, A.1)$。所得简单立方图 $R_m$ 有 $18m$ 个顶点，由含 $10$ 个顶点的锚块 $A$ 和含 $8$ 个顶点的连接块 $B$ 交替排列而成，相邻块之间的每个接口由 $2$ 条边组成。

**（1）各块无桥。** 对每个 $3$-边割，$P_{10}$ 都有且仅有一个顶点被该割隔离。若割的较小一侧有 $`s \in \{2, 3, 4\}`$ 个顶点，则它诱导一片森林（因为围长为 $5$），故至少有 $3s - 2(s - 1) = s + 2 \ge 4$ 条边界边。若一侧有 $5$ 个顶点，则至多诱导 $5$ 条边（至多一个 $5$-圈），故至少有 $15 - 10 = 5$ 条边界边。因此，从 $P_{10}$ 中删去两条互不相邻的边不会在 $A$ 中产生桥，而 $B$ 中有一个生成 $8$-圈，故 $A$ 和 $B$ 均连通且无桥。

**（2）循环 $4$-边连通性。** 任意边割 $C$ 若满足 $`|C| \le 3`$，就至多切开一个块，因为切开无桥块至少需要割去 $2$ 条内部边。若 $C$ 不切开任何块，则环上的任意非空真区段都至少有 $4$ 条跨割边，来自两端各含 $2$ 条边的接口。否则，其余完整块均在 $C$ 的同一侧（沿完整块构成的路径若再有一对边跨割，割的大小就会超限），故另一侧 $U$ 完全位于一个块内。若 $U \subset V(B)$，则其在 $R_m$ 中的割大小等于其在 $P_{10}$ 中的割大小（此时 $`\{0, 1\} \cap U = \emptyset`$）。若 $U \subset V(A)$，则其在 $R_m$ 中的割大小等于其在 $P_{10}$ 中的割大小加上被删边（$e_1, e_2$）中两端都在 $U$ 内的边数的两倍。两种情形下，$`|C| \le 3`$ 都推出 $`|U| = 1`$（若一侧仅缺 $A$ 的一个顶点，它已包含一条被删边的两个端点，割大小至少为 $5$，而整个锚块的割大小为 $4$）。因此 $R_m$ 是循环 $4$-边连通的。

**（3）围长为 $5$。** 每个块的围长至少为 $5$。任意两条接口边都没有公共端点，故使用至少三条接口边的圈长至少为 $6$。只使用两条接口边的圈必须经同一接口返回，因为环中有 $2m\ge4$ 个块。相邻两块内连接这两个端口的路径长度分别至少为 $4$（在 $A$ 中）和 $3$（在 $B$ 中），这可由 $P_{10}$ 的围长推出。仅用一条接口边无法成圈。五边形 $(0,4,3,8,5,0)$ 保留在 $A$ 中，因此 $R_m$ 的围长恰为 $5$。

**（4）抵抗度、奇度与无和秩。** 即使保留自由半边，每个 $F_{B^1}$ 的副本也都不可 $3$-边着色。若存在 $3$-边着色，则它会把边划分成三个局部完美匹配，其互补的局部 $2$-因子的异或为 $0$，这与局部无和映射 $\Phi_{B^1}$ 的存在性矛盾。仅删去与 $F_{B^1}$ 关联的外部边无法消除这一障碍，因为各端口顶点互异，每条缺失的半边都可以补上该顶点两条内部关联边未用的唯一颜色。因此，要使 $R_m$ 经删边后可 $3$-边着色，就必须从 $m$ 个两两不交的 $F_{B^1}$ 副本中各删去至少一条内部边，故 $m \le \operatorname{res}(R_m) \le \operatorname{odd}(R_m)$。另一方面，由于 $R_m$ 含有 $F_{B^1}$ 作为诱导 $4$-极片段，由定理 [1.3](#thm-blanusa)(1) 可得 $r_{\mathrm{sf}}(R_m) \le 5$ 对所有 $m \ge 2$ 成立。

#### 第 2 部分（奇度和抵抗度小而无和秩线性增长）

对奇数 $k \ge 5$，花斯纳克图 $J_k$ 是循环 $4$-边连通的，围长为 $5$（当 $k = 5$ 时）或 $6$（当 $k \ge 7$ 时） [[6](#ref-6)，第 3.2、5.2 节]，且满足 $`r_{\mathrm{sf}}(J_k) = 2k = |V(J_k)|/2`$ [[8](#ref-8)]。

对 Goldberg 斯纳克图 $G_k$（$k \ge 5$ 且为奇数），每个块都含有 $5$-圈 $(x_i, y_i, w_i, v_i, z_i, x_i)$，且不含 $3$-圈或 $4$-圈。经过连接边集的圈，要么经另一条连接边返回（两侧各自的两个端口均不相邻，故圈长 $\ge 6$），要么经过全部 $k \ge 5$ 组连接边，因此 $G_k$ 的围长恰为 $5$。

为证明循环 $4$-边连通性，注意到穿过每个块的三条轨道分别经过 $x_i y_i$、$s_i t_i$ 和 $u_i$，其余 $7$ 条内部边 $`\{uv, vz, vw, zx, zt, wy, ws\}`$ 构成生成树 $T_i$，叶集为 $`\{x, y, s, t, u\}`$。对任意边割 $C$，若 $`|C| \le 3`$，则它至多切开 $3$ 个块，故至少还剩 $2$ 个完整块（因 $k \ge 5$）。这些完整块必在同一侧，因为若有两个完整块分处两侧，它们之间的两段弧上就各需 $3$ 条跨割边。

令 $U$ 为不含完整块的一侧。每条与 $U$ 相交的轨道都至少贡献两条割边，因为它还经过 $U$ 之外的一个完整块。若 $U$ 与所有轨道都不相交，则它诱导一片森林。否则，$U$ 恰好与一条轨道相交，且至多有一条树边跨割。每个与 $U$ 相交的块都至少贡献一条跨割树边，因为该块的树 $T_i$ 覆盖整个块，而 $U$ 不含完整块。故 $U$ 包含在单个块 $B_i$ 中。切断 $T_i$ 的任一内部边后，两侧都各有来自至少两条轨道的顶点，所以跨割树边必为悬挂边，而且只有单顶点一侧才可能只与一条轨道相交。故 $G_k$ 是循环 $4$-边连通的。

由 Jin 和 Steffen [[9](#ref-9)，命题 3.5] 的结果，$J_k$ 与 $G_k$ 均满足 $\operatorname{odd}(G) = 2$。由于 $\operatorname{res}(G) \le \operatorname{odd}(G) = 2$ 且 $\operatorname{res}(G) = 1$ 对任意立方斯纳克图都不可能成立（由奇偶性可知，仅删一条边时，两个端点所缺的颜色相同，故可将 $3$-边着色扩张到 $G$），因此 $\operatorname{odd}(G) = \operatorname{res}(G) = 2$。结合定理 [1.4](#thm-goldberg) 和显然的上界 $`r_{\mathrm{sf}}(G_k) \le \dim Z_1^{\mathrm{even}}(G_k) = |V(G_k)|/2`$，得到 $`r_{\mathrm{sf}}(G_k) = \Theta(|V(G_k)|)`$。 □

<a id="sec-6"></a>

## 6. 结语与开放问题

对所有含有这些片段的图，局部映射给出了统一的上界。由反射块拉回（引理 [3.2](#lem-pullback)）以及奇偶两种情形的归纳起点可知，广义 Blanuša 斯纳克图的两个图族从 $k = 3$ 起均达到各自的上界。在以 $3$ 条边为一组首尾相连的斯纳克图族（如 $J_k$ 和 $G_k$）中，奇偶性约束遍及整个环。即使奇度和抵抗度都取到最小可能值，仍有 $r_{\mathrm{sf}}(G) = \Theta(n)$。

<a id="problem-goldberg"></a>

#### 开放问题 6.1

沿奇数下标取极限时，渐近斜率 $`\lim_{k \to \infty,\; k \text{ odd}} r_{\mathrm{sf}}(G_k) / |V(G_k)|`$ 对 Goldberg 斯纳克图 $G_k$ 是否存在？若存在，其值是多少？定理 [1.4](#thm-goldberg) 给出了界 $`\frac{1}{8} \le \liminf r_{\mathrm{sf}}(G_k)/|V(G_k)| \le \limsup r_{\mathrm{sf}}(G_k)/|V(G_k)| \le \frac{1}{2}`$，而 $G_3$ 达到 $r_{\mathrm{sf}}(G_3) = 10 = D(G_3) - 2$。

### 计算复现

C++17 计算程序 [`snark_sum_free_rank_bounds_engine.cpp`](snark_sum_free_rank_bounds_engine.cpp) 和 Python 验证程序 [`verify_snark_sum_free_rank_bounds.py`](verify_snark_sum_free_rank_bounds.py) 均只使用各自的标准库。二者都拒绝 $K_4$，复现了 $15$ 张斯纳克图和两个 $4$-极片段的秩、核计数及完整的像大小分布（表 [1](#tab-census)），并检查了两个局部映射及其 $(p,q)$-封闭图。两个程序分别检查了全部 $5{,}952$ 次提升，覆盖 $20$ 个位置，计算了两种 Goldberg 闭包，并发现有 $9$ 个乘积落在集合之外（两两相乘共 $100$ 个乘积）。二者还证实 $R_2$ 的围长为 $5$，有 $192$ 个完美匹配，其大小为 $9$ 的无和像由 $\Phi_{B^1}$ 给出。

C++ 程序还检查了表 [1](#tab-census) 中所有图的围长和 $R_2$ 的循环边连通性。在含一条、两条或三条边的 $26{,}289$ 个边集中，恰有 $36$ 个边集的删除会使 $R_2$ 断开，每次都恰好隔离出一个顶点。删去两个片段之间的四条边后，得到两个含圈的连通分量，每个分量的阶均为 $18$。Python 验证程序要求启用断言。

<a id="references"></a>

## 参考文献

<a id="ref-1"></a>

**[1]** A. A. Davydov and L. M. Tombak, *Quasiperfect linear binary codes with distance $4$ and complete caps in projective geometry*, Problems of Information Transmission **25** (1989), 265–275.

<a id="ref-2"></a>

**[2]** J. Geelen and P. Nelson, *The critical number of dense triangle-free binary matroids*, Journal of Combinatorial Theory, Series B **116** (2016), 238–249, [arXiv 1406.2588](https://arxiv.org/abs/1406.2588).

<a id="ref-3"></a>

**[3]** M. Ghebleh, *Circular chromatic index of generalized Blanuša snarks*, Electronic Journal of Combinatorics **15**(1) (2008), #R44.

<a id="ref-4"></a>

**[4]** M. Ghebleh, *The circular chromatic index of Goldberg snarks*, Discrete Mathematics **307** (2007), 3220–3225.

<a id="ref-5"></a>

**[5]** M. K. Goldberg, *Construction of class $2$ graphs with maximum vertex degree $3$*, Journal of Combinatorial Theory, Series B **31** (1981), 282–291.

<a id="ref-6"></a>

**[6]** J. Hägglund and E. Steffen, *Petersen-colorings and some families of snarks*, Ars Mathematica Contemporanea **7** (2014), 161–173.

<a id="ref-7"></a>

**[7]** A. Hakobyan and V. Mkrtchyan, *$S_{12}$ and $P_{12}$-colorings of cubic graphs*, Ars Mathematica Contemporanea **17** (2019), 431–445, [arXiv 1807.08138](https://arxiv.org/abs/1807.08138).

<a id="ref-8"></a>

**[8]** Gemini 4 Neon, GPT 6.3 Astra and Igniz, *Homological sum-free obstructions to Tait colorings of snarks on surfaces*, preprint (2026), <https://github.com/Rongjun-ANU/AI4MATH>.

<a id="ref-9"></a>

**[9]** L. Jin and E. Steffen, *Petersen cores and the oddness of cubic graphs*, Journal of Graph Theory **84** (2017), 109–120, [arXiv 1501.00860](https://arxiv.org/abs/1501.00860).

<a id="ref-10"></a>

**[10]** B. Klopsch and V. F. Lev, *How long does it take to generate a group?*, Journal of Algebra **261** (2003), 145–171, [arXiv 0911.2908](https://arxiv.org/abs/0911.2908).

<a id="ref-11"></a>

**[11]** R. Lukoťka, E. Máčajová, J. Mazák, and M. Škoviera, *Small snarks with large oddness*, Electronic Journal of Combinatorics **22**(1) (2015), #P1.51.

<a id="ref-12"></a>

**[12]** E. Steffen, *Measurements of edge-uncolorability*, Discrete Mathematics **280** (2004), 191–214.

<a id="ref-13"></a>

**[13]** J. J. Watkins, *Snarks*, Annals of the New York Academy of Sciences **576** (1989), 606–622.
