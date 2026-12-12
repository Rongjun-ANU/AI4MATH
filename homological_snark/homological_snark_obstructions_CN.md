# 曲面上斯纳克图泰特着色的同调无和障碍

Gemini 4 Neon, GPT 6.3 Astra and Igniz

2026 年 12 月 10 日

[English](homological_snark_obstructions.md) · [PDF](homological_snark_obstructions.pdf) · [LaTeX 源码](homological_snark_obstructions.tex) · [Lean 定理对照表](lean/README.md#manuscript-statements) · [交互导读](interactive_guide_homological_snark_obstructions_CN.html)

## 摘要

将 Petersen 图 $P_{10}$ 以半十二面体的形式嵌入实射影平面 $\mathbb{R}P^2$ 后，它的六个 $2$-因子都代表唯一的非零同调类 $1 \in H_1(\mathbb{R}P^2;\mathbb{F}_2)$。由此只需两行就能从拓扑上证明 $P_{10}$ 没有泰特着色（正常 $3$-边着色）。因为在无和集中，任何三个同调类的和都不可能为 $0$。受近期射影平面和环面上斯纳克图分类工作的启发，我们研究如下问题。将连通无桥立方图 $G$ 连续映入闭曲面 $\Sigma$ 时，在什么条件下，其 $2$-因子的同调像 $\mathcal{H}_{2,\iota}(G,\Sigma) \subseteq H_1(\Sigma;\mathbb{F}_2)$ 是无和集？本文给出三项主要结果。

第一，结合 Lovász 匹配格定理（1987）在立方图上的特例、立方图紧割的刚性以及 $\mathbb{F}_2^r$ 中无和集在 $r\le 3$ 时的仿射超平面结构，我们证明了一个普遍的低亏格不可能性定理。对任意循环 $4$-边连通的斯纳克图 $G \not\cong P_{10}$，从它到球面 $S^2$、实射影平面 $\mathbb{R}P^2$、环面 $T^2$、克莱因瓶 $K$ 或 $N_3$ 的连续映射（特别是任意嵌入），都无法使 $\mathcal{H}_{2,\iota}(G,\Sigma)$ 成为无和集。这些曲面均满足 $\beta_1(\Sigma;\mathbb{F}_2)\le 3$。对任意连通无桥立方图 $G$，$\mathcal{F}_2(G)$ 包含在某个不经过 $0$ 的仿射超平面中，当且仅当它的紧割分解含有 Petersen 砖。若 $G$ 不可 $3$-边着色，则该条件也等价于 $r_{\mathrm{sf}}(G)=1$。例子 $P_{10}\oplus_2 P_{10}$ 表明，仅有 $2$-边连通性还不够。

第二，我们定义代数无和秩 $r_{\mathrm{sf}}(G)$。对于由花斯纳克图 $J_k$ 构成的无穷图族（$k\ge 5$ 且为奇数，$`|V(J_k)|=4k`$），禁集 $\mathcal{F}_2(J_k)\cup \mathcal{F}_2(J_k)^{\oplus 3}$ 覆盖了 $`Z_1^{\mathrm{even}}(J_k;\mathbb{F}_2)\setminus\{0\}`$ 中 $`100\%`$ 的元素。我们把饱和性问题归结为一个由 $27\times 27$ 布尔转移矩阵构成的有限半群。对奇数 $k\ge 5$ 取闭包，恰好得到 $316$ 个由非零词产生的矩阵，其扭迹均为正。相比之下，$k=3$ 时仅覆盖 $54/63$。于是 $`r_{\mathrm{sf}}(J_k) = \dim Z_1(J_k)-1 = 2k = |V(J_k)|/2 \to \infty`$。在任何闭曲面上，只要 $J_k$ 的胞腔嵌入有 $F\ge 3$ 个面，$\mathcal{H}_{2,\iota}(J_k,\Sigma)$ 就不可能是无和集。

第三，当维数达到临界值 $r=4$ 时，首次出现无法包含在任何避开原点的仿射超平面中的无和集。这种集合恰有 $5$ 个元素，且在 $\mathrm{GL}(4,\mathbb{F}_2)$ 的作用下只有一种。两张 $18$ 阶 Blanuša 斯纳克图揭示了代数条件与几何实现之间的差距。Blanuša 1（$`|\mathrm{Aut}|=8`$，有 $20$ 个二因子）达到代数最小值 $r_{\mathrm{sf}}(B_1)=4$。在 $\mathrm{span}(\mathcal{F}_2(B_1))$ 中恰有两个余维为 $4$ 的核能达到该值，它们在 $Z_1(B_1;\mathbb{F}_2)$ 中共有 $32$ 个扩张。然而，在 $\Sigma_2$ 上，无和可定向嵌入所占比例为 $0/432$，在 $N_4$ 上则有 $0$ 个无和胞腔嵌入。首次实现无和性的可定向亏格为 $g=3$，此时满足条件的旋转系统占 $24/17{,}296$，分成五个 $\mathrm{Aut}(B_1)$-轨道，大小分别为 $4,4,4,4,8$。Blanuša 2（$`|\mathrm{Aut}|=4`$，有 $19$ 个二因子）的秩恰为 $r_{\mathrm{sf}}(B_2)=5$。在 $g=3$ 时无和嵌入占 $0/18{,}608$，直到 $g=4$ 时才首次出现，占 $11{,}506/85{,}760$。对六个较大的 Isaacs 点积图族按图同构精确去重后，得到 $185$ 张两两不同构、阶数满足 $26\le n\le 30$ 的斯纳克图，无一满足 $r_{\mathrm{sf}}=4$。House of Graphs 目录中有一张 $20$ 阶、循环 $4$-边连通、围长为 $5$ 的图满足 $r_{\mathrm{sf}}=4$，但面长下界排除了它在 $\beta_1=4$ 时的无和胞腔嵌入。随文提供的 Python 和 C++17 程序可复现表 [1](#tab-named) 至表 [3](#tab-blanusa-orient)、$20$ 阶实例的计算以及花斯纳克图的转移矩阵计算。

## 1. 引言

本文只考虑有限、连通且不含自环的图。除收缩紧割时暂时产生的平行边外，所有图都是简单图。无桥立方图 $G=(V,E)$ 的**泰特着色**（正常 $3$-边着色）将 $E(G)$ 划分为三个完美匹配 $M_1,M_2,M_3$。等价地，取其补集就得到三个 $2$-因子 $F_i = E(G)\setminus M_i$，它们在圈空间 $Z_1(G;\mathbb{F}_2)$ 中的 $\mathbb{F}_2$-和为零，即

<a id="eq-tait-sum"></a>

$$
F_1 \oplus F_2 \oplus F_3 = \emptyset. \tag{1}
$$

在泰特对四色定理的表述中，障碍来自不可 $3$-边着色的无桥立方图。循环 $4$-边连通、围长至少为 $5$、边色数为 $4$ 的立方图称为**非平凡斯纳克图**（nontrivial snark）。

将 Petersen 图 $P_{10}$ 以半十二面体的形式嵌入实射影平面 $\mathbb{R}P^2$，所得对偶图为 $K_6$。在模 $2$ 意义下，任意面边界之和都对应 $K_6$ 的一个边割，其大小 $`s(6-s)\in\{0,5,8,9\}`$ 不可能等于 $10$。$P_{10}$ 的六个 $2$-因子各有 $10$ 条边，因此无一同调于零，每个 $2$-因子都映到 $1\in H_1(\mathbb{R}P^2;\mathbb{F}_2)\cong\mathbb{F}_2$。也可以从交数理解这一点。在 $\mathbb{R}P^2$ 上，若两条本质闭曲线互不相交，它们所代表的同一非零类的模 $2$ 自交数却为 $1$，产生矛盾。因此，每对互补的五边形中，一个是围成面的可缩圈（同调类为 $0$，对应于在 $K_6$ 中孤立一个顶点的 $5$ 边割），另一个是本质 $5$-圈（同调类为 $1$）。于是 $\mathcal{F}_2(P_{10})$ 在 $`\iota_*\colon Z_1(P_{10};\mathbb{F}_2)\to H_1(\mathbb{R}P^2;\mathbb{F}_2)`$ 下的像是单点集 $`\{1\}`$。在 $\mathbb{F}_2$ 中有 $1+1+1 = 1 \neq 0$，所以即使传到同调群中，式 [(1)](#eq-tait-sum) 也无法成立。

拓扑图论近年的进展使低亏格斯纳克图的分类更加清晰。Inoue、Kawarabayashi、Miyashita、Mohar 和 Sonobe〔[10](#ref-10)〕证明，$P_{10}$ 是唯一能嵌入 $\mathbb{R}P^2$ 的非平凡斯纳克图。Kidner、Steffen 和 Yu〔[13](#ref-13)〕则证明，当 $r=4,5$ 时，射影平面上不含 Petersen 图作为子式的 $r$-图均可 $r$-边着色。随后，Inoue 等人〔[11](#ref-11)，定理 1.3〕证明了 Grünbaum 于 1968 年提出的猜想在环面上的情形。该猜想推广到所有曲面时，在亏格 $5$ 已有反例。他们将所有非平凡环面斯纳克图分为 $P_{10}$ 以及由若干个 $P_{10}$ 反复作 Isaacs 点积得到的 Blanuša-H 和 Blanuša-V 两族。由此自然引出下面的问题。

> **核心问题**
>
> 在 $\mathbb{R}P^2$ 上，利用 $\mathbb{F}_2$-同调像的无和性，只需两行就能证明 $P_{10}$ 不可 $3$-边着色。这一论证能否推广到环面 $T^2$、克莱因瓶 $K$ 或更高亏格曲面 $\Sigma$ 上的其他非平凡斯纳克图？

我们证明，对所有满足 $\beta_1(\Sigma;\mathbb{F}_2)\le 3$ 的曲面，答案都是否定的。即便允许更高的亏格，产生这种同调障碍所需的秩仍可随图的阶数线性增长，达到理论上界。

### 1.1 主要结果

对任意连通立方图 $G$，用 $\mathcal{F}_2(G)\subset Z_1(G;\mathbb{F}_2)$ 表示 $G$ 的所有 $2$-因子组成的集合。给定到闭曲面 $\Sigma$ 的任意连续映射 $\iota\colon G\to \Sigma$（特别是任意嵌入），记

$$
\mathcal{H}_{2,\iota}(G,\Sigma) \mathrel{:=} \{\iota_*[F] \in H_1(\Sigma;\mathbb{F}_2) : F \in \mathcal{F}_2(G)\}
$$

若上下文已明确 $\iota$，则简记为 $\mathcal{H}_2(G,\Sigma)$。若在允许元素重复的情形下，子集 $S\subseteq \mathbb{F}_2^r$ 中仍不存在满足 $a+b+c=0$（等价于 $a+b=c$）的三个元素 $a,b,c\in S$，就称它为**无和集**。特别地，$0\notin S$。若 $\mathcal{H}_{2,\iota}(G,\Sigma)$ 是无和集，仅在 $H_1(\Sigma;\mathbb{F}_2)$ 中就能排除式 [(1)](#eq-tait-sum)。

**定义 1.1（代数无和秩）**

设 $G$ 是不可 $3$-边着色的连通无桥立方图。考虑所有能使 $\phi(\mathcal{F}_2(G))$ 成为无和集的 $\mathbb{F}_2$-线性映射 $\phi\colon Z_1(G;\mathbb{F}_2)\to\mathbb{F}_2^r$。我们把可取的最小整数 $r\ge 1$ 称为图的**代数无和秩** $r_{\mathrm{sf}}(G)$。

对任何不可 $3$-边着色的无桥立方图 $G$，在 $Z_1(G;\mathbb{F}_2)$ 中都不存在三个和为 $0$ 的 $2$-因子（引理 [2.1](#lem-snark-z1)），所以 $r_{\mathrm{sf}}(G)$ 有良好定义，并满足 $`1 \le r_{\mathrm{sf}}(G) \le \dim Z_1(G;\mathbb{F}_2) = |E|-|V|+1`$。由 König 定理，二部立方图都可 $3$-边着色，因此这样的 $G$ 一定是非二部图。于是**偶圈空间** $`Z_1^{\mathrm{even}}(G;\mathbb{F}_2) \mathrel{:=} \{Z\in Z_1(G;\mathbb{F}_2) : |Z|\equiv 0\pmod 2\}`$ 在 $Z_1(G;\mathbb{F}_2)$ 中的余维为 $1$。每个 $2$-因子都有 $`|V(G)|`$ 条边，这个数是偶数，故 $\mathcal{F}_2(G)\subseteq Z_1^{\mathrm{even}}(G;\mathbb{F}_2)$，进而 $`r_{\mathrm{sf}}(G) \le \dim Z_1(G;\mathbb{F}_2) - 1 = |V(G)|/2`$。

**1.** **低亏格不可能性与砖的刻画（定理 [3.1](#thm-nogo)）。** 对连通无桥立方图 $G$，$\mathcal{F}_2(G)$ 包含在 $Z_1(G;\mathbb{F}_2)$ 中某个不经过 $0$ 的仿射超平面内，当且仅当它的紧割分解含有 Petersen 砖。当 $G$ 不可 $3$-边着色时，这等价于 $r_{\mathrm{sf}}(G)=1$。特别地，每张循环 $4$-边连通的斯纳克图 $G\not\cong P_{10}$ 都满足 $r_{\mathrm{sf}}(G)\ge 4$。因此，从该图到 $S^2$、$\mathbb{R}P^2$、$T^2$、$K$ 或 $N_3$（$0\le \beta_1(\Sigma;\mathbb{F}_2)\le 3$）的连续映射均无法使 $\mathcal{H}_{2,\iota}(G,\Sigma)$ 成为无和集。$2$-边和 $P_{10}\oplus_2 P_{10}$ 表明，仅有 $2$-边连通性无法排除 $r_{\mathrm{sf}}=1$。

**2.** **花斯纳克图的完全饱和与秩的线性增长（定理 [4.1](#thm-flower)）。** 对任意奇数 $k\ge 5$，花斯纳克图 $J_k$（$`|V|=4k`$）的禁集覆盖偶圈空间的全部非零元素，即

$$
\mathrm{Forb}(J_k) \mathrel{:=} \mathcal{F}_2(J_k) \cup \mathcal{F}_2(J_k)^{\oplus 3} = Z_1^{\mathrm{even}}(J_k;\mathbb{F}_2)\setminus\{0\}.
$$

因此 $`r_{\mathrm{sf}}(J_k) = \dim Z_1(J_k)-1 = 2k = |V(J_k)|/2 \to \infty`$，达到一般情形的上界。几何上，无论闭曲面是否可定向，只要 $J_k$ 的胞腔嵌入有 $F\ge 3$ 个面，$\mathcal{H}_{2,\iota}(J_k,\Sigma)$ 就不可能是无和集。

**3.** **临界值 $r=4$ 处的代数与几何分离（定理 [5.1](#thm-blanusa) 和第 [5](#sec-r4) 节）。** 在两张 $18$ 阶 Blanuša 斯纳克图中，Blanuša 1（$`|\mathrm{Aut}|=8`$，有 $20$ 个二因子）通过 $\mathrm{span}(\mathcal{F}_2)$ 中两个余维为 $4$ 的核达到 $r_{\mathrm{sf}}(B_1)=4$。在 $\Sigma_2$ 上，无和可定向嵌入占 $0/432$，在 $N_4$ 上则有 $0$ 个无和胞腔嵌入。实现同调像无和的最小可定向亏格为 $g=3$，相应的旋转系统占 $24/17{,}296$，分成五个 $\mathrm{Aut}(B_1)$-轨道，大小分别为 $4,4,4,4,8$。Blanuša 2（$`|\mathrm{Aut}|=4`$，有 $19$ 个二因子）的秩恰为 $r_{\mathrm{sf}}(B_2)=5$，在 $g=3$ 时无和嵌入占 $0/18{,}608$，直到 $g=4$ 才首次出现，占 $11{,}506/85{,}760$。六个较大的 Isaacs 点积图族经精确同构去重后，在 $26\le n\le 30$ 的范围内共有 $185$ 张不同的斯纳克图，其中没有图满足 $r_{\mathrm{sf}}=4$。House of Graphs 目录中有一张 $20$ 阶、循环 $4$-边连通、围长为 $5$ 的图达到 $r_{\mathrm{sf}}=4$，但它在 $\beta_1=4$ 时没有无和胞腔嵌入。

## 2. 圈空间、匹配格与无和集的超平面刚性

先给出三个基础结果，说明 $2$-因子、Lovász 匹配格定理与 $\mathbb{F}_2^r$ 中的无和集之间的联系。

<a id="lem-snark-z1"></a>

**引理 2.1（$Z_1$ 中的无和性刻画不可 $3$-边着色性）**

连通无桥立方图 $G$ 不可 $3$-边着色，当且仅当 $\mathcal{F}_2(G)$ 在 $Z_1(G;\mathbb{F}_2)$ 中是无和集。

**证明**

若 $G$ 有一个泰特着色，颜色类为 $M_1,M_2,M_3$，则 $F_i=E\setminus M_i\in\mathcal{F}_2(G)$ 满足 $F_1\oplus F_2\oplus F_3=\emptyset$。反过来，设 $F_1,F_2,F_3\in\mathcal{F}_2(G)$ 满足 $F_1\oplus F_2\oplus F_3=\emptyset$，令 $M_i=E\setminus F_i$ 为相应的补完美匹配。每条边属于 $`\{F_1,F_2,F_3\}`$ 中的 $0$ 个或 $2$ 个因子，因而属于 $`\{M_1,M_2,M_3\}`$ 中的 $3$ 个或 $1$ 个匹配。对任意顶点 $v$，有 $\sum_{i=1}^3\deg_{M_i}(v)=3$。若某条关联边同时属于三个 $M_i$，则 $v$ 处其余两条边都不属于任何一个匹配，与上述奇偶性矛盾。因此每条边恰好属于一个 $M_i$，故 $(M_1,M_2,M_3)$ 给出泰特着色。  ◻

对不可 $3$-边着色的立方图 $G$，定义它的**禁集**为

$$
\mathrm{Forb}(G) \mathrel{:=} \mathcal{F}_2(G) \cup \{F_1\oplus F_2\oplus F_3 : F_1,F_2,F_3\in\mathcal{F}_2(G)\} \subseteq Z_1^{\mathrm{even}}(G;\mathbb{F}_2)\setminus\{0\}.
$$

取 $F_1=F_2$ 即可得到整个 $\mathcal{F}_2(G)$，因而 $\mathrm{Forb}(G)$ 恰由三个 $2$-因子在 $\mathbb{F}_2$ 上的所有可能的和组成，这些因子允许重复。线性映射 $\phi\colon Z_1(G;\mathbb{F}_2)\to\mathbb{F}_2^r$ 给出无和像 $\phi(\mathcal{F}_2(G))$，当且仅当 $\ker(\phi)\cap\mathrm{Forb}(G)=\emptyset$。特别地，对任意胞腔嵌入 $\iota\colon G\hookrightarrow\Sigma$，设其面边界空间为 $B_1(G,\Sigma)\subseteq Z_1(G;\mathbb{F}_2)$，则同调像 $\mathcal{H}_{2,\iota}(G,\Sigma)$ 是无和集，当且仅当 $B_1(G,\Sigma)\cap\mathrm{Forb}(G)=\emptyset$。用拟阵论的语言，$r_{\mathrm{sf}}(G)$ 等于由 $\mathrm{Forb}(G)\subset Z_1(G;\mathbb{F}_2)$ 表示的二元拟阵的**临界数**（见 Geelen 和 Nelson〔[9](#ref-9)〕）。这是因为先把核限制到 $\mathrm{span}(\mathrm{Forb}(G))$ 上，再沿补空间扩张，最小余维保持不变。

<a id="lem-f2-hyp"></a>

**引理 2.2（$\mathbb{F}_2^r$ 中无和集的超平面刚性）**

对任意 $`r\in\{1,2,3\}`$ 及任意无和子集 $S\subseteq\mathbb{F}_2^r$，都存在非零线性泛函 $\ell\colon\mathbb{F}_2^r\to\mathbb{F}_2$，使该子集包含在不经过 $0$ 的仿射超平面 $`\{x\in\mathbb{F}_2^r : \ell(x)=1\}`$ 中。当 $r=4$ 时，无和子集 $S\subseteq\mathbb{F}_2^4$ 无法包含在任何不经过 $0$ 的仿射超平面中，当且仅当 $`|S|=5`$，且 $S$ 在 $\mathrm{GL}(4,\mathbb{F}_2)$ 的作用下等价于下列集合

$$
S_5 \mathrel{:=} \{e_1,\, e_2,\, e_3,\, e_4,\, e_1+e_2+e_3+e_4\}.
$$

在 $\mathbb{F}_2^4$ 中，这样的非超平面无和集恰有 $`|\mathrm{GL}(4,\mathbb{F}_2)|/5! = 20{,}160/120 = 168`$ 个。

**证明**

关于 $\mathbb{F}_2^r$ 中无和集的一般结构，已有经典结果（见 Clark 和 Pedersen〔[6](#ref-6)〕，亦见引述该文的〔[15](#ref-15)〕）。这里给出适用于所有 $r\le 4$ 的简短自足证明。若 $S=\emptyset$，则每个不经过 $0$ 的仿射超平面都包含 $S$。以下设 $S\neq\emptyset$。由 $S$ 的无和性，$0\notin S$，且 $S$ 中任意三个元素的和都不为 $0$。固定 $a\in S$，将 $`\mathbb{F}_2^r\setminus\{a\}`$ 中其余 $2^r-2$ 个非零向量分成 $2^{r-1}-1$ 个互不相交的二元组 $`\{y,a+y\}`$。每组至多有一个元素属于 $S$，故 $`|S|\le 2^{r-1}`$。

- 当 $r=1$ 时，$`S\subseteq\{1\}`$ 包含在 $`\{x_1=1\}`$ 中。

- 当 $r=2$ 时，$`|S|\le 2`$。在 $\mathbb{F}_2^2$ 中，任取至多两个不同的非零向量，它们都线性无关。将其扩充成一组基，就可构造在 $S$ 上恒取值 $1$ 的线性泛函。

- 当 $r=3$ 时，$`|S|\le 4`$。若 $`|S|\le 3`$，则 $S$ 线性无关，因为在 $\le 3$ 个不同的非零向量之间，非平凡线性关系只能是 $a+b+c=0$，这与无和性矛盾。故存在将 $S$ 中所有元素都映到 $1$ 的线性泛函。若 $`|S|=4`$，任取三个元素 $a,b,c\in S$，它们构成 $\mathbb{F}_2^3$ 的一组基。两两之和 $a+b,b+c,a+c$ 均不在 $S$ 中，所以第四个元素只能是 $a+b+c$。满足 $\ell(a)=\ell(b)=\ell(c)=1$ 的唯一线性泛函 $\ell$ 也满足 $\ell(a+b+c)=1$。

- 当 $r=4$ 时，线性方程组 $\ell(v)=1$（$v\in S$）无解，等价于 $`(0,1)\in\mathrm{span}\{(v,1):v\in S\}\subset\mathbb{F}_2^5`$，也等价于 $S$ 中有奇数个向量的和为 $0$。事实上，赋值 $v\mapsto 1$ 能延拓为 $\mathrm{span}(S)$ 上的线性泛函，当且仅当它保持 $S$ 中元素之间的所有线性关系。

若方程组无解，取一个极小的奇数项零和子集 $T\subseteq S$。由无和性，$`|T|\ge 5`$。若 $`|T|\ge 7`$，则从 $T$ 中任取五个元素，它们在 $\mathbb{F}_2^4$ 中线性相关，故包含一个大小为 $4$ 或 $5$ 的非空零和子集 $U$。若 $`|U|=5`$，则 $U$ 与极小性矛盾。若 $`|U|=4`$，则 $T\setminus U$ 仍是奇数项零和子集，且其大小为 $`|T|-4 < |T|`$，再次矛盾。故 $`|T|=5`$。

$T$ 中任意四个元素都线性无关。否则，$T$ 含有大小 $\le 3$ 的零和子集，或者含有一个 $4$ 项零和子集，迫使第五个元素为 $0$。因此 $T$ 在 $\mathrm{GL}(4,\mathbb{F}_2)$ 的作用下等价于 $S_5$。此外，$S_5$ 是 $\mathbb{F}_2^4$ 中的极大无和集，因为它的 $\binom{5}{2}=10$ 个两两之和恰为全部六个重量为 $2$ 的向量和全部四个重量为 $3$ 的向量，穷尽了 $`\mathbb{F}_2^4\setminus(S_5\cup\{0\})`$。因此 $S=T$。$S_5$ 在 $\mathrm{GL}(4,\mathbb{F}_2)$ 中的稳定子在这五个元素上实现整个对称群 $\mathrm{Sym}(5)$，阶为 $120$。故轨道大小为 $`|\mathrm{GL}(4,\mathbb{F}_2)|/120 = 168`$，随文程序的第 1 组穷举计算也验证了这一计数。  ◻

下面把超平面障碍与匹配理论联系起来。若连通图的每条边都属于某个完美匹配，就称它为**匹配覆盖图**。由 Petersen 定理及 Schönberger 的加强形式，每张连通无桥（$2$-边连通）立方图都是匹配覆盖图。若对图 $G$ 的每个完美匹配 $M$ 都有 $`|M\cap\partial(X)|=1`$，就称割 $\partial(X)$ 为**紧割**。若 $`|X|,|V\setminus X|\ge 3`$，就称该割为**非平凡割**。递归地收缩非平凡紧割的两岸，可将 $G$ 分解为若干**支架**（brace，二部图）和**砖**（brick，非二部、$3$-连通、双临界）。忽略平行边的差异后，该多重集唯一〔[16](#ref-16)〕。记 $P(G)\subset\mathbb{R}^{E(G)}$ 为 $G$ 的完美匹配多胞体，$\mathrm{Lat}(\mathcal{M}(G))\subseteq\mathbb{Z}^{E(G)}$ 为由 $G$ 的完美匹配的关联向量 $\chi_M$ 生成的整数格。

<a id="thm-lovasz"></a>

**定理 2.3（Lovász 匹配格定理在立方图上的特例〔[16](#ref-16)，[17](#ref-17)，[5](#ref-5)，[1](#ref-1)〕）**

对每张连通无桥立方图 $G$，全一向量 $\mathbf{1}\in\mathbb{Z}^{E(G)}$ 属于 $\mathrm{Lat}(\mathcal{M}(G))$，当且仅当 $G$ 的紧割分解中不含 Petersen 砖。

**关于假设的说明**

对一般的不含 Petersen 砖的匹配覆盖图 $G$，Lovász 匹配格定理〔[16](#ref-16)〕（另见〔[1](#ref-1)，定理 1.1–1.2〕）给出 $\mathrm{Lat}(\mathcal{M}(G)) = \mathrm{lin}_{\mathbb{R}}(P(G))\cap\mathbb{Z}^{E(G)}$。一般情况下，属于实线性张成空间这一条件不可省略。例如，给一个 $6$-圈加一条连接对顶点的弦，所得图既是二部图又是匹配覆盖图，故不含 Petersen 砖，但 $\mathbf{1}\notin\mathrm{lin}_{\mathbb{R}}(P(G))$。

当 $G$ 是连通无桥立方图时，向量 $x=\frac{1}{3}\mathbf{1}$ 满足 $x\ge 0$，且对所有 $v\in V$ 都有 $x(\partial(v))=1$。对每个奇数阶顶点集 $U\subset V$，还有 $`x(\partial(U))=\frac{1}{3}|\partial(U)|\ge 1`$，因为 $`|\partial(U)|`$ 为奇数且 $\ge 2$，故 $\ge 3$。由 Edmonds 匹配多胞体定理，$\frac{1}{3}\mathbf{1}\in P(G)$，因而自动有 $\mathbf{1}\in\mathrm{lin}_{\mathbb{R}}(P(G))\cap\mathbb{Z}^{E(G)}$。反过来，若 $G$ 含有 Petersen 砖，则如下文定理 [3.1](#thm-nogo)(a) 的证明所示，每个完美匹配与该砖中某个固定五边形 $C$ 相交的边数都为偶数，而 $\mathbf{1}(C)=5$ 是奇数，因此 $\mathbf{1}\notin\mathrm{Lat}(\mathcal{M}(G))$。  ◻

<a id="lem-tight-3cut"></a>

**引理 2.4（Kothari、de Carvalho、Lucchesi 和 Little〔[14](#ref-14)，定理 8〕）**

在任意连通且 $2$-边连通的立方图 $G$ 中，每个紧割都恰有 $3$ 条边。

**证明概要**

由于 $x=\frac{1}{3}\mathbf{1}\in P(G)$ 是完美匹配关联向量的凸组合，对每个紧割 $\partial(X)$ 都有 $`1 = x(\partial(X)) = \frac{1}{3}|\partial(X)|`$，从而 $`|\partial(X)|=3`$。  ◻

## 3. 低亏格不可能性定理与砖的刻画

将引理 [2.2](#lem-f2-hyp) 至 [2.4](#lem-tight-3cut) 与定理 [2.3](#thm-lovasz) 结合，就得到第一个主要结果。

<a id="thm-nogo"></a>

**定理 3.1（超平面刻画与低亏格不可能性）**

设 $G$ 是连通无桥立方图。

**(a)** $\mathcal{F}_2(G)$ 包含在 $Z_1(G;\mathbb{F}_2)$ 中某个不经过 $0$ 的仿射超平面内，当且仅当 $G$ 的紧割分解含有 Petersen 砖。当 $G$ 不可 $3$-边着色时，前一条件等价于 $r_{\mathrm{sf}}(G)=1$。

**(b)** 若 $G\not\cong P_{10}$ 循环 $4$-边连通且不可 $3$-边着色，则 $\mathcal{F}_2(G)$ 在 $\mathbb{F}_2$ 上存在奇数项零和，且 $r_{\mathrm{sf}}(G)\ge 4$。因此，对每个满足 $0\le \beta_1(\Sigma;\mathbb{F}_2)\le 3$ 的闭曲面 $\Sigma$，即球面 $S^2$、实射影平面 $\mathbb{R}P^2$、环面 $T^2$、克莱因瓶 $K$ 和 $N_3$，均不存在使 $\mathcal{H}_{2,\iota}(G,\Sigma)\subseteq H_1(\Sigma;\mathbb{F}_2)$ 成为无和集的连续映射 $\iota\colon G\to\Sigma$。特别地，无论胞腔嵌入还是非胞腔嵌入，都不可能实现这种无和性。

**证明**

**(a)** 先设 $G$ 的紧割分解中不含 Petersen 砖。由定理 [2.3](#thm-lovasz)，存在完美匹配 $M_1,\dots,M_s$ 和整数 $a_1,\dots,a_s\in\mathbb{Z}$，使得 $\sum_{i=1}^s a_i\chi_{M_i}=\mathbf{1}$。将与任意顶点 $v\in V(G)$ 关联的边所对应的坐标相加，得到 $\sum_{i=1}^s a_i = \deg_G(v) = 3 \equiv 1\pmod 2$。令 $`I\mathrel{:=} \{i : a_i \text{ 为奇数}\}`$，则 $`|I|`$ 为奇数，且 $\sum_{i\in I}\chi_{M_i}\equiv\mathbf{1}\pmod 2$。取相应的补 $2$-因子 $F_i=E(G)\setminus M_i$。在 $\mathbb{F}_2^{E(G)}$ 中有 $\chi_{F_i}=\mathbf{1}+\chi_{M_i}$，因而

<a id="eq-odd-zerosum"></a>

$$
\sum_{i\in I}\chi_{F_i} = |I|\cdot\mathbf{1} + \sum_{i\in I}\chi_{M_i} = \mathbf{1}+\mathbf{1} = \mathbf{0} \in Z_1(G;\mathbb{F}_2). \tag{2}
$$

对任意线性泛函 $\ell\colon Z_1(G;\mathbb{F}_2)\to\mathbb{F}_2$，若对所有 $F\in\mathcal{F}_2(G)$ 都有 $\ell(F)=1$，则 $`\ell\bigl(\sum_{i\in I}F_i\bigr)=|I|\cdot 1 = 1 \neq 0`$，与式 [(2)](#eq-odd-zerosum) 矛盾。因此，$\mathcal{F}_2(G)$ 无法包含在任何不经过 $0$ 的仿射超平面中。

反过来，设 $G$ 的紧割分解含有 Petersen 砖 $P_{10}$。固定该砖中的一个五边形，以 $C\subseteq E(P_{10})\subseteq E(G)$ 表示它的 $5$ 条边组成的集合。图 $G$ 的每个完美匹配 $M$ 限制到任一紧割收缩图上仍是完美匹配。因此，对 $G$ 的每个完美匹配 $M$，交集大小 $`|M\cap C|\in\{0,2\}`$ 必为偶数〔[16](#ref-16)，[5](#ref-5)〕。于是，对每个 $2$-因子 $F=E(G)\setminus M$，都有

$$
|F\cap C| = |C| - |M\cap C| \equiv 5 - 0 \equiv 1 \pmod 2,
$$

故线性泛函 $`\ell_C(Z) \mathrel{:=} |Z\cap C|\bmod 2`$ 对所有 $F\in\mathcal{F}_2(G)$ 均满足 $\ell_C(F)=1$。这说明 $\mathcal{F}_2(G)$ 包含在一个不经过 $0$ 的仿射超平面内，也证明了 $r_{\mathrm{sf}}(G)=1$。

**(b)** 设 $G\not\cong P_{10}$ 循环 $4$-边连通且不可 $3$-边着色。此时 $G$ 必为 $3$-边连通，因为立方图中的 $2$ 边割会分离出两个都含有圈的分支。该图也没有非平凡的 $3$ 边割。由引理 [2.4](#lem-tight-3cut)（另见〔[14](#ref-14)，推论 9〕），$G$ 没有非平凡紧割。由于它是非二部图，$G$ 本身就是一块不同于 $P_{10}$ 的砖。由 (a) 可知，$\mathcal{F}_2(G)$ 存在式 [(2)](#eq-odd-zerosum) 的奇数项零和，且无法包含在任何不经过 $0$ 的仿射超平面内。

现取任意 $\mathbb{F}_2$-线性映射 $\phi\colon Z_1(G;\mathbb{F}_2)\to\mathbb{F}_2^r$，其中 $r\le 3$。特别地，若目标曲面满足 $0\le\beta_1(\Sigma;\mathbb{F}_2)\le 3$，对任意连续映射 $\iota\colon G\to\Sigma$ 便可取 $`\phi=\iota_*\colon Z_1(G;\mathbb{F}_2)\to H_1(\Sigma;\mathbb{F}_2)\cong\mathbb{F}_2^{\beta_1}`$。当 $\beta_1=0$ 时，$`\iota_*=0`$，故 $0\in\mathcal{H}_{2,\iota}$，像集不可能无和。若 $\phi(\mathcal{F}_2(G))$ 是无和集，由引理 [2.2](#lem-f2-hyp)，$\phi(\mathcal{F}_2(G))$ 包含在 $\mathbb{F}_2^r$ 的某个仿射超平面 $`\{\ell(x)=1\}`$ 中。沿 $\phi$ 拉回 $\ell$ 就会使 $\mathcal{F}_2(G)$ 包含在 $Z_1(G;\mathbb{F}_2)$ 的仿射超平面 $`\{\ell\circ\phi = 1\}`$ 中，与式 [(2)](#eq-odd-zerosum) 矛盾。因此 $r_{\mathrm{sf}}(G)\ge 4$。  ◻

**注 3.2（完美匹配的奇覆盖与二元匹配空间）**

式 [(2)](#eq-odd-zerosum) 等价于用完美匹配对 $E(G)$ 作**奇覆盖**，即取一个含奇数个完美匹配的族 $`\{M_i\}_{i\in I}`$，使每条边都被覆盖奇数次。因此，定理 [3.1](#thm-nogo)(a) 说明，连通无桥立方图存在完美匹配奇覆盖，当且仅当其紧割分解中没有 Petersen 砖。这就回答了 Fouquet 和 Vanherpe〔[8](#ref-8)，第 6 节，问题 6.4〕提出的存在性问题。对非 Petersen 砖，de Carvalho 和 Little〔[4](#ref-4)，定理 1.1〕给出的二元匹配空间维数公式提供了从二元向量空间推导同一障碍的另一条途径。

<a id="rem-sharpness"></a>

**注 3.3（循环 $4$-边连通条件的紧性）**

定理 [3.1](#thm-nogo)(b) 中的循环 $4$-边连通条件不能放宽为仅要求 $2$-边连通（无桥）。考虑 $20$ 阶的 $2$-边和 $G = P_{10}\oplus_2 P_{10}$。从两份 $P_{10}$ 中各删去一条边 $e_i$，再把两边的端点跨图连接，形成一个 $2$ 边割（$\lambda_c(G)=2$）。该图无桥，围长为 $5$，有 $20$ 个二因子，却满足 $r_{\mathrm{sf}}(G)=1$。这是因为第一份图中任何避开 $e_1$ 的五边形都与每个完美匹配相交于 $0$ 或 $2$ 条边。事实上，$G$ 有一个非平凡的紧 $3$ 边割。按验证程序第 2 组的顶点编号，割 $`\partial(\{0,\dots,10\}) = \{(1,11),(10,14),(10,15)\}`$ 与全部 $20$ 个完美匹配都恰好相交一次。沿此割收缩即可得到砖 $P_{10}$。由〔[14](#ref-14)，推论 9〕，任何没有非平凡 $3$ 边割的无桥立方图本身就是砖或支架。

**注 3.4（与环面斯纳克图分类的联系）**

由 Inoue、Kawarabayashi、Miyashita、Mohar 和 Sonobe〔[11](#ref-11)，定理 1.3〕的结果，每张非平凡环面斯纳克图要么是 $P_{10}$，要么属于 Blanuša-H 或 Blanuša-V 点积图族。定理 [3.1](#thm-nogo)(b) 表明，尽管非平凡环面斯纳克图有无穷多张，除 $P_{10}$ 本身之外，没有一张图能借助无和的 $\mathbb{F}_2$-同调像 $\mathcal{H}_{2,\iota}(G,T^2)$ 来证明其不可 $3$-边着色。

## 4. 花斯纳克图的偶圈空间完全饱和

前面已经得到 $r_{\mathrm{sf}}(G)$ 的下界 $4$。本节证明，对 Isaacs 构造的花斯纳克图〔[12](#ref-12)〕，这个秩随图的阶数线性增长，且始终达到理论上界 $`\dim Z_1(G;\mathbb{F}_2)-1 = |V(G)|/2`$。

对奇数 $k\ge 3$，**花斯纳克图**（Flower snark）$J_k$ 有 $4k$ 个顶点，分为 $k$ 个花瓣 $`\{a_i,b_i,c_i,d_i\}`$（$i\in\mathbb{Z}_k$）。每个花瓣内部有三条爪形辐边 $a_ib_i,a_ic_i,a_id_i$。花瓣 $i$ 和 $i+1$ 之间的连接边组成一个含 $3$ 条边的集合 $`L_i = \{b_ib_{i+1},\, c_ic'_{i+1},\, d_id'_{i+1}\}`$。当 $0\le i\le k-2$ 时取 $(c'_{i+1},d'_{i+1})=(c_{i+1},d_{i+1})$，而在扭转接缝 $i=k-1$ 处取 $(c'_0,d'_0)=(d_0,c_0)$。当 $k\ge 5$ 时，$J_k$ 是循环 $4$-边连通、围长 $\ge 5$ 的斯纳克图。$J_3$ 则含有一个三角形。

<a id="thm-flower"></a>

**定理 4.1（花斯纳克图的偶圈空间完全饱和）**

对每个奇整数 $k\ge 5$，都有

$$
\mathrm{Forb}(J_k) = \mathcal{F}_2(J_k)\cup \mathcal{F}_2(J_k)^{\oplus 3} = Z_1^{\mathrm{even}}(J_k;\mathbb{F}_2)\setminus\{0\}.
$$

由此得到以下两个结论。

**(a)** $`r_{\mathrm{sf}}(J_k) = \dim Z_1(J_k;\mathbb{F}_2) - 1 = 2k = |V(J_k)|/2`$。

**(b)** 对每个闭曲面 $\Sigma$（无论是否可定向）及其上任意有 $F\ge 3$ 个面的胞腔嵌入 $\iota\colon J_k\hookrightarrow\Sigma$，同调像 $\mathcal{H}_{2,\iota}(J_k,\Sigma)$ 都不是无和集。特别地，$J_k$ 的可定向胞腔嵌入只有在面数 $F=2$ 时才可能使 $\mathcal{H}_{2,\iota}(J_k,\Sigma_g)$ 成为无和集。此时达到最大可定向亏格 $\gamma_M(J_k)=k$。

此外，条件 $k\ge 5$ 已经最优。当 $k=3$ 时，$`|\mathrm{Forb}(J_3)| = 54 < 63 = |Z_1^{\mathrm{even}}(J_3;\mathbb{F}_2)\setminus\{0\}|`$。

**证明**

我们分四步证明饱和恒等式。

#### 第一步　建立 $\mathcal{F}_2(J_k)$ 与扭转 $k$-圈的正常 $3$-着色之间的双射

设 $M$ 是 $J_k$ 的任意完美匹配，其中 $k\ge 3$ 且为奇数。在花瓣 $i$ 内，顶点 $a_i$ 与 $`\{b_i,c_i,d_i\}`$ 中的一个顶点匹配，其余两个顶点必须通过 $L_{i-1}\cup L_i$ 中的边匹配。因此，对每个 $i\in\mathbb{Z}_k$ 都有 $`|M\cap L_{i-1}| + |M\cap L_i| = 2`$。若对某个 $i_0$ 有 $`|M\cap L_{i_0}|=0`$，则 $`|M\cap L_i|`$ 沿长度为奇数的 $k$-圈交替取值 $0,2,0,2,\dots$，绕行一周后出现矛盾。同理，$`|M\cap L_{i_0}|=3`$ 也不可能。因此对所有 $i\in\mathbb{Z}_k$ 均有 $`|M\cap L_i|=1`$。

将每个连接边集 $L_i$ 对应的偶重量子空间 $`\{000,011,101,110\}\subset\mathbb{F}_2^3`$ 与克莱因四元群 $`V_4=\{0,1,2,3\}`$ 等同，具体对应为 $1\leftrightarrow 011$、$2\leftrightarrow 101$、$3\leftrightarrow 110$。接缝处的对合 $\tau$ 固定 $0,1$，交换 $2\leftrightarrow 3$。取补 $2$-因子 $F=E(J_k)\setminus M$，它在 $L_i$ 上的限制 $`f_i\in V_4\setminus\{0\}=\{1,2,3\}`$ 正是 $M\cap L_i$ 的逐位取反。对每个花瓣 $i$，来自 $L_{i-1}$ 和 $L_i$ 的两条匹配边在 $`\{b_i,c_i,d_i\}`$ 中的端点必须不同。换言之，对所有 $i\in\mathbb{Z}_k$ 都有 $f_i\neq f'_{i-1}$，其中当 $1\le i\le k-1$ 时取 $f'_{i-1}=f_{i-1}$，在接缝处取 $f'_{k-1}=\tau(f_{k-1})$。

反过来，每种这样的扭转正常 $3$-着色 $`(f_0,\dots,f_{k-1})\in\{1,2,3\}^k`$ 都唯一确定每个花瓣中与 $a_i$ 匹配的辐边，因而与 $\mathcal{F}_2(J_k)$ 中的元素一一对应。令 $A=J_3-I_3$ 为只允许不同颜色之间转移的 $3\times 3$ 矩阵，令 $T$ 为 $\tau$ 在 $`\{1,2,3\}`$ 上诱导的 $3\times 3$ 置换矩阵，就重新得到 $`|\mathcal{F}_2(J_k)|=\mathrm{Tr}(TA^k)=2^k`$（见 Fouquet、Thuillier 和 Vanherpe〔[7](#ref-7)，定理 5〕）。

#### 第二步　将 $Z_1^{\mathrm{even}}(J_k;\mathbb{F}_2)$ 与 $V_4^k$ 等同

删除全部 $3k$ 条连接边，剩下 $k$ 个互不相交的星图 $K_{1,3}$。对任意 $\mathbb{F}_2$-圈 $Z\in Z_1(J_k;\mathbb{F}_2)$，给定 $Z\cap L_{i-1}$ 和 $Z\cap L_i$ 后，顶点 $b_i,c_i,d_i$ 处的奇偶条件唯一确定花瓣 $i$ 的三条辐边中哪些属于该圈。顶点 $a_i$ 处的奇偶条件则要求 $`|Z\cap L_{i-1}|\equiv |Z\cap L_i|\pmod 2`$。因此对所有 $i$，$`|Z\cap L_i|\bmod 2`$ 都取同一个常数 $p\in\mathbb{F}_2$。每个花瓣贡献偶数条辐边（$`\equiv |Z\cap L_{i-1}|+|Z\cap L_i|\equiv 0\pmod 2`$）。由于 $k$ 为奇数，故 $`|Z|\equiv k\cdot p\equiv p\pmod 2`$。于是 $Z\in Z_1^{\mathrm{even}}(J_k;\mathbb{F}_2)$ 当且仅当 $p=0$，从而得到如下 $\mathbb{F}_2$-线性同构

$$
Z_1^{\mathrm{even}}(J_k;\mathbb{F}_2) \xrightarrow{\;\sim\;} V_4^k, \qquad Z \longmapsto (z_0,\dots,z_{k-1}).
$$

#### 第三步　归结为 $27\times 27$ 布尔转移矩阵构成的半群

由前两步，非零偶圈 $`z=(z_0,\dots,z_{k-1})\in V_4^k\setminus\{0\}`$ 属于 $\mathrm{Forb}(J_k)$，当且仅当存在三个允许重复的扭转正常 $3$-着色 $`f^{(1)},f^{(2)},f^{(3)}\in\{1,2,3\}^k`$，使得对每个 $i\in\mathbb{Z}_k$ 都有 $f^{(1)}_i\oplus f^{(2)}_i\oplus f^{(3)}_i = z_i$。

以 $27$ 个有序三元组 $`A=(a_1,a_2,a_3)\in\{1,2,3\}^3`$ 为指标。对每个 $u\in V_4$，按下式定义 $27\times 27$ 布尔矩阵 $M(u)$

$$
M(u)_{A,B} = 1 \iff a_r\neq b_r \text{ 对所有 } r\in\{1,2,3\}\text{ 均成立}\quad\text{且}\quad b_1\oplus b_2\oplus b_3 = u.
$$

令 $T_\tau$ 为 $\tau(a_1,a_2,a_3)=(\tau(a_1),\tau(a_2),\tau(a_3))$ 诱导的 $27\times 27$ 置换矩阵。在布尔矩阵乘法下，$P(z)\mathrel{:=} M(z_0)M(z_1)\cdots M(z_{k-1})$ 的 $(A,\tau(A))$ 元为 $1$，当且仅当存在状态序列 $X_{-1}=A, X_0,\dots,X_{k-1}=\tau(A)$，使相邻状态的每一对对应坐标都不同，并且 $\bigoplus_{r=1}^3 X_{i,r}=z_i$。令 $f^{(r)}_i = X_{i,r}$，则 $f^{(r)}_0\neq X_{-1,r}=\tau(f^{(r)}_{k-1})$。这样就得到了三个合法的 $2$-因子，它们的和为 $z$。因此

$$
z \in \mathrm{Forb}(J_k) \iff \mathrm{Tr}\bigl(M(z_0)M(z_1)\cdots M(z_{k-1})T_\tau\bigr) > 0.
$$

#### 第四步　求有限半群的闭包直至达到不动点

每个奇数 $k\ge 5$ 都可写成 $k=5+2m$（$m\ge 0$）。令 $\mathcal{R}_5$ 为遍历 $4^5=1{,}024$ 个词 $z\in V_4^5$ 所得的全部二元组 $(P(z),\mathbf{1}[z\neq 0])$ 构成的集合，其中恰有 $185$ 个不同的二元组。从 $\mathcal{R}_5$ 出发，用广度优先搜索求关于右乘全部 $16$ 个两步矩阵 $M(u)M(v)$（$u,v\in V_4$）的闭包，并按 $\mathrm{hnz}' = \mathrm{hnz}\vee(u\neq 0)\vee(v\neq 0)$ 更新词是否非零的标志。这样就精确得到有限集合 $\mathcal{R}_{\mathrm{odd}\ge 5}$，其中包含长度为任意奇数 $k\ge 5$ 的词所能产生的全部矩阵与标志的组合。两个随文验证程序的第 5 组计算均在以下计数处终止

$$
|\{(P,\mathrm{True})\in\mathcal{R}_{\mathrm{odd}\ge 5}\}| = 316, \qquad |\{(P,\mathrm{False})\in\mathcal{R}_{\mathrm{odd}\ge 5}\}| = 1,
$$

其中由非零词产生的 $316$ 个矩阵全部满足 $`\mathrm{Tr}(PT_\tau)>0`$，失败数为 $0$。由全零词产生的唯一矩阵的扭迹为零。于是对所有奇数 $k\ge 5$ 都有 $`\mathrm{Forb}(J_k)=Z_1^{\mathrm{even}}(J_k;\mathbb{F}_2)\setminus\{0\}`$。

下面推出 (a) 和 (b)。任何与 $\mathrm{Forb}(J_k)$ 不相交的子空间 $B\subseteq Z_1(J_k;\mathbb{F}_2)$ 都满足 $`B\cap Z_1^{\mathrm{even}}(J_k;\mathbb{F}_2)=\{0\}`$。由于 $Z_1^{\mathrm{even}}$ 在 $Z_1$ 中的余维为 $1$，故 $\dim B\le 1$，从而 $r_{\mathrm{sf}}(J_k)=\dim Z_1 - 1 = 2k$。

在任一有 $F$ 个面的胞腔嵌入 $\iota\colon J_k\hookrightarrow\Sigma$ 中，都有 $\dim B_1(J_k,\Sigma)=F-1$。这是因为全部 $F$ 个面的 $\mathbb{F}_2$-边界之和为 $0$，而对偶图连通，故任意非空真子集的边界之和都不为 $0$。于是 $B_1\cap\mathrm{Forb}(J_k)=\emptyset$ 蕴含 $F-1\le 1$，即 $F\le 2$。若嵌入可定向，Euler 公式 $4k-6k+F = 2-2g$ 表明 $F=2+2(k-g)$ 为偶数，因此 $F\le 2$ 只有在 $g=k$ 且 $F=2$ 时才成立。

为直接验证最大可定向亏格 $\gamma_M(J_k)$ 确为 $k$，取全部 $3k$ 条辐边和连续 $k-1$ 条 $b$-连接边组成一棵生成树。余树由 $c,d$ 顶点上的一个 $2k$-圈及剩余的一条 $b$-连接边组成，恰有一个含奇数条边的分支。每棵余树的边数都是 $2k+1$，故任意生成树都至少留下一个这样的奇分支。由 Xuong 定理〔[19](#ref-19)〕，得到 $\gamma_M(J_k)=(2k+1-1)/2=k$。

注意，$F=2$ 是必要条件。当 $F=2$ 时，同调像无和当且仅当唯一非零的模 $2$ 面边界所含的边数为奇数。该边界可以是若干互不连通的圈的并，只需总长度为奇数。最后，直接遍历 $`V_4^3\setminus\{0\}`$ 可知，$k=3$ 时扭迹为正的非零向量占 $54/63$，$(0,1,1)$ 是未被覆盖的 $9$ 个向量之一。  ◻

<a id="sec-r4"></a>

## 5. 临界值 $r=4$ 处的计数、实例与 Blanuša 图的代数和几何分离

由引理 [2.2](#lem-f2-hyp) 和定理 [3.1](#thm-nogo)，$r=4$ 是循环 $4$-边连通的斯纳克图 $G\not\cong P_{10}$ 可能具有无和商映射 $\phi\colon Z_1(G;\mathbb{F}_2)\to\mathbb{F}_2^4$ 的最小同调维数。在 $\mathrm{GL}(4,\mathbb{F}_2)$ 的作用下，其二因子像必等价于唯一的 $5$ 元非超平面无和集 $S_5$。

### 5.1 禁集密度、点积图族的精确计数与其他 $r_{\mathrm{sf}}=4$ 的实例

我们要计算满足 $\phi(\mathcal{F}_2(G))\subseteq S_5$ 的映射在二因子张成空间内有多少个不同的余维 $4$ 的核 $K\le \mathrm{span}_{\mathbb{F}_2}(\mathcal{F}_2(G))$。若 $G$ 在 $\mathcal{F}_2(G)$ 中有一个 $5$ 项零和 $F_1\oplus\dots\oplus F_5=\emptyset$，则像 $\phi(F_1),\dots,\phi(F_5)\in S_5$ 必须两两不同。这是因为任意一对重复元素都会相消，在 $S_5$ 中留下一个 $3$ 项零和，与无和性矛盾。我们已验证，枚举范围内每张循环 $4$-边连通的斯纳克图 $G\not\cong P_{10}$ 都有这样的五项零和。$S_5$ 在 $\mathrm{GL}(4,\mathbb{F}_2)$ 中的稳定子对其五个不同元素的全部有序排列作正则作用。因此，固定 $(\phi(F_1),\dots,\phi(F_4))=(e_1,e_2,e_3,e_4)$ 后，合乎条件的线性延拓与不同的余维为 $4$ 的核 $K\le\mathrm{span}(\mathcal{F}_2(G))$ 形成 $1$ 对 $1$ 的对应。

表 [1](#tab-named) 和表 [2](#tab-dots) 列出两个随文程序的第 2、3 组共同验证的精确计数。表 [2](#tab-dots) 采用回溯法精确判定图同构并据此去重。

<a id="tab-named"></a>

**表 1**　若干有专名的立方图及 House of Graphs 的 $20$ 阶实例。各列给出超平面障碍（$r_{\mathrm{sf}}=1$）、奇数项零和的最短长度 $k_{\min}^{\mathrm{odd}}$、禁集在 $`Z_1^{\mathrm{even}}\setminus\{0\}`$ 中的覆盖率，以及 $r=4$ 时核的精确数目。

| 图 $G$ | $\lvert V\rvert$ | $\lvert \mathcal{F}_2(G)\rvert$ | $r_{\mathrm{sf}}=1$? | $k_{\min}^{\mathrm{odd}}$ | $\lvert \mathrm{Forb}(G)\rvert/(2^{\dim Z_1-1}-1)$ | $r=4$ 的核数 |
|:---|---:|---:|---:|---:|---:|---:|
| Petersen $P_{10}$ | 10 | 6 | 是 | $\infty$ | $16/31$ (51.61%) | — |
| $P_{10}\oplus_2 P_{10}$ ($\lambda_c=2$) | 20 | 20 | 是 | $\infty$ | — | — |
| Blanuša 1 ($\lvert \mathrm{Aut}\rvert=8$) | 18 | 20 | 否 | 5 | $452/511$ (88.45%) | **2** |
| Blanuša 2 ($\lvert \mathrm{Aut}\rvert=4$) | 18 | 19 | 否 | 5 | $443/511$ (86.69%) | 0 |
| HoG $n=20$ 实例 | 20 | 26 | 否 | 5 | — | **1** |
| 花斯纳克图 $J_5$ | 20 | 32 | 否 | 5 | $1{,}023/1{,}023$ (100.00%) | 0 |
| Loupekine $L_1$ | 22 | 36 | 否 | 5 | $1{,}935/2{,}047$ (94.53%) | 0 |
| Loupekine $L_2$ | 22 | 36 | 否 | 5 | $1{,}977/2{,}047$ (96.58%) | 0 |
| Goldberg $G_3$ (围长 $3$) | 24 | 52 | 否 | 5 | — | 0 |
| 花斯纳克图 $J_7$ | 28 | 128 | 否 | 5 | $16{,}383/16{,}383$ (100.00%) | 0 |

<a id="tab-dots"></a>

**表 2**　Isaacs 点积图族按图同构精确去重后，$r=4$ 时产生非超平面无和像的核的计数。$B_1,B_2$ 分别表示 Blanuša 1 和 Blanuša 2。六个较大的图族共包含 $245$ 个条目，跨族去重后得到 $185$ 张两两不同构的斯纳克图，无一满足 $r_{\mathrm{sf}}=4$。

| 点积图族 | 阶数 $\lvert V\rvert$ | 互不同构的斯纳克图数 | $r_{\mathrm{sf}}=4$ 的斯纳克图数 |
|:---|---:|---:|---:|
| $P_{10}\cdot P_{10}$ | 18 | 2 | **1** (Blanuša 1) |
| $B_1\cdot P_{10}$ | 26 | 45 | 0 |
| $B_2\cdot P_{10}$ | 26 | 71 | 0 |
| $P_{10}\cdot B_1$ | 26 | 21 | 0 |
| $P_{10}\cdot B_2$ | 26 | 32 | 0 |
| $J_5\cdot P_{10}$ | 28 | 28 | 0 |
| $L_1\cdot P_{10}$ | 30 | 48 | 0 |
| 六个较大图族的并集 | 26–30 | 185 | 0 |

表 [2](#tab-dots) 中阶数满足 $26\le n\le 30$ 的 $185$ 张不同的点积斯纳克图都未达到 $r_{\mathrm{sf}}=4$。不过，满足 $r_{\mathrm{sf}}=4$ 的非平凡斯纳克图还有 Blanuša 1 以外的例子。House of Graphs 斯纳克图目录〔[3](#ref-3)〕中有一张 $20$ 阶、循环 $4$-边连通且围长为 $5$ 的斯纳克图，其 graph6 编码为

```text
S?hW@eOGG??B_?O@g???C?a???wC@??Oc
```

这张图有 $26$ 个二因子，在 $\mathrm{span}(\mathcal{F}_2)$ 中恰有一个余维为 $4$ 的可行核。两个随文程序的第 2 组都验证了这一点。将 $30$ 条边按 graph6 顺序从 $0$ 开始编号，四个边奇偶掩码 `0x10220000`、`0x20010200`、`0x14a00000`、`0x11830200` 将全部 $26$ 个二因子映满 $`\{1,2,4,8,15\}`$。

该图在 $\Sigma_2$ 上有普通胞腔嵌入。事实上，目录中的六张 $20$ 阶斯纳克图的可定向亏格都是 $2$，见 Orbanić 等〔[18](#ref-18)，定理 2〕。若要在 $\Sigma_2$ 或 $N_4$（$\beta_1=4$）上实现同调像无和的胞腔嵌入，则需有 $F=8$ 个互不相同且非零的面边界，并且它们须同时落在唯一的余维 $4$ 的核沿奇圈方向所得的 $16$ 个扩张之一。遍历这 $16$ 个扩张后，取每个扩张中最小的 $8$ 个非零边界支撑大小之和，再对所有扩张取最小值，结果为 $`63 > 60 = 2|E|`$。这就排除了 $\beta_1=4$ 时的无和胞腔嵌入。

审稿期间，对 House of Graphs 目录独立检索至 $n=26$，又找到两张满足 $r_{\mathrm{sf}}=4$ 的斯纳克图。$n=22$ 时的第 $7$ 号图有 $36$ 个二因子，最小支撑总和为 $`72>66`$。$n=26$ 时的第 $161$ 号图有 $56$ 个二因子，最小支撑总和为 $`83>78`$。由同样的面长界可排除这两张图在 $\beta_1=4$ 时的无和胞腔嵌入。

### 5.2 两张 Blanuša 斯纳克图上的代数与几何差距

Blanuša 1 和 Blanuša 2〔[2](#ref-2)〕是仅有的两张 $18$ 阶非平凡斯纳克图。沿用 Orbanić、Pisanski、Randić 和 Servatius〔[18](#ref-18)〕的命名，$B_1$ 为 Blanuša 双图（Blanuša double），满足 $`|\mathrm{Aut}|=8`$，有 $20$ 个二因子。$B_2$ 为 Blanuša 斯纳克图（Blanuša snark），满足 $`|\mathrm{Aut}|=4`$，有 $19$ 个二因子。尽管 $B_1$ 达到代数最小值 $r_{\mathrm{sf}}=4$，并且在 $\Sigma_2$ 和 $N_4$ 上都有普通胞腔嵌入，但它在 $r=4$ 时的两个核都无法由 $\Sigma_2$ 或 $N_4$ 上的无和胞腔嵌入实现。

<a id="thm-blanusa"></a>

**定理 5.1（Blanuša 图的代数与几何分离）**

分别用 $B_1$（$`|\mathrm{Aut}|=8`$，$`|\mathcal{F}_2|=20`$）和 $B_2$（$`|\mathrm{Aut}|=4`$，$`|\mathcal{F}_2|=19`$）表示第一张和第二张 Blanuša 斯纳克图。

**(a)** $r_{\mathrm{sf}}(B_1)=4$，且在 $\mathrm{span}(\mathcal{F}_2(B_1))$ 中恰有 $2$ 个不同的余维为 $4$ 的核。另一方面，$r_{\mathrm{sf}}(B_2)=5$，且在 $\mathrm{span}(\mathcal{F}_2(B_2))$ 中有 $4$ 个余维为 $5$ 的最优核。更具体地，在 $9$ 维空间 $\mathrm{span}(\mathcal{F}_2(G))$ 中，依次取维数 $d=0,1,\dots,6$，与 $\mathrm{Forb}(G)$ 不相交的子空间数目在 $B_1$ 上为 $(1,59,289,296,61,2,0)$，在 $B_2$ 上为 $(1,68,201,65,4,0,0)$。

**(b)** 在双环面 $\Sigma_2$ 或不可定向曲面 $N_4$ 上（$\beta_1=4$），$B_1$ 和 $B_2$ 都不存在使 $\mathcal{H}_{2,\iota}(G,\Sigma)$ 成为无和集的胞腔嵌入。

**(c)** 将整体定向反转的情形视为相同，遍历全部 $2^{17}=131{,}072$ 个可定向旋转系统后，按亏格 $g$ 分类的无和可定向嵌入的精确数目见表 [3](#tab-blanusa-orient)。特别地，使 $\mathcal{H}_{2,\iota}(G,\Sigma_g)$ 成为无和集的最小可定向亏格，对 $B_1$ 为 $g=3$，共有 $24$ 个旋转系统，分成五个 $\mathrm{Aut}(B_1)$-轨道，大小分别为 $4,4,4,4,8$。对 $B_2$ 则为 $g=4$，共有 $11{,}506$ 个旋转系统。

<a id="tab-blanusa-orient"></a>

**表 3**　对 Blanuša 1 和 Blanuša 2 的无和可定向嵌入作穷举计数。将整体定向反转的情形视为相同后，每张图共有 $2^{17}=131{,}072$ 个旋转系统。

| 亏格 $g$ | $\beta_1(\Sigma_g;\mathbb{F}_2)$ | 面数 $F$ | Blanuša 1 (无和 / 总数) | Blanuša 2 (无和 / 总数) |
|:---|---:|---:|---:|---:|
| 1 | 2 | 9 | $0 / 0$ | $0 / 4$ |
| 2 | 4 | 7 | $0 / 432$ | $0 / 588$ |
| 3 | 6 | 5 | $\mathbf{24} / 17{,}296$ | $0 / 18{,}608$ |
| 4 | 8 | 3 | $9{,}872 / 85{,}696$ | $\mathbf{11{,}506} / 85{,}760$ |
| 5 | 10 | 1 | $27{,}648 / 27{,}648$ | $26{,}112 / 26{,}112$ |

**证明**

(a) 和 (c) 由精确枚举得到，对应两个验证程序的第 3、4 组。用规范的简化行阶梯形矩阵回溯枚举 $9$ 维张成空间 $\mathrm{span}(\mathcal{F}_2(G))$ 中所有与 $\mathrm{Forb}$ 不相交的子空间，得到 $B_1$ 的最大核维数为 $5$（$r_{\mathrm{sf}}(B_1)=9-5=4$），$B_2$ 的最大核维数为 $4$（$r_{\mathrm{sf}}(B_2)=9-4=5$）。

对 (c)，分别追踪 $B_1$ 和 $B_2$ 的全部 $2^{17}$ 个旋转系统的面边界，计算它们在 $\mathbb{F}_2$ 上张成的空间 $B_1(G,\Sigma_g)\subseteq Z_1(G;\mathbb{F}_2)$，并检验 $B_1(G,\Sigma_g)\cap\mathrm{Forb}(G)=\emptyset$。让 $B_1$ 的 $8$ 个自同构逐一作用于亏格为 $3$ 且满足条件的 $24$ 个旋转系统，将整体定向反转视为相同，得到五个轨道，大小为 $4,4,4,4,8$。其中四个轨道的稳定子阶数为 $2$。

对 (b)，由 $r_{\mathrm{sf}}(B_2)=5$ 可直接排除 $B_2$。设 $B_1$（$`|V|=18`$，$`|E|=27`$，$\dim Z_1=10$）在满足 $\beta_1(\Sigma;\mathbb{F}_2)=4$ 的闭曲面 $\Sigma$ 上有胞腔嵌入 $\iota\colon B_1\hookrightarrow\Sigma$，且同调像 $\mathcal{H}_{2,\iota}(B_1,\Sigma)$ 是无和集。此时 $\Sigma\cong\Sigma_2$ 或 $N_4$。由 Euler 公式，$18-27+F=2-4=-2$，所以面数为 $F=7$。记各面的边界游走为 $W_1,\dots,W_7$，对应的 $\mathbb{F}_2$-圈为 $c_1,\dots,c_7\in Z_1(B_1;\mathbb{F}_2)$。它们必须同时满足以下三条条件。

1. $B_1(B_1,\Sigma) = \mathrm{span}_{\mathbb{F}_2}(c_1,\dots,c_7)$ 的维数为 $\dim Z_1 - 4 = 6$，并且 $c_1\oplus\dots\oplus c_7 = 0$。因此，从 $`\{c_1,\dots,c_7\}`$ 中任取 $6$ 个圈都线性无关，故全部 $7$ 个圈两两不同且都非零。

2. 因为 $\mathcal{H}_{2,\iota}(B_1,\Sigma)$ 是无和集，$B_1(B_1,\Sigma)\cap\mathrm{span}(\mathcal{F}_2(B_1))$ 必须等于 (a) 中 $2$ 个余维为 $4$ 的核 $K_1,K_2$ 之一。固定一个奇圈 $c_{\mathrm{odd}}\in Z_1\setminus\mathrm{span}(\mathcal{F}_2(B_1))$，每个 $K_j$ 恰有 $16$ 种方式可以扩张为满足 $B\cap\mathrm{span}(\mathcal{F}_2(B_1))=K_j$ 的 $6$ 维子空间 $B\subset Z_1$，共得到 $32$ 个候选子空间。

3. 把 $7$ 条面边界游走 $W_1,\dots,W_7$ 合在一起，每条边 $e\in E(B_1)$ 恰好被遍历两次。若 $e\in c_i$，则游走 $W_i$ 经过 $e$ 奇数次，因而至少经过一次。于是每条边至多属于 $c_1,\dots,c_7$ 中的两个圈。再由 $c_1\oplus\dots\oplus c_7=0$ 可知，实际出现次数只能是 $0$ 或 $2$。此外，每条游走 $W_i$ 的长度都满足 $`|W_i|\ge |c_i|`$，且当 $c_i$ 不连通时有 $`|W_i|\ge |c_i|+2`$。因此 $`\sum_{i=1}^7 \ell_{\min}(c_i) \le \sum_{i=1}^7 |W_i| = 2|E| = 54`$。

对全部 $32$ 个候选 $6$ 维子空间作穷举回溯（两个验证程序的第 4 组），没有找到任何满足条件 (1) 至 (3) 的 $7$ 元组 $(c_1,\dots,c_7)$。因此，$B_1$ 在 $\Sigma_2$ 或 $N_4$ 上都不存在无和胞腔嵌入。  ◻

## 6. 讨论与开放问题

以上结果表明，在 $\mathbb{R}P^2$ 上用两行同调论证排除 $P_{10}$ 的 $3$-边着色，是低亏格下由 Lovász 匹配格刚性所决定的孤立现象。对花斯纳克图这样具有特定结构的无穷图族，三项和构成的禁集覆盖偶圈空间中所有非零元素。下面提出三个开放问题。

1. **当 $\beta_1=4$ 时，是否存在具有无和胞腔嵌入的非 Petersen 斯纳克图？** Petersen 图 $P_{10}$ 本身在可定向亏格 $2$ 时，无和旋转系统占 $120/332$（随文程序第 4 组已验证）。是否存在一张循环 $4$-边连通的斯纳克图 $G\not\cong P_{10}$，在 $\Sigma_2$ 或 $N_4$（$\beta_1=4$）上具有胞腔嵌入 $\iota\colon G\hookrightarrow\Sigma$，使 $\mathcal{H}_{2,\iota}(G,\Sigma)$ 成为无和集？Blanuša 1（$n=18$）和 House of Graphs 中的 $20$ 阶实例在代数上都达到了 $r_{\mathrm{sf}}=4$，但在 $\beta_1=4$ 时都不存在无和胞腔嵌入。

2. **一般斯纳克图族中 $r_{\mathrm{sf}}(G)$ 的渐近行为。** 对每个循环 $4$-边连通斯纳克图的无穷族，例如 Loupekine 斯纳克图、Goldberg 斯纳克图或由 $P_{10}$ 反复作 Isaacs 点积得到的图族，是否都有 $r_{\mathrm{sf}}(G)\to\infty$？是否存在某个无穷族使 $r_{\mathrm{sf}}(G)$ 有界？

3. **环面上超出 $\mathbb{F}_2$-同调无和性的障碍。** 对环面斯纳克图 $G\hookrightarrow T^2$（分类见〔[11](#ref-11)〕），定理 [3.1](#thm-nogo)(b) 表明，只要 $G\not\cong P_{10}$，$\mathcal{H}_{2,\iota}(G,T^2)$ 就不可能是无和集。将 $\mathcal{H}_{2,\iota}(G,T^2)$ 与可定向曲面上的辛交配对 $\omega([F_1],[F_2])$ 及相对着色签名结合起来，或许能得到更精细的低亏格障碍。

## 计算复现

两个无需外部依赖的程序分别独立验证了表 [1](#tab-named) 至表 [3](#tab-blanusa-orient) 的所有计算结果、House of Graphs 的 $20$ 阶实例、Petersen 图亏格为 $2$ 时的计数、与 $\mathrm{Forb}$ 不相交的子空间的枚举、Blanuša 图的完整旋转系统谱及 $\mathrm{Aut}(B_1)$ 轨道分解、$N_4$ 上无和嵌入的不可实现性，以及定理 [4.1](#thm-flower) 中基于 $316$ 个矩阵的布尔矩阵半群不动点证明。最后一项还包括检验全零词的扭迹为零，以及在 $k=3$ 时检验 $(0,1,1)$。

两个程序分别是 Python 3 脚本 [`verify_homological_snarks.py`](verify_homological_snarks.py) 和 C++17 程序 [`homological_snark_engine.cpp`](homological_snark_engine.cpp)。在 x86_64 Linux 上以 `g++ -O3 -std=c++17 -Wall -Wextra -Werror` 编译后，C++17 程序运行全部五组验证用时 $`1.9\,`$ 秒。在 arm64 上用 Apple Clang 编译，耗时 $1.8$ 至 $`2.4\,`$ 秒。CPython 运行全部五组验证用时 $`\approx 46\,`$ 秒。

## 参考文献

<a id="ref-1"></a>

**[1]** A. Abdi and O. Silina, *Integral bases, perfect matchings, and the Petersen graph*, [arXiv:2508.15602](https://arxiv.org/abs/2508.15602) (2025; revised 2026).

<a id="ref-2"></a>

**[2]** D. Blanuša, *Problem četiriju boja*, Glasnik Mat.-Fiz. Astr. **1** (1946), 31–42.

<a id="ref-3"></a>

**[3]** G. Brinkmann, J. Goedgebeur, J. Hägglund, and K. Markström, *Generation and properties of snarks*, J. Combin. Theory Ser. B **103** (2013), no. 4, 468–488, [arXiv:1206.6690](https://arxiv.org/abs/1206.6690).

<a id="ref-4"></a>

**[4]** M. H. de Carvalho and C. H. C. Little, *Vector spaces and the Petersen graph*, Electron. J. Combin. **15** (2008), no. 1, #R9, [doi:10.37236/733](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v15i1r9).

<a id="ref-5"></a>

**[5]** M. H. de Carvalho, C. L. Lucchesi, and U. S. R. Murty, *Optimal ear decompositions of matching covered graphs and bases for the matching lattice*, J. Combin. Theory Ser. B **85** (2002), no. 1, 59–93, [doi:10.1006/jctb.2001.2090](https://doi.org/10.1006/jctb.2001.2090).

<a id="ref-6"></a>

**[6]** W. E. Clark and J. Pedersen, *Sum-free sets in vector spaces over $\mathrm{GF}(2)$*, J. Combin. Theory Ser. A **61** (1992), no. 2, 222–229, [doi:10.1016/0097-3165(92)90019-Q](https://doi.org/10.1016/0097-3165(92)90019-Q).

<a id="ref-7"></a>

**[7]** J.-L. Fouquet, H. Thuillier, and J.-M. Vanherpe, *On a family of cubic graphs containing the flower snarks*, [arXiv:1003.5459](https://arxiv.org/abs/1003.5459) (2010).

<a id="ref-8"></a>

**[8]** J.-L. Fouquet and J.-M. Vanherpe, *On the perfect matching index of bridgeless cubic graphs*, [arXiv:0904.1296](https://arxiv.org/abs/0904.1296) (2009).

<a id="ref-9"></a>

**[9]** J. Geelen and P. Nelson, *The critical number of dense triangle-free binary matroids*, [arXiv:1406.2588](https://arxiv.org/abs/1406.2588) (2014; revised 2016).

<a id="ref-10"></a>

**[10]** Y. Inoue, K. Kawarabayashi, A. Miyashita, B. Mohar, and T. Sonobe, *Three-edge-coloring projective planar cubic graphs: A generalization of the Four Color Theorem*, Proc. 65th IEEE FOCS (2024), [arXiv:2405.16586](https://arxiv.org/abs/2405.16586).

<a id="ref-11"></a>

**[11]** Y. Inoue, K. Kawarabayashi, A. Miyashita, B. Mohar, and T. Sonobe, *Three-edge-coloring (Tait coloring) cubic graphs on the torus: A proof of Grünbaum's conjecture*, [arXiv:2505.07002](https://arxiv.org/abs/2505.07002) (2025).

<a id="ref-12"></a>

**[12]** R. Isaacs, *Infinite families of nontrivial trivalent graphs which are not Tait colorable*, Amer. Math. Monthly **82** (1975), no. 3, 221–239.

<a id="ref-13"></a>

**[13]** A. Kidner, E. Steffen, and W. Yu, *Edge-coloring $4$- and $5$-regular projective planar graphs with no Petersen-minor*, [arXiv:2512.14285](https://arxiv.org/abs/2512.14285) (2025).

<a id="ref-14"></a>

**[14]** N. Kothari, M. H. de Carvalho, C. L. Lucchesi, and C. H. C. Little, *On essentially $4$-edge-connected cubic bricks*, Electron. J. Combin. **27** (2020), no. 1, #P1.22, [arXiv:1803.08713](https://arxiv.org/pdf/1803.08713).

<a id="ref-15"></a>

**[15]** V. F. Lev, *Sum-free sets in $\mathbb{Z}_5^n$*, [arXiv:2301.06750](https://arxiv.org/abs/2301.06750) (2023).

<a id="ref-16"></a>

**[16]** L. Lovász, *Matching structure and the matching lattice*, J. Combin. Theory Ser. B **43** (1987), no. 2, 187–222, [doi:10.1016/0095-8956(87)90021-9](https://doi.org/10.1016/0095-8956(87)90021-9).

<a id="ref-17"></a>

**[17]** C. L. Lucchesi and M. H. Carvalho, *Bases for the matching lattice of matching covered graphs*, Resenhas IME-USP **2** (1995), no. 2, 219–227, [IME-USP Resenhas].

<a id="ref-18"></a>

**[18]** A. Orbanić, T. Pisanski, M. Randić, and B. Servatius, *Blanuša double*, Math. Commun. **9** (2004), no. 1, 91–103.

<a id="ref-19"></a>

**[19]** N. H. Xuong, *How to determine the maximum genus of a graph*, J. Combin. Theory Ser. B **26** (1979), no. 2, 217–225, [doi:10.1016/0095-8956(79)90058-3](https://doi.org/10.1016/0095-8956(79)90058-3).
