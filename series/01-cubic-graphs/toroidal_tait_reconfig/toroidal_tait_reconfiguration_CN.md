# 环面富勒烯上泰特着色重构的无界分叉复杂度

Gemini 4 Neon, GPT 6.2 Astra and Igniz

2026 年 12 月 3 日

[English](toroidal_tait_reconfiguration.md) · [交互导读](interactive_guide_toroidal_tait_reconfiguration_CN.html) · [PDF](toroidal_tait_reconfiguration.pdf)

## 摘要

给定立方图的两种泰特着色，如果某个顶点关联的三条边都改变了颜色，就称该顶点为分叉顶点。我们研究全由六边形面组成的环面图 $T(a,b)$ 上，从方向着色的 Kempe 类逃逸所需的最少分叉数 $\beta$。这里 $a>b\ge1$ 互素，顶点数为 $n=2(a^2+ab+b^2)$。圆盘构造与环面覆盖给出的整系数周期恒等式共同导出

$$
\frac{1}{792}\min\!\left(b^2,\frac{a}{b}\right)
\;\le\;\beta\big(c_{\mathrm{lat}};T(a,b)\big)\;\le\;6b^2.
$$

沿着 $a=b^3+1$，逃逸代价为 $\Theta(n^{1/3})$，连通所有着色的阈值为 $\Omega(n^{1/3})$。只要 $b\to\infty$，且 $a/b$ 趋于大于一的无理数，逃逸代价也趋于无穷。恰好在 $a=b+1$ 时，两个分叉顶点便足以逃逸。在任意闭可定向曲面上，两种着色的相对符号由其双色圈的模二交数之差给出。我们枚举了顶点数不超过 26 的全部 104 组简单环面图参数，并对 $T(a,b)$ 族中的 35 个实例求得精确逃逸代价，其中 $T(13,2)$ 和 $T(15,2)$ 的代价均为十。

## 1. 引言

设 $G=(V,E)$ 为无桥立方图。$G$ 的*泰特着色*是一个正常 $3$-边着色 $c:E \to V_4 \setminus \{0\}$，其中 $V_4 = \{0,1,2,3\} \cong \mathbb{F}_2^2$，群加法 $\oplus$ 是按位异或。任意两个泰特着色之差 $\Delta = c_1 \oplus c_2 : E \to V_4$ 是一个 $V_4$-闭链，其支撑 $\mathrm{supp}(\Delta)$ 中的顶点只有 $2$ 和 $3$ 两种度数。记 $\mathrm{supp}(c_1\oplus c_2)$ 中度为 $3$ 的分叉顶点数为 $n_3(c_1,c_2)$，此数恒为偶数。

当 $n_3=0$ 时，一次变换由若干次沿互不相交的 $2$ 色圈进行的 Kempe 交换组成。这些交换把泰特着色空间 $\mathcal{T}(G)$ 划分为 Kempe 等价类。定义*分叉连通阈值* $\beta_{\mathrm{conn}}(G)$ 为满足下述条件的最小偶数 $k\ge 0$：以 $\mathcal{T}(G)$ 为顶点集，每当 $n_3(c_1,c_2)\le k$ 就连接 $c_1,c_2$，所得重构图连通。若着色 $c\in\mathcal{T}(G)$ 的 Kempe 类只含 $S_3$ 的全局颜色置换给出的 $6$ 个着色（忽略颜色命名即为孤立的单元类），则其最小逃逸阈值

$$
\beta(c;G) \;:=\; \min\big\{\, n_3(c,c') : c'\in\mathcal{T}(G) \text{ 不 Kempe 等价于 } c \,\big\}
$$

给出连通阈值的下界 $\beta(c;G) \le \beta_{\mathrm{conn}}(G)$。

#### 背景与已有工作

在球面上，belcastro 和 Haas [\[6\]](#ref-6) 证明，每个 $2$-边连通的平面二部立方图，其全部泰特着色构成一个 Kempe 类。因此这些图均满足 $\beta_{\mathrm{conn}}(G)=0$，平面 $(4,6)$-富勒烯亦然。Esperet 等人 [\[10, 推论 4.4\]](#ref-10) 给出了处处非零 $V_4$-流的相应结论。对于非二部平面立方图，配套论文 [\[11\]](#ref-11) 证明了 Vigneron–$\Theta$ 奇偶恒等式和截断公式 $\beta_{\mathrm{conn}}(\mathrm{Trunc}\,G)=3\beta_{\mathrm{conn}}(G)$。截断构造给出一个含三角形且满足 $\beta_{\mathrm{conn}}=3|V|/14$ 的无限图族。对于平面 $(5,6)$-富勒烯，配套论文猜想 $\beta_{\mathrm{conn}}\le6$。在该文枚举的从 $C_{20}$ 到 $C_{50}$ 的 $812$ 个异构体以及从 $C_{60}$ 到 $C_{80}$ 的 $18$ 个孤立五边形异构体中，图 $C_{28}(T_d)$ 达到了阈值六。

对于环面上的周期性笼目晶格和蜂窝晶格，Mohar 和 Salas [\[5\]](#ref-5)、Cépas [\[7\]](#ref-7) 以及 Cépas 和 Akhmetiev [\[8\]](#ref-8) 已经证明了 Kempe 动力学的非遍历性。非平面立方图的例子还可参见 belcastro 和 Haas [\[6\]](#ref-6)。具体而言，Cépas 和 Akhmetiev [\[8, 第 4.1 节, 式 (33)–(36)\]](#ref-8) 证明，在周期性蜂窝晶格上，若 $(a_x,a_y)$、$(b_x,b_y)$ 是两个双色圈族的绕数向量，则 Kempe 变换保持 $(a_x b_y - a_y b_x)\bmod 2$。Cépas [\[7, 第 VI 节, 图 7\]](#ref-7) 还给出了跨越奇偶扇区的分叉变换。对一般立方图，Ozeki [\[9, 命题 9\]](#ref-9) 记载了相对着色符号 $\prod_v \mathrm{sgn}(\pi_v)$ 的 Kempe 不变性，并将早期观察归功于 Ellingham 和 Goddyn。随着环面图增大，逃逸究竟需要多少个分叉顶点，仍是一个定量问题。

#### 主要结果

我们对一族围长为六的二部环面图给出上下界，量化从方向着色所属 Kempe 类逃逸的代价。

1. **曲面着色符号与小环面图枚举。** 在任意闭可定向曲面上，两种着色之间 $I(c)=\omega([Z_1],[Z_2])$ 的变化决定其相对符号。我们对满足 $6\le n\le26$ 的全部 $104$ 组简单环面图参数 $H(m,k,\mathrm{tw})$ 计算了该不变量（第 [2](#sec-symplectic) 节）。

2. **冻结性与圆盘构造。** 交替圈论证表明，$c_{\mathrm{lat}}$ 在 $\mathbb{H}$ 上冻结。利用六角范数，可以证明半径为 $b$ 的 circumcoronene 型六角盘嵌入环面，并且各返回路径互不相交。由此得到 $\beta(c_{\mathrm{lat}};T(a,b))\le6b^2$（第 [3](#sec-freezing) 节）。

3. **刚性与双分叉逃逸。** 正则邻域的欧拉示性数表明，每次逃逸的分叉图都是环面上的连通六边形地图。当且仅当 $a=b+1$ 时，两个分叉就足够（第 [4](#sec-rigidity) 节）。

4. **分叉数的增长。** 一个 $m$ 层覆盖给出整系数周期恒等式 $\mathbf{W}\mathbf{A}=m(\mathbf{M}+\mathbf{E})$。我们由此证明摘要中的下界，确定沿 $a=b^3+1$ 的精确增长阶，并证明当 $b\to\infty$ 且极限斜率 $a/b\to\rho>1$ 为无理数时，逃逸代价发散（第 [5](#sec-main) 节）。

<a id="sec-symplectic"></a>

## 2. 环面富勒烯与辛 Kempe 不变量

*环面富勒烯*是环面 $T^2$ 上的 $3$-正则胞腔地图，其面全为六边形，称为 $(6,3)$-地图。每个环面 $(6,3)$-地图都是二部图，并可表示为无限六角晶格 $\mathbb{H}$ 模二维平移格 $\Lambda\subset\mathbb{Z}^2$ 的商 $\mathbb{H}/\Lambda$ [\[3\]](#ref-3)、[\[4\]](#ref-4)。在砖墙坐标中，参数族 $H(m,k,\mathrm{tw})$ 有 $n=2mk$ 个顶点，分作 $m$ 行，每行有 $k$ 个晶胞 $(A(r,c), B(r,c))$。边按方向分为三类：方向 $1$ 的 $A(r,c)\text{--}B(r,c)$，方向 $2$ 的 $B(r,c)\text{--}A(r,(c+1)\bmod k)$，以及方向 $3$ 的 $A(r,c)\text{--}B(r+1,c)$（当 $r<m-1$ 时）与跨边界的扭接边 $A(m-1,c)\text{--}B(0,(c+\mathrm{tw})\bmod k)$。

对任意互素整数 $a > b \ge 1$，令 $k = a^2 + ab + b^2$。此时 $k$ 自动为奇数。*等边手性环面富勒烯* $T(a,b)$ 是具有 $C_3$ 对称性的商图 $\mathbb{H}/\Lambda_{a,b}$，其周期矩阵以周期向量为列，

$$
\mathbf{W} \;=\; \begin{pmatrix} a & b \\ -b & a+b \end{pmatrix}, \qquad \det\mathbf{W} = a^2+ab+b^2 = k.
$$

由于 $\gcd(a,b)=1$，商群 $\mathbb{Z}^2/\Lambda_{a,b} \cong \mathbb{Z}/k\mathbb{Z}$ 为循环群，且 $T(a,b) \cong H(1,k,\mathrm{tw})$，其中 $\mathrm{tw} \equiv a b^{-1}\pmod k$，顶点数为 $n=2k$。一般环面 $(6,3)$-地图可以含 $4$-圈，例如 $H(1,3,1)=K_{3,3}$。但当 $a>b\ge 1$ 时，$T(a,b)$ 的围长均为 $6$。事实上，在第 [3](#sec-freezing) 节引入的六角范数 $h(x,y):=\max(|x|,|y|,|x-y|)$ 下，$\Lambda_{a,b}$ 的每个非零周期均满足 $h \ge a+b \ge 3$，而 $\mathbb{H}$ 中一条含 $4$ 条边的途径对 $A$ 型顶点产生的位移，其 $h$ 范数至多为 $2$。

<a id="lem-singleton"></a>

**引理 2.1（典范着色的单元类性质）**

对任意互素整数 $a > b \ge 1$，$T(a,b)$ 的典范 $3$ 方向晶格着色 $c_{\mathrm{lat}}$ 构成一个孤立的 Kempe 单元类，含 $6$ 个带标号着色。保持 $c_{\mathrm{lat}}$ 的图自同构群在 $V(T(a,b))$ 上可迁地作用。

*证明。*

在 $H(1,k,\mathrm{tw})$ 中，$c_{\mathrm{lat}}$ 的三个双色 $2$-因子分别以 $+1$、$-\mathrm{tw}$ 和 $\mathrm{tw}+1\pmod k$ 为步长。由 $\mathrm{tw}\equiv ab^{-1}\pmod k$ 和 $\gcd(a,b)=1$ 得 $\gcd(\mathrm{tw},k)=\gcd(a,b^2)=1$ 及 $\gcd(\mathrm{tw}+1,k)=\gcd(a+b,b^2)=1$。因此每个双色 $2$-因子都是单个哈密顿圈，每次 Kempe 交换都是两种颜色的全局对换，$c_{\mathrm{lat}}$ 的 Kempe 类仅由其 $6$ 个颜色置换组成。循环平移 $A(c)\mapsto A(c+s), B(c)\mapsto B(c+s)$ 和对合 $A(c)\leftrightarrow B(-c)$ 保持三个边方向，并在全部 $2k$ 个顶点上可迁地作用。

$\square$

### 2.1. 可定向曲面的辛不变量与着色符号

设有限立方图 $G$ 嵌入闭可定向曲面 $\Sigma_g$。任意泰特着色 $c:E\to\{1,2,3\}$ 定义三个双色 $2$-因子 $Z_1=c^{-1}(\{1,3\})$、$Z_2=c^{-1}(\{2,3\})$、$Z_3=c^{-1}(\{1,2\})$，它们在 $H_1(\Sigma_g;\mathbb{F}_2)$ 中满足 $[Z_1]+[Z_2]+[Z_3]=0$。以 $\omega:H_1(\Sigma_g;\mathbb{F}_2)\times H_1(\Sigma_g;\mathbb{F}_2)\to\mathbb{F}_2$ 表示模 $2$ 代数交配对。

<a id="thm-symplectic"></a>

**定理 2.2（可定向曲面上的辛交奇偶性与着色符号）**

对嵌入闭可定向曲面 $\Sigma_g$ 的任意有限立方图 $G$ 及其任意泰特着色 $c=(Z_1,Z_2,Z_3)$，交配对

$$
I(c) \;:=\; \omega([Z_1],[Z_2]) \in \mathbb{F}_2
$$

关于 $\{Z_1,Z_2,Z_3\}$ 对称，并在每次单圈 Kempe 交换下保持不变。此外，固定 $\Sigma_g$ 的定向，用 $\epsilon_c(v)\in\{0,1\}$ 记录 $v$ 周围三种颜色按正循环序还是反循环序出现，则

$$
I(c) \;\equiv\; \frac{|V|}{2} + \sum_{v\in V} \epsilon_c(v) \pmod 2,
$$

其中正循环序 $(1,2,3)$ 对应 $\epsilon_c(v)=0$，反循环序对应的值为 $1$。给定第二种着色 $c'$，在每个顶点令 $\pi_v\in S_3$ 将各关联边上的 $c(e)$ 映到 $c'(e)$。则

$$
(-1)^{I(c)+I(c')}=\prod_{v\in V}\mathrm{sgn}(\pi_v).
$$

右端乘积即 Ozeki [\[9, 命题 9\]](#ref-9) 记载的立方图相对着色符号。在周期性蜂窝晶格上，$I(c)$ 就是 Cépas 和 Akhmetiev [\[8, 第 4.1 节\]](#ref-8) 的绕数行列式模二的值。

*证明。*

每条边恰好属于三个因子中的两个，所以它们的模二同调类之和为零。形式 $\omega$ 是交替的，在 $\mathbb{F}_2$ 上也是对称的。由双线性，任取两个不同因子，其配对值都相等。重新命名颜色后，只需考虑沿 $Z_3$ 的一个分支 $C$ 交换。该交换把 $[C]$ 同时加到 $[Z_1]$ 和 $[Z_2]$ 上。由于 $Z_3$ 的其他分支均与 $C$ 不交，且 $\omega([C],[C])=0$，故 $I$ 的改变量为 $\omega([Z_3],[C])+\omega([C],[C])=0$。

固定曲面定向。嵌入有限图的相对三角剖分定理给出 $\Sigma_g$ 的一个三角剖分，其一维骨架包含 $G$ 的一个细分 [\[1, 定理 1.3、3.1\]](#ref-1)。在各顶点取两两不交的小圆盘。对颜色 $3$ 的匹配 $M_3$ 中的每条边 $uv$，沿边取窄矩形带连接两端的圆盘。矩形带与两个端点圆盘之并仍是圆盘 $D_{uv}$。由于颜色 $3$ 的边组成完美匹配，这些圆盘 $D_{uv}$ 可取为两两不交。每个圆盘的边界恰与四条引出的半边相交，其颜色为 $1$ 或 $2$。构造只用到 $G$ 的邻域，因而也适用于非胞腔嵌入。

在 $D_{uv}$ 的圆形模型中，用一条弦连接两个颜色 $1$ 的出口，用另一条弦连接两个颜色 $2$ 的出口。对每个因子，原弧与替代弧之和是 $D_{uv}$ 内的模二闭链，故为该盘内的边界。所得代表元 $Z'_1,Z'_2$ 保持原同调类，并在各匹配圆盘外互不相交。将公共边从 $u$ 指向 $v$ 并水平放置。在 $u$ 处它向右伸出，在 $v$ 处则向左伸出。因此，两端的颜色循环序相同时，两个颜色 $1$ 的出口位于矩形带的相对两侧。两对出口在 $\partial D_{uv}$ 上交替出现，两弦恰横截一次。若反转一个端点的循环序，则两个颜色 $1$ 的出口位于同侧，两弦不交。于是，在 $\mathbb{F}_2$ 中，边 $uv$ 的贡献为 $1+\epsilon_c(u)+\epsilon_c(v)$。

为将此计数与同调交配对联系起来，取一个三角剖分，使 $Z'_1$ 位于一维骨架，$Z'_2$ 与骨架横截且避开顶点。每个三角形内 $Z'_2$ 的各段弧在边界上共有偶数个端点，因而上链 $`u(e)=\#(e\cap Z'_2)\bmod 2`$ 是闭的。其对偶胞腔链代表 $[Z'_2]$。事实上，可在每个三角形内将各段弧替换为从边界交点连向重心的线段。替换保持边界，而三角形的一阶同调为零。将交点沿边滑至中点，便在每条边 $e$ 处得到系数为 $u(e)$ 的对偶边。因此 $u$ 代表 $[Z'_2]$ 的庞加莱对偶，在 $Z'_1$ 上的取值为 $\omega([Z_1],[Z_2])$ [\[2, 第 3.3 节\]](#ref-2)。每个顶点恰属于一条匹配边，从而

$$
I(c)=\sum_{uv\in M_3}\bigl(1+\epsilon_c(u)+\epsilon_c(v)\bigr)
= |V|/2+\sum_{v\in V}\epsilon_c(v)\quad(\mathbb{F}_2) .
$$

最后，$\mathrm{sgn}(\pi_v)=(-1)^{\epsilon_c(v)+\epsilon_{c'}(v)}$，且在 $I(c)+I(c')$ 中两份 $|V|/2$ 相消，得到相对符号恒等式。

$\square$

对满足 $6\le n\le26$ 的全部 $104$ 组简单环面图参数 $H(m,k,\mathrm{tw})$ 进行枚举，得到 $49$ 组满足 $\beta_{\mathrm{conn}}=0$，$53$ 组满足 $\beta_{\mathrm{conn}}=2$，两组满足 $\beta_{\mathrm{conn}}=4$。在 $47$ 组参数中，两个奇偶扇区均非空。对枚举中的每个带标号着色，沿基本割线计算的绕数行列式都与顶点循环序公式相符（表 [1](#tab-census)）。达到 $\beta_{\mathrm{conn}}=4$ 的两组参数是 $T(3,1)=H(1,13,3)$ 及其同构表示 $H(1,13,9)$。允许代价为二的变换后，$30$ 个 Kempe 类中有 $29$ 个连成一个连通分量，$c_{\mathrm{lat}}$ 所在的类仍然孤立。六个克莱因瓶对照例均满足 $\beta_{\mathrm{conn}}=2$。

<a id="tab-census"></a>

**表 1.** 满足 $6\le n\le 26$ 的全部 $104$ 组简单环面富勒烯参数 $H(m,k,\mathrm{tw})$ 的代表例，以及 $6$ 个克莱因瓶对照例。枚举计入同构表示，$\beta_{\mathrm{conn}}=0$、$\beta_{\mathrm{conn}}=2$、$\beta_{\mathrm{conn}}=4$ 分别有 $49$、$53$、$2$ 组。

| 图（参数三元组） | $n$ | $\vert{}\mathcal{T}(G)\vert{}$ | Kempe 类数 | 扇区分布（$I=0 \mid I=1$） | $\beta_{\mathrm{conn}}$ |
| --- | --- | --- | --- | --- | --- |
| $H(1,3,1) = K_{3,3}$ | $6$ | $12$ | $2$ | $[6]\mid[6]$ | $2$ |
| $H(2,4,0), H(2,5,0), H(3,4,0)$ | $16,20,24$ | $96,192,408$ | $1$ | 仅有一个类，分布为 $I=0\mid\emptyset$ | $0$ |
| $H(3,3,0), H(2,6,1), H(3,4,2)$ | $18,24,24$ | $120,456,456$ | $2$ | $[60]\mid[60]$; $[168]\mid[288]$ | $2$ |
| $H(2,5,1)$ | $20$ | $192$ | $2$ | $[180,12]\mid\emptyset$（$I=0$ 扇区内分裂） | $2$ |
| $H(1,7,2)$（Heawood 图，$T(2,1)$） | $14$ | $48$ | $8$ | $\emptyset\mid[6^8]$（均为单元类） | $2$ |
| $H(1,11,3)$ | $22$ | $336$ | $13$ | $[264]\mid[6^{12}]$ | $2$ |
| $H(1,13,3) = T(3,1)$ | $26$ | $396$ | $30$ | $[78,78,78]\mid[6^{27}]$（$c_{\mathrm{lat}}$ 所在类孤立） | **4** |
| 克莱因瓶 $K(2,3)$ 至 $K(4,3)$ | $12$–$24$ | $48$–$480$ | $2$–$3$ | 不可定向对照例（共 $6$ 例） | $2$ |

<a id="sec-freezing"></a>

## 3. $\mathbb{H}$ 上的冻结性与六角盘构造的上界

<a id="thm-frozen"></a>

**定理 3.1（$c_{\mathrm{lat}}$ 在 $\mathbb{H}$ 上的冻结性）**

在配备 $c_{\mathrm{lat}}$ 的无限六角晶格 $\mathbb{H}$ 上，任何泰特着色与 $c_{\mathrm{lat}}$ 的差异边集都不可能既非空又有限。因此，在任意环面富勒烯 $\mathbb{H}/\Lambda$ 上，任何非零差 $\Delta = c \oplus c_{\mathrm{lat}}$ 的支撑都包含一个在 $T^2$ 上整绕数非零的圈。

*证明。*

$c_{\mathrm{lat}}$ 的每个色类 $M_d$ 都是沿单一晶格方向 $\mathbf{e}_d$ 的完美匹配。若另一个泰特着色 $c$ 与 $c_{\mathrm{lat}}$ 恰在非空有限边集上不同，则对某种颜色 $d$，对称差 $M_d \oplus c^{-1}(d)$ 中含有有限交替圈 $C$。将 $C \cap M_d$ 的每条边从 $A$ 定向到 $B$（位移 $+\mathbf{e}_d$），而将 $C \setminus M_d$ 的每条边从 $B$ 定向到 $A$（位移 $-\mathbf{e}_{d'}$，其中 $d'\neq d$）。由于 $\mathbf{e}_d\cdot(-\mathbf{e}_{d'}) = +\frac{1}{2} > 0$，沿 $C$ 每走两条边，在 $\mathbf{e}_d$ 上的投影都严格为正，故 $C$ 在 $\mathbb{H}$ 中不能闭合。在环面 $\mathbb{H}/\Lambda$ 上，同一论证说明 $C$ 提升到 $\mathbb{H}$ 后不能闭合，即 $C$ 在 $T^2$ 上的整绕数非零。

$\square$

**注 3.2**

定理 [3.1](#thm-frozen) 保证 $\mathrm{supp}(\Delta)$ 含有一个整绕数非零的圈。整个差的同调类 $[\Delta] \in H_1(T^2;V_4)$ 仍可能为零。例如，在 $H(1,7,2)$ 上存在 $8$ 分叉逃逸，其模 $2$ 割通量与 $c_{\mathrm{lat}}$ 相同。此时 $[\Delta]=0\in H_1(T^2;V_4)$，而 $\mathrm{supp}(\Delta)$ 中仍有环绕环面的路径。

在分叉顶点处，依次记录三个典范方向上的差值 $\Delta$。类型 $+1$ 的差值行为 $(2,3,1)$，类型 $-1$ 的差值行为 $(3,1,2)$。在圆盘构造中使用六角范数 $h(x,y)=\max(|x|,|y|,|x-y|)$。

<a id="thm-disk"></a>

**定理 3.3（半径为 $b$ 的 circumcoronene 型六角盘上界）**

对任意互素整数 $a > b \ge 1$，$T(a,b)$ 的典范着色 $c_{\mathrm{lat}}$ 均有一个能逃逸的 $V_4$-闭链。其分叉数为 $n_3 = 6b^2$，由 $9b^2 - 3b$ 条长度为 $1$ 的边和 $3b$ 条长度为 $2(a - b) + 1$ 的交替返回路径组成。这些返回路径提升到无限六角图 $\mathbb{H}$ 后都是测地线段。特别地，

$$
\beta\big(c_{\mathrm{lat}};\,T(a,b)\big) \;\le\; 6b^2.
$$

*证明。*

在模 $\Lambda_{a,b} = \langle \mathbf{w}_1,\mathbf{w}_2\rangle$ 的晶胞坐标 $(x,y)\in\mathbb{Z}^2$ 中工作，其中 $\mathbf{w}_1=(a,-b)$，$\mathbf{w}_2=(b,a+b)$。每个晶胞 $(x,y)$ 含顶点 $A(x,y)$ 和 $B(x,y)$。从 $A$ 到 $B$ 的三种颜色 $1,2,3$ 的边，其晶胞位移分别为 $(0,0)$、$(-1,0)$ 和 $(0,1)$。

*周期的六角范数。* 线性映射 $R(x,y)=(-y,x-y)$ 与 $-I$ 均保持 $h(x,y)=\max(|x|,|y|,|x-y|)$ 和 $\Lambda_{a,b}$，并生成以 $60^\circ$ 为步长的旋转。六个最短周期 $\pm\mathbf{w}_1,\pm\mathbf{w}_2,\pm(\mathbf{w}_1+\mathbf{w}_2)$ 均满足 $h = a+b$。其余非零周期均可旋转到由基 $\{\mathbf{w}_1,\mathbf{w}_1+\mathbf{w}_2\}$ 张成的闭锥内，写成 $p\mathbf{w}_1+q(\mathbf{w}_1+\mathbf{w}_2)$，其中 $p,q\in\mathbb{Z}_{\ge 0}$，$p+q\ge 2$。其第一坐标为 $pa+q(a+b)\ge 2a$，从而六个最短周期以外的每个周期均满足 $h \ge 2a$。

*覆盖空间中的六角盘与返回条带。* 定义六边形中心集 $H_b := \{(x,y)\in\mathbb{Z}^2 : h(x,y)\le b-1\}$（$|H_b| = 3b^2-3b+1$），其中以 $(x,y)$ 为中心的六边形具有顶点 $A(x,y),B(x,y),A(x,y-1),B(x-1,y-1),A(x-1,y-1),B(x-1,y)$。记其中 $A$ 型和 $B$ 型顶点所在的晶胞集分别为 $D_A, D_B \subset \mathbb{Z}^2$。由 $|D_A|=|D_B|=3b^2$ 可知盘中有 $6b^2$ 个顶点、$9b^2-3b$ 条内部边。从上述面顶点表可直接读出，对 $D_A$、$D_B$ 均有 $-b\le x,y\le b-1$；在 $D_A$ 上有 $1-b\le x-y\le b$，在 $D_B$ 上有 $-b\le x-y\le b-1$。

令 $U := [0,b-1]\times[b,a-1]\subset\mathbb{Z}^2$ 为 $b$ 条向上返回路径的内部晶胞集，每个晶胞在每个子格上各含一个顶点。以下仿射旋转的阶为 $3$，旋转角为 $120^\circ$，

$$
R_A(x,y) := (-y-1,\, x-y-1), \qquad R_B(x,y) := (-y-1,\, x-y)
$$

它们分别保持 $D_A$ 和 $D_B$，线性部分为 $R$。在任一子格上，以 $D, R_*$ 分别指代 $D_A, R_A$ 或 $D_B, R_B$。用到的全部晶胞构成集合

$$
P \;:=\; D \;\cup\; U \;\cup\; R_* U \;\cup\; R_*^2 U.
$$

这四部分在 $\mathbb{Z}^2$ 中两两不交。在 $U$ 上有 $y\ge b$；在 $R_*U$ 上有 $x\le -b-1$ 且 $y<0$；在 $R_*^2U$ 上有 $x\ge 0$、$-b\le y\le -1$，并且对 $A$ 型有 $x-y\ge b+1$，对 $B$ 型有 $x-y\ge b$。

*模 $\Lambda_{a,b}$ 的单射性。* 每个 $(x,y)\in P$ 均满足 $x,y\in[-a,a-1]$、$x-y\in[1-a,a]$，故对任意 $z,z'\in P$ 有 $h(z'-z) \le 2a-1 < 2a$。因此，$\Lambda_{a,b}$ 中只有六个最短周期可能将 $P$ 的两点等同。由于 $P-P$ 在 $R$ 和 $-I$ 下不变，只需排除 $\mathbf{w}_2 = (b,a+b)$。若 $z, z+\mathbf{w}_2 \in P$，则 $y$ 的范围迫使 $z_y \le -b-1$ 且 $(z+\mathbf{w}_2)_y \ge b$，故 $z \in R_* U$ 且 $z+\mathbf{w}_2 \in U$。另一方面，$z\in R_* U$ 蕴含 $z_x \le -b-1$，继而 $(z+\mathbf{w}_2)_x \le -1 < 0$，与 $z+\mathbf{w}_2\in U$ 矛盾。因此在每个子格上，$P$ 均单射地嵌入 $T(a,b)$。

*端口配对与逃逸。* 给 $D_A\cup D_B$ 的全部 $6b^2$ 个顶点指定错排类型 $-1$（$1\mapsto 3, 2\mapsto 1, 3\mapsto 2$），盘内 $9b^2-3b$ 条边的两端配对一致。在上边界，$A(x,b-1)$（$0\le x\le b-1$）处的 $b$ 个向外端口引出的交替路径满足 $\Delta=2$。这些路径穿过 $U$，各含 $2(a-b)+1$ 条边，到达盘下边界的 $B(x,a) \equiv B(x-b,-b)\pmod{\Lambda_{a,b}}$，末边颜色为 $3$，端口处同样有 $\Delta=2$。从 $A(x,b-1)$ 到 $B(x,a)$ 的向上提升中，$y$ 坐标增加 $a-b+1$。只有从 $A$ 到 $B$ 的步子能使 $y$ 增加，每步至多增加 $1$。因此连接这两个提升端点的奇长路径至少需要 $2(a-b)+1$ 条边，所得路径是 $\mathbb{H}$ 中的测地线。旋转 $R_*, R_*^2$ 的角度为 $120^\circ$，同理将另外两对相对边上的端口配对。由 $P$ 的单射性，各返回路径的内部两两不交，并避开盘内全部 $6b^2$ 个顶点，从而得到恰有 $6b^2$ 个分叉的正常泰特着色。对所有 $a>b\ge 1$ 有 $0 < 6b^2 < 6b^2+6b+2 \le 2k$，而全局颜色置换的分叉数为 $0$ 或 $2k$。因此该着色逃出了 $c_{\mathrm{lat}}$ 的单元类。

$\square$

<a id="rem-ladder"></a>

**注 3.4（受限的平行测地线梯形构造猜想）**

设 $m = \lceil a/(b+1)\rceil$ 且 $r = m(b+1)-a \in \{0,1,2\}$。计算实验给出如下具有 $2m$ 个分叉的逃逸梯形构造。先放置 $m-1$ 对类型 $+1$ 的分叉顶点 $(A(j(b+1),0), B(j(b+1),0))$（$0\le j\le m-2$），然后补上两个顶点完成闭合：当 $r=0$ 时取 $(A((m-1)(b+1),0),+1)$、$(B(-(b+1),0),+1)$，当 $r=1$ 时取 $(B(a-b-1,-b),+1)$、$(B(-(b+1),b),-1)$，当 $r=2$ 时取 $(A(a-b,-b),-1)$、$(B(-b,b),-1)$。对所有满足 $r\in\{0,1,2\}$ 的 $(a,b)$，单射性和端口闭合性仍待证明。程序 `verify_toroidal_all.py` 检查的 $12$ 个实例均得到合法逃逸着色，其中包括 $T(13,2)$ 和 $T(15,2)$ 上满足 $n_3=10$ 且达到最小代价的见证。第 [5](#sec-main) 节的主要渐近结论独立于该构造。第 [6](#sec-computational) 节表明它不能推广到诸如 $r=5$ 的一般余数。

<a id="sec-rigidity"></a>

## 4. 组合六边形刚性与 $n_3=2$ 的精确分类

<a id="lem-rigidity"></a>

**引理 4.1（组合六边形铺砌刚性）**

在 $T(a,b)$ 上取从 $c_{\mathrm{lat}}$ 逃逸的任意 $V_4$-闭链 $\Delta$，其中 $\gcd(a,b)=1$、$a>b\ge 1$，且有 $n_3 = 2m > 0$ 个分叉顶点。将 $\mathrm{supp}(\Delta)$ 中所有度为 $2$ 的顶点压缩掉，得到嵌入的立方多重图 $G_\Delta \hookrightarrow T^2$。则以下结论成立。

1. $G_\Delta$ 无自环、连通且为二部图；每个顶点处三种 $\Delta$ 差色 $(1,2,3)$ 的循环序都相同。

2. $T^2 \setminus G_\Delta$ 的每个连通分支都是拓扑开圆盘，其边界由一条含 $6$ 条边的游走描出，颜色次序 $(1,2,3)$ 循环两遍。因此 $G_\Delta$ 是胞腔环面 $(6,3)$-地图，其顶点数、边数和六边形面数分别为 $V=2m$、$E=3m$ 和 $F=m$。

*证明。*

$c_{\mathrm{lat}}$ 的每个双色 $2$-因子都是一个哈密顿圈（引理 [2.1](#lem-singleton)）。因此 $\mathrm{supp}(\Delta)$ 中不可能有一个与分叉集不交的无分叉 $2$ 色圈分支。每个分叉顶点恰有一个端口对应每种 $\Delta$ 差色 $d\in\{1,2,3\}$，故射线不能形成自环。两种局部错排都是 $3$-轮换，因而保持颜色循环序。在 $T^2$ 的两个原始子格 $A$、$B$ 上，三个典范边方向的循环序相同。于是 $G_\Delta$ 的全部 $2m$ 个顶点处，三种 $\Delta$ 差色的循环序一致。

将分叉顶点分为两侧。第 $1$ 侧包括类型 $-1$ 的原 $A$ 型顶点及类型 $+1$ 的原 $B$ 型顶点；第 $2$ 侧包括类型 $+1$ 的原 $A$ 型顶点及类型 $-1$ 的原 $B$ 型顶点。奇长射线的两个端点属于不同的原子格，但错排类型相同；偶长射线的两个端点属于同一原子格，但错排类型相反。因此 $G_\Delta$ 的每条边均连接第 $1$ 侧与第 $2$ 侧，证明了 $G_\Delta$ 是二部图。

在环面上取 $G_\Delta$ 的闭正则邻域 $N$。其边界圆沿图描出游走，每条边的两侧各计一次。每条游走都在二部图的两侧交替，并在每个顶点按固定循环序转到下一种颜色。因此其长度为正，且同时被二和三整除。各游走的总长度为 $2|E|=6m$，故边界圆的数目 $B$ 满足 $B\le m$。

该邻域收缩到图上，故 $\chi(N)=2m-3m=-m$。沿边界圆使用欧拉示性数的可加性，得到互补紧曲面 $K=T^2\setminus\mathrm{int}(N)$ 的欧拉示性数为 $\chi(K)=m$。环面连通而图非空，故每个分支 $K_i$ 均与边界相交。若其亏格为 $g_i$，边界圆数为 $b_i\ge1$，则有 $\chi(K_i)=2-2g_i-b_i\le b_i$。因此

$$
m=\sum_i\chi(K_i)\le\sum_i b_i=B\le m.
$$

等号迫使每个 $i$ 都满足 $g_i=0$ 和 $b_i=1$。用这些圆盘封住 $N$ 的各个边界圆便得到连通的环面，所以 $N$ 及其形变收缩像 $G_\Delta$ 都连通。在由顶点圆盘和边条带拼成的 $N$ 中，每个边界圆与图之间构成一个在图的一侧敞开的领邻域。将这个领邻域接回相应的互补圆盘，就得到原嵌入的一个开圆盘面。这样的面共有 $m$ 个，边界游走总长度为 $6m$，而每条长度至少为六，故每条都恰长六。同一条边或同一顶点可以在一个面的边界上出现多次。

$\square$

在 $m=1$ 时应用第 [5](#sec-main) 节的覆盖空间周期恒等式 [(1)](#eq-period)，可对 $\Theta$-桥（$n_3=2$）作出完整分类。

<a id="thm-n3-2"></a>

**定理 4.2（$\Theta$-桥的精确分类）**

对任意互素整数 $a > b \ge 1$，有

$$
\beta\big(c_{\mathrm{lat}};\,T(a,b)\big) = 2 \iff a - b = 1.
$$

特别地，若参数互素且 $a - b \ge 2$，则 $\beta_{\mathrm{conn}}(T(a,b)) \ge \beta(c_{\mathrm{lat}};T(a,b)) \ge 4$。

*证明。*

*充分性（$a=b+1$）。* 固定类型为 $+1$ 的根 $u=A(0,0)$。沿 $\Delta=3,2,1$ 的三条奇长射线均长 $2b+1$。它们在覆盖空间中经过 $A$ 型顶点 $A(-i,0)$、$A(0,-i)$、$A(i,i)$（$0\le i\le b$），只在 $A(0,0)$ 相交；内部的 $B$ 型顶点分别为 $B(-i,0)$（$1\le i\le b$）、$B(0,-i)$（$0\le i<b$）及 $B(i,i+1)$（$0\le i<b$）。三条射线的终点分别为 $B(-b-1,0)$、$B(0,-b)$、$B(b,b+1)$。由于 $(b+1,-b)=\mathbf{w}_1$ 和 $(b,2b+1)=\mathbf{w}_2$ 属于 $\Lambda_{b+1,b}$，这三个终点模 $\Lambda_{b+1,b}$ 都代表 $B(0,-b)$。在 $B$ 型顶点集中只加入一个终点代表元 $B(0,-b)$。对每个子格，所有用到的晶胞在三个坐标 $x,y,x-y$ 上的跨度都至多为 $2b$，而 $\Lambda_{b+1,b}$ 的任意非零周期的六角范数满足 $h \ge (b+1)+b = 2b+1$。故各内部顶点模 $\Lambda_{b+1,b}$ 仍两两不同，得到合法的 $2$ 分叉逃逸。

*必要性。* 设 $T(a,b)$ 上存在 $2$ 分叉逃逸（$m=1$），其根为 $u=A(0,0)$，另一分叉顶点为 $v$。

- *情形 1，$v\in A$（三条偶长射线）。* 三条射线的长度 $2S_1,2S_2,2S_3$ 均为偶数，故 $S_1,S_2,S_3\in\mathbb{Z}_{\ge 1}$，且式 [(1)](#eq-period) 中的晶胞内部偏移矩阵恒为零（$\mathbf{E}=0$）。于是 $Q = S_1S_2+S_2S_3+S_3S_1 = k$ 且 $q = A_{21}-A_{12} = b(S_1+S_2+S_3)/k \in \mathbb{Z}_{>0}$。由于 $\gcd(b,k)=\gcd(b,a^2)=1$，必有 $S := S_1+S_2+S_3 \ge k$。写成 $S_i = 1+x_i$（$x_i\ge 0$）后，对每个 $k>3$ 都有 $Q \ge 2S - 3 \ge 2k - 3 > k$，而由参数条件可知 $a>b\ge 1 \implies k\ge 7$，矛盾。

- *情形 2a，$v\in B$ 且类型为 $+1$。* 设三条奇长射线的长度分别为 $2L_1-1,2L_2-1,2L_3-1$（$L_i\ge 1$），置 $x_1=L_1-1\ge 0$、$x_2=L_2-1\ge 0$、$x_3=L_3\ge 1$。提升后的晶胞端点分别为 $B(-x_3,0)$、$B(0,-x_2)$、$B(x_1,x_1+1)$。单面 theta 地图的面沿每条边正反各走一次，故二维胞腔边界为零。有向射线的两个差构成整系数循环群的一组基，从而生成周期格。下面两个差向量的行列式 $x_3(x_1+x_2+1)+x_1x_2>0$ 为正，故等于 $k$。写成

    $$
    (x_3,-x_2)=p\mathbf{w}_1+q\mathbf{w}_2, \qquad (x_1,x_1+x_2+1)=r\mathbf{w}_1+s\mathbf{w}_2, \qquad ps-qr=1.
    $$

    应用 $\mathbf{W}^{-1}$ 得 $p,s\ge 1$（由 $ps-qr=1$ 可立即排除 $qr<0$）。比较 $x_2=pb-q(a+b)$ 与 $x_2+1=sa-r(a+b)$ 得 $(s-r+q)a+(q-r-p)b=1$。

    - 若 $q,r>0$，则 $x_2\ge 0 \implies q\le \frac{b}{a+b}p < \frac{1}{2}p$ 且 $x_2+1\ge 1 \implies r < \frac{a}{a+b}s < s$，与 $ps-qr=1$ 矛盾。

    - 若 $q=-q'<0, r=-r'<0$（$q',r'\ge 1$），则由 $px_1 + r'x_3 = (ps-q'r')b = b$ 得 $x_1+x_3\le b$，继而有 $a+b \le ax_1+(a+b)x_3 \le ab+b^2 < k$。将 $(x_2+1)-x_2=1$ 乘以 $b$，再代入 $sb=r'a+x_1$ 与 $q'b=pa-x_3$，得到 $b = (r'-p)k + ax_1 + (a+b)x_3$。由于 $ax_1+(a+b)x_3 \in [a+b,ab+b^2]\subset(b,k)$，该方程不存在整数解 $r'-p$。

    - 若 $qr=0$，则 $p=s=1$。当 $q=0$ 时，同时有 $x_1=ra+b\ge 0 \implies r\ge 0$ 和 $x_2+1=a-r(a+b)\ge 1 \implies r\le 0$，故 $r=0$ 且 $a-b=1$。当 $r=0, q\neq 0$ 时，由 $x_2=b-q(a+b)\ge 0 \implies q\le -1$ 得 $(1+q)a+(q-1)b \le -2b < 1$，矛盾。

- *情形 2b，$v\in B$ 且类型为 $-1$。* 提升后的晶胞端点分别为 $B(h,0)$、$B(0,v)$、$B(-z,1-z)$，其中 $h\ge 0$、$v,z\ge 1$。相应差向量的行列式 $h(z+v-1)+vz>0$ 为正，且有

    $$
    (h,-v)=p\mathbf{w}_1+q\mathbf{w}_2, \qquad (z,z+v-1)=r\mathbf{w}_1+s\mathbf{w}_2, \qquad ps-qr=1,
    $$

    这里 $p,s\ge 1$，仍可由 $\mathbf{W}^{-1}$ 得出。此时 $v=pb-q(a+b)$、$v-1=sa-r(a+b)$。若 $q,r>0$，则 $q<p/2$、$r<s$ 与 $ps-qr=1$ 矛盾。若 $q=-q'<0, r=-r'<0$（$q',r'\ge 1$），则 $pz+r'h=b$ 且 $-b = (r'-p)k + F$，其中 $F := az+(a+b)h$。由 $a\le F\le (a+b)b$ 和 $k-F \ge a^2 > b$ 可排除 $F\equiv -b\pmod k$。若 $qr=0$，则 $p=s=1$。当 $q=0$ 时，$z=ra+b\ge 1$ 和 $v-1=a-r(a+b)\ge 0$ 迫使 $r=0$ 且 $a-b=-1$，与 $a>b$ 矛盾；当 $r=0, q\neq 0$ 时，由 $v=b-q(a+b)\ge 1$ 得 $q\le -1$，进而有 $(1+q)a+(q-1)b \le -2b < -1$，亦不可能。

$\square$

<a id="sec-main"></a>

## 5. 主定理：覆盖空间下界、$\Omega(n^{1/3})$ 增长与无理斜率处的发散

对任意分叉数 $n_3 = 2m$，我们直接从折线路径的组合结构证明统一下界。

<a id="thm-main"></a>

**定理 5.1（$T(a,b)$ 上的统一下界）**

对任意互素整数 $a > b \ge 1$，$T(a,b)$ 的典范晶格着色 $c_{\mathrm{lat}}$ 满足

$$
\beta\big(c_{\mathrm{lat}};\,T(a,b)\big) \;\ge\; \frac{1}{792}\min\!\left(b^2,\;\; \frac{a}{b}\right).
$$

*证明。*

取 $T(a,b)$ 上从 $c_{\mathrm{lat}}$ 逃逸的任意 $V_4$-闭链 $\Delta$，设分叉顶点数满足 $n_3 = 2m > 0$。记引理 [4.1](#lem-rigidity) 给出的连通二部六边形环面地图为 $G_\Delta \hookrightarrow T^2$。

*第一步，由 $m$ 层覆盖得到整系数周期恒等式。* 将三种射线类型（$\Delta$ 差色分别为 $3,2,1$）记为 $H,V,D$。从引理 [4.1](#lem-rigidity) 的二部划分的第 $1$ 侧出发，它们在 $\mathbb{Z}^2$ 中每走两条边的晶胞步长向量依次为 $\mathbf{v}_H=(1,0)$、$\mathbf{v}_V=(0,1)$、$\mathbf{v}_D=(-1,-1)$。含 $\ell$ 条边的射线，其提升的晶胞位移为 $(\ell/2)\mathbf{v} + \boldsymbol{\epsilon}$，其中 $\|\boldsymbol{\epsilon}\|_\infty \le 1$。事实上，若 $\ell$ 为偶数，则 $\boldsymbol{\epsilon}=0$；若 $\ell$ 为奇数，$\boldsymbol{\epsilon}$ 就是两个交替的 $A$ 到 $B$ 偏移向量的带符号和的一半。

将 $G_\Delta$ 的每条边从第 $1$ 侧定向到第 $2$ 侧。仍用 $H,V,D$ 表示三条 $1$-链，每一条是同一类型的全部 $m$ 条有向边之和。第 $1$ 侧的每个顶点对每种类型恰有一条出边，第 $2$ 侧的每个顶点对每种类型恰有一条入边。因此 $H-D$ 和 $V-D$ 是 $G_\Delta$ 中的整系数 $1$-闭链。

将二部划分的两侧分别映到顶点 $p_1,p_2$。按路径参数将每条有向射线同胚地映到三边图 $\Theta_0$ 中同类型的边，并将 $G_\Delta$ 给出的循环序赋给 $\Theta_0$。其六次有向边遍历构成一条面边界游走。沿该游走粘上一个六边形后，得到欧拉示性数为 $2-3+1=0$ 的闭可定向曲面，故它是一个环面 $T_0^2$。

为延拓图映射，将源曲面的每个面沿边界切开，取相应的参数六边形。沿其边界行进时，出发侧交替变化，而边类型按循环序推进，六步恰将“出发侧与边类型”的六种组合各访问一次。由引理 [4.1](#lem-rigidity)，每个面恰有六步，所以两个参数六边形的边界之间的映射是同胚。用径向延拓即可将它延拓到圆盘内部。即使一个参数六边形的两条边代表同一条实际边，各延拓在规定的边粘合下仍一致，从而给出连续映射 $f:T^2\to T_0^2$。该映射在面内部是局部同胚；在边的两侧，这两个侧面分别映到目标边的两侧；在顶点处，循环序给出三个扇区的对应。因此它处处是局部同胚，由紧性即为覆盖。基面的每个内点在源曲面的 $m$ 个面中各有一个原像，故覆盖层数为 $m$。

在 $T_0^2$ 的胞腔链群中，$H_0,V_0,D_0$ 的边界均为 $p_2-p_1$。面沿每条边正反各走一次，所以其胞腔边界为零。因此 $[H_0-D_0],[V_0-D_0]$ 构成 $H_1(T_0^2;\mathbb{Z})$ 的一组整系数基。链和 $H-D$、$V-D$ 分别映到 $m(H_0-D_0)$、$m(V_0-D_0)$。以原环面的周期基 $\mathbf{W}$ 表示 $[H-D],[V-D]$，并以所得两个列向量组成矩阵 $\mathbf{A}$。记 $f_*$ 在这两组源、目标基下的矩阵为 $\mathbf L$。则 $\mathbf L\mathbf{A}=mI_2$。由覆盖层数等于子群指数的定理 [\[2, 命题 1.32\]](#ref-2)，覆盖子群的指数为 $m$。两个环面的基本群均为阿贝尔群，所以 $H_1$ 中的指数相同，从而 $|\det\mathbf L|=m$，进而 $|\det\mathbf{A}|=m$。

令 $S_1, S_2, S_3 \ge \frac{1}{2}$ 分别表示 $H, D, V$ 三种类型中各 $m$ 条边的平均半长度。沿 $H-D$ 和 $V-D$ 对实际提升的晶胞位移求和，得到精确的矩阵恒等式

<a id="eq-period"></a>

$$
\mathbf{W} \mathbf{A} \;=\; m(\mathbf{M} + \mathbf{E}), \qquad
\mathbf{M} := \begin{pmatrix} S_1+S_2 & S_2 \\ S_2 & S_2+S_3 \end{pmatrix}, \qquad |E_{ij}|\le 2,\tag{1}
$$

其中 $|\det(\mathbf{M}+\mathbf{E})| = |\det\mathbf{W}|\,|\det\mathbf{A}|/m^2 = k/m$。

*第二步，控制细长构型。* 令 $S := S_1+S_2+S_3$、$s := \max_i S_i$、$u := S-s$、$Q := \det\mathbf{M} = S_1S_2+S_2S_3+S_3S_1$。若 $m \ge a/1000$，则已得 $m \ge (a/b)/1000$；下设 $m < a/1000$。由 $\mathbf{W}^{-1} = \frac{1}{k}\begin{pmatrix}a+b & -b \\ b & a\end{pmatrix}$ 知，矩阵各行绝对值和的最大值为 $(a+2b)/k < 3a/k$。由于 $\det\mathbf{A} = \pm m \neq 0$，对任意非零整向量 $x \in \{(1,0),(0,1),(1,-1)\}$，整向量 $\mathbf{A} x$ 都非零，故 $\|\mathbf{A} x\|_\infty \ge 1$。利用 $\mathbf{A} = m\mathbf{W}^{-1}(\mathbf{M}+\mathbf{E})$ 及 $\|\mathbf{E} x\|_\infty \le 4$，得

$$
1 \;\le\; \|\mathbf{A} x\|_\infty \;\le\; \frac{3ma}{k}\big(\|\mathbf{M} x\|_\infty + 4\big).
$$

对 $x=(1,0)$、$(0,1)$、$(1,-1)$，分别有 $\mathbf{M} x = (S_1+S_2,S_2)$、$(S_2,S_2+S_3)$、$(S_1,-S_3)$，因而三个两两之和 $S_1+S_2, S_2+S_3, S_1+S_3$ 都有下界。于是

$$
u \;\ge\; \frac{k}{3ma} - 4 \;\ge\; \frac{k}{6ma} \;>\; 160 \qquad (\text{因为 } k > a^2\text{ 且 }m < a/1000).
$$

展开 $\det(\mathbf{M}+\mathbf{E})$，利用 $S\le 3s$ 和 $s\ge\frac{1}{2}$ 得 $|\det(\mathbf{M}+\mathbf{E}) - Q| \le 8S + 8 \le 40s$。由 $Q \ge su > 160s$ 可得 $Q - 40s \ge \frac{3}{4}Q$，故

$$
Q \;\le\; \frac{4}{3}\cdot\frac{k}{m} \;<\; \frac{2k}{m}, \qquad s \;\le\; \frac{Q}{u} \;<\; \frac{2k/m}{k/(6ma)} = 12a, \qquad S \;\le\; 3s \;\le\; 36a.
$$

*第三步，按 $q := A_{21}-A_{12} \in \mathbb{Z}$ 的值分情形。* 直接展开 $\mathbf{A} = m\mathbf{W}^{-1}(\mathbf{M}+\mathbf{E})$ 得

$$
\left|\, q - \frac{mb}{k} S \,\right| \;\le\; \frac{12ma}{k} \;<\; \frac{12}{1000} \;<\; \frac{1}{2}.
$$

因为 $\frac{mb}{k}S > 0$ 且 $q\in\mathbb{Z}$，故 $q \ge 0$。

- *情形 A（$q=0$）。* 此时 $\frac{mb}{k}S \le \frac{12ma}{k}$，故 $S \le 12a/b$。由于 $S\ge \frac{3}{2}$，由行列式界 $k/m = |\det(\mathbf{M}+\mathbf{E})| \le 2(S+2)^2 \le 11S^2$ 得 $a^2/m < k/m \le 11(12a/b)^2 = 1584\,a^2/b^2$，从而 $m \ge b^2/1584$。

- *情形 B（$q\ge 1$）。* 此时 $\frac{mb}{k}S \ge 1 - \frac{1}{2} = \frac{1}{2}$，故 $S \ge k/(2mb)$。再结合 $S \le 36a$ 得 $m \ge k/(72ab) > a/(72b)$。

综上，$m \ge \frac{1}{1584}\min(b^2,a/b)$，从而 $n_3 = 2m \ge \frac{1}{792}\min(b^2,a/b)$。

$\square$

<a id="cor-diagonal"></a>

**推论 5.2（对角族上的精确增长阶 $\Theta(n^{1/3})$）**

对每个整数 $b \ge 1$，参数对 $(a,b)=(b^3+1,b)$ 互素，且 $n = 2(a^2+ab+b^2) \asymp 2b^6$。结合定理 [3.3](#thm-disk) 和 [5.1](#thm-main)，有

$$
\beta\big(c_{\mathrm{lat}};\,T(b^3+1,b)\big) \;=\; \Theta\!\left(n^{1/3}\right), \qquad
\beta_{\mathrm{conn}}\big(T(b^3+1,b)\big) \;=\; \Omega\!\left(n^{1/3}\right) \;\longrightarrow\; \infty.
$$

*证明。*

这里 $\gcd(b^3+1,b)=1$，且 $\min(b^2,(b^3+1)/b)=b^2$，所以两个界给出 $b^2/792\le\beta(c_{\mathrm{lat}};T(b^3+1,b))\le6b^2$。再由 $n/(2b^6)\to1$ 和 $\beta_{\mathrm{conn}}\ge\beta$ 即得两项增长结论。

$\square$

<a id="cor-irrational"></a>

**推论 5.3（无理斜率处的发散）**

对于任意互素参数对序列 $(a_j,b_j)$，若 $b_j\to\infty$ 且 $a_j/b_j \to \rho > 1$，其中极限为无理数，则 $\beta(c_{\mathrm{lat}};T(a_j,b_j)) \to \infty$。特别地，对所有等边环面富勒烯，不存在阶为 $O(\min(b^2,a/b))$ 的统一上界。

*证明。*

反设存在子列使 $\beta(c_{\mathrm{lat}};T(a_j,b_j)) = 2m_j$ 有界。当 $j$ 足够大时，$m_j < a_j/1000$，由定理 [5.1](#thm-main) 的第二步得 $S \le 36a_j$，因而 $\mathbf{A} = m_j\mathbf{W}^{-1}(\mathbf{M}+\mathbf{E})$ 的各项绝对值均不超过某绝对常数与 $m_j$ 的乘积。再取子列，可使 $\mathbf{A}$ 恒定。将 $\mathbf{W}\mathbf{A} = m_j(\mathbf{M}+\mathbf{E})$ 的两个非对角元相减，得到

$$
\big|\, a_j(A_{12}-A_{21}) + b_j(A_{11}+A_{22}-A_{21}) \,\big| \;\le\; 4m_j.
$$

两边除以 $b_j$，再令 $j\to\infty$，得 $\rho(A_{12}-A_{21}) + (A_{11}+A_{22}-A_{21}) = 0$。由于极限斜率为无理数，两个整数系数必同时为零。特别地，$q = A_{21}-A_{12} = 0$，故定理 [5.1](#thm-main) 的情形 A 给出 $m_j \ge b_j^2/1584 \to \infty$，矛盾。为证明最后的结论，取相邻的斐波那契数 $a_j=F_{j+1}$ 和 $b_j=F_j$，其中 $j\ge3$。二者互素，$a_j/b_j$ 趋于黄金分割比。在这条序列上，$\min(b_j^2,a_j/b_j)$ 保持有界，而逃逸代价趋于无穷。

$\square$

<a id="sec-computational"></a>

## 6. 计算枚举与有限平面粘合对照

### 6.1. 在 $T(a,b)$ 上用 C++ 射线回溯求精确逃逸代价

C++17 求解器 `toroidal_beta_solver.cpp` 按递增的偶数分叉预算搜索。由引理 [2.1](#lem-singleton) 和 [4.1](#lem-rigidity)，可将一个分叉定在编号为零的顶点，且带分叉的支撑连通。求解器在根处枚举两种局部错排。在一个空闲端口，首边及差色确定了到下一个分叉之前的连续双色游走。搜索依次尝试每个可用顶点作为该分叉，并尝试每种与已打开端口相容的闭合方式。内部顶点至多属于一条射线。每次优先选择续接方式最少的端口只改变搜索顺序。达到分叉预算后，余下的闭合方式均被强制确定。

表 [2](#tab-exact-tab) 包含标准模式的 $30$ 例以及 `--deep` 模式额外检查的五例。对最小代价为十的两个实例，求解器排除了所有更小的偶数代价，并检查了显式给出的正常着色。Python 程序独立构造了这两个具有十个分叉的实例。在 Lean 中，`table_exact` 用达到给定代价的着色证明上界，并用必要的算术条件排除所有较小代价，从而证明了表中每一项。

- 分叉预算为八时，搜索在 $T(13,2)$ 上访问了 $192{,}266{,}269$ 个节点，在 $T(15,2)$ 上访问了 $507{,}256{,}617$ 个节点。结合两个具有十个分叉的正常着色，可知两个环面均满足 $\beta(c_{\mathrm{lat}})=10$ 和 $\beta_{\mathrm{conn}}\ge10$。

- 对 $T(11,7)$ 和 $T(13,8)$，注 [3.4](#rem-ladder) 中的余数均为 $r=5$。在这两个环面上均有 $2\lceil a/(b+1)\rceil=4$，而精确逃逸代价为八。

<a id="tab-exact-tab"></a>

**表 2.** $35$ 个环面 $T(a,b)$ 的精确逃逸代价。C++ 深度搜索和 Lean 证书分别确立了表中每一项。

| $b$ | 已核实的 $T(a,b)$ 实例，按 $a\,(n=2k):\;\beta(c_{\mathrm{lat}})$ 记 | 本行最大值 |
| --- | --- | --- |
| $1$ | $2\,(14):2$,   $3\,(26):4$,   $4\,(42):4$,   $5\text{--}12\,(62\text{--}314):6$ | $6$ |
| $2$ | $3\,(38):2$,   $5\,(78):4$,   $7\,(134):6$,   $9\,(206):6$,   $11\,(294):8$,   $\mathbf{13\,(398):10}$,   $\mathbf{15\,(518):10}$ | $\mathbf{10}$ |
| $3$ | $4\,(74):2$,   $5,7,8\,(98,158,194):4$,   $10,11\,(278,326):6$,   $13,14,16\,(434,494,626):8$ | $8$ |
| $4$ | $5\,(122):2$,   $7,9\,(186,266):4$,   $11,13,15\,(362,474,602):6$ | $6$ |
| $7,8$ | $T(11,7)\,(494):8\;(r=5)$,   $T(13,8)\,(674):8\;(r=5)$ | $8$ |

### 6.2. 有限平面粘合对照

如第 1 节所述，对含三角形的平面立方图，顶点截断已能产生无界的线性增长 $\beta_{\mathrm{conn}} = 3|V|/14$。截断公式为 $\beta_{\mathrm{conn}}(\mathrm{Trunc}\,G) = 3\beta_{\mathrm{conn}}(G)$，这一构造是与 $K_4$ 接连作 $3$-边和 [\[11\]](#ref-11)。特别地，$3$-边和没有普遍的取最大值法则。对于无三角形的平面立方图，表 [3](#tab-planar) 记录了 $7$ 个有限粘合实验。将 $C_{20}$（$\beta_{\mathrm{conn}}=4$）和 $C_{28}(T_d)$（$\beta_{\mathrm{conn}}=6$）沿 $3$-边割（删去一个顶点）或五边形的 $5$-边割粘合。所得实例的阈值至多达到 $\beta_{\mathrm{conn}}=6$；四个沿 $5$-边割粘合的实例均满足 $\beta_{\mathrm{conn}}\in\{2,4\}$。

<a id="tab-planar"></a>

**表 3.** 七个平面粘合例，$\lambda_c$ 表示圈边连通度。Python 程序核验带标号着色数、Kempe 类数和分叉连通阈值。

| 平面立方图 | $n$ | $\lambda_c$ | $\vert{}\mathcal{T}(G)\vert{}$ | Kempe 类数 | $\beta_{\mathrm{conn}}$ |
| --- | --- | --- | --- | --- | --- |
| $`C_{20} \#_3 C_{20}`$ | $38$ | $3$ | $600$ | $100$ | $4$ |
| $`C_{28}(T_d) \#_3 C_{20}`$ | $46$ | $3$ | $1800$ | $20$ | $6$ |
| $`C_{28}(T_d) \#_3 C_{28}(T_d)`$ | $54$ | $3$ | $5400$ | $4$ | $6$ |
| $`C_{28}(T_d) \#_5 C_{20}`$（错位 $0$，含 $7$ 边形面） | $38$ | $5$ | $720$ | $2$ | $4$ |
| $`C_{28}(T_d) \#_5 C_{28}(T_d)`$（错位 $0$，含 $8$ 边形面） | $46$ | $5$ | $3120$ | $13$ | $2$ |
| $`C_{28}(T_d) \#_5 C_{28}(T_d)`$（错位 $1$，含 $16$ 个 $5$ 边形面、$5$ 个 $6$ 边形面、$4$ 个 $7$ 边形面） | $46$ | $5$ | $1680$ | $18$ | $4$ |
| $`C_{28}(T_d) \#_5 C_{28}(T_d)`$（错位 $2$，含 $16$ 个 $5$ 边形面、$6$ 个 $6$ 边形面、$2$ 个 $7$ 边形面、$1$ 个 $8$ 边形面） | $46$ | $5$ | $2160$ | $5$ | $4$ |

#### 形式化验证

配套 Lean 4 库证明了引理 [2.1](#lem-singleton) 和 [4.1](#lem-rigidity)、定理 [3.1](#thm-frozen)、[3.3](#thm-disk)、[4.2](#thm-n3-2)、[5.1](#thm-main) 以及推论 [5.2](#cor-diagonal) 和 [5.3](#cor-irrational)，并认证了表 [2](#tab-exact-tab) 的全部结果。对于定理 [2.2](#thm-symplectic)，Lean 已对本族中每个 $T(a,b)$ 的每个正常着色证明了公式。对于一般的嵌入图，形式化的交数比较需要两个输入：一个按曲面定向标记了两侧的双侧领邻域，以及由该条带和外部三角形拼成的曲面基本闭链。在 Lean 中，仅从任意嵌入构造这两个对象仍是待完成的工作。第 [2](#sec-symplectic) 节中的书面证明使用了相对三角剖分与曲面对偶性。

## 7. 开放问题

1. **不同斜率下的精确渐近行为。** 由定理 [3.3](#thm-disk) 和 [5.1](#thm-main)，沿 $a \asymp b^3$ 有 $\beta(c_{\mathrm{lat}};T(a,b)) = \Theta(n^{1/3})$。固定 $b$，使 $a\to\infty$ 并始终取与 $b$ 互素的整数，则

    $$
    \frac{1}{792}
    \;\le\;
    \liminf_{\substack{a\to\infty \\ \gcd(a,b)=1}} \frac{\beta(c_{\mathrm{lat}};T(a,b))}{b^2}
    \;\le\;
    \limsup_{\substack{a\to\infty \\ \gcd(a,b)=1}} \frac{\beta(c_{\mathrm{lat}};T(a,b))}{b^2}
    \;\le\; 6.
    $$

    这两个极限是否相等，以及在斜率 $a/b\to\rho>1$ 趋于无理数时逃逸代价的增长速率（推论 [5.3](#cor-irrational)），均为开放问题。

2. **全图阈值与晶格着色的逃逸代价。** 对一切等边手性环面富勒烯是否均有 $\beta_{\mathrm{conn}}(T(a,b)) = \beta(c_{\mathrm{lat}};T(a,b))$？是否可能存在需要严格更多分叉才能逃逸的非晶格着色？

3. **高亏格混合面地图（$g\ge 2$）。** 闭可定向曲面上的全六边形立方地图不能满足 $g\ge 2$，因为 $3V=2E=6F \implies \chi=0$。如何将分叉数的定量下界推广到混合面的双曲富勒烯，例如亏格 $g\ge 2$ 曲面上的 $(6,7)$-地图，仍是开放问题。

## 参考文献

<a id="ref-1"></a>

1. P. Hoffman and B. Richter, *Embedding graphs in surfaces*, Journal of Combinatorial Theory, Series B **36** (1984), 65–84, [doi:10.1016/0095-8956(84)90014-5](https://doi.org/10.1016/0095-8956%2884%2990014-5).

<a id="ref-2"></a>

2. A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002. [PDF](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf).

<a id="ref-3"></a>

3. A. Altshuler, *Construction and enumeration of regular maps on the torus*, Discrete Mathematics **4** (1973), 201–217.

<a id="ref-4"></a>

4. S. Negami, *Uniqueness and faithfulness of embedding of toroidal graphs*, Discrete Mathematics **44** (1983), 161–180.

<a id="ref-5"></a>

5. B. Mohar and J. Salas, *On the non-ergodicity of the Swendsen–Wang–Kotecký algorithm on the kagomé lattice*, Journal of Statistical Mechanics: Theory and Experiment (2010), P05016, [arXiv:1002.4279](https://arxiv.org/abs/1002.4279).

<a id="ref-6"></a>

6. s.-m. belcastro and R. Haas, *Counting edge-Kempe-equivalence classes for $3$-edge-colored cubic graphs*, Discrete Mathematics **325** (2014), 77–84, [arXiv:1209.1730](https://arxiv.org/abs/1209.1730). [DOI](https://doi.org/10.1016/j.disc.2014.02.014).

<a id="ref-7"></a>

7. O. Cépas, *Colorings of odd or even chirality on hexagonal lattices*, Physical Review B **95** (2017), 064405, [arXiv:1611.02925](https://arxiv.org/abs/1611.02925).

<a id="ref-8"></a>

8. O. Cépas and P. M. Akhmetiev, *Invariants of winding-numbers and steric obstruction in dynamics of flux lines*, SciPost Physics **7** (2019), 032, [arXiv:1907.04701](https://arxiv.org/abs/1907.04701).

<a id="ref-9"></a>

9. K. Ozeki, *Kempe equivalence classes of cubic graphs embedded on the projective plane*, Combinatorica **42** (2022), 1451–1480, [doi:10.1007/s00493-021-4330-2](https://doi.org/10.1007/s00493-021-4330-2).

<a id="ref-10"></a>

10. L. Esperet, K. Hendrey, A. Lagoutte, M. Marseloo, S. Norin, and R. Steiner, *Nowhere-zero flow reconfiguration*, [arXiv:2512.17342v4](https://arxiv.org/abs/2512.17342v4) (2026).

<a id="ref-11"></a>

11. Gemini 4 Neon, GPT 6.2 Astra and Igniz, *Branching Complexity of Tait-Coloring Reconfiguration on Plane Cubic Graphs and Fullerenes*, AI4MATH 配套预印本 (2026). [论文与形式化证明](https://github.com/Rongjun-ANU/AI4MATH/tree/14aae72f3b5914231a0eb42261cf14cf177d0678/Tait_Reconfig).
