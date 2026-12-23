# 区间上加权三线性指数和的精确渐近式与共同特征标稳定性

素数范围 $2L<p\le L^\beta$，其中 $1<\beta<9/7$ 固定

KIMI K3.1 Pro, GEMINI 4 Neon, GPT Astra 6.3 and Igniz

证明于 2026 年 12 月 23 日完成。

[论文 PDF](trilinear_resonances.pdf) · [英文版](trilinear_resonances.md) · [交互式导读](interactive_guide_trilinear_resonances_CN.html) · [验证说明](lean/README.md)

## 摘要

设 $I=\{L+1,\dots,2L\}$。令三组复值权函数在逐项模长不超过 1 的条件下任意取值，记 $Q$ 为 $\big|\sum_{d,m,k\in I}u_dv_mw_k e^{2\pi i hdmk/p}\big|$ 的最大值。利用 Chen、Gupta 和 Li 在一般情形下的大值定理，我们得到 $Q=(1+o(1))L^3/\sqrt{p-1}$。对每个固定的 $1<\beta<9/7$，这一渐近式关于所有满足 $2L<p\le L^\beta$ 的素数和满足 $p\nmid h$ 的整数一致成立。

凡是使指数和的模达到实际最大值的 $1-o(1)$ 倍的权函数三元组，其三个分量都在均方意义下逼近同一个非主特征标的共轭，每个分量可各自带有一个常相位因子。证明无需广义黎曼猜想，端点 $\beta=9/7$ 的情形仍未解决。

在 $p\asymp L^{4/3}$ 时，我们得到 $L^{5/6}\ll Q/L^{3/2}\le L^{8/9+o(1)}$。中心化双线性能量的一个精确恒等式保留了来自主特征标的两个修正项。对达到最大值的三元组，三项归一化的未中心化能量中，即使最小的一项也至少为 1。这就排除了要求该最小值趋于零的判据。临界情形仍待解决。本文旨在梳理并重述这一论证，不主张首创。

## 1 定义与主要结果

设 $L$ 为正整数。下文取极限时均令 $L\to\infty$。记

$$
I=\{L+1,\dots,2L\},\qquad N=p-1,\qquad e_p(t)=e^{2\pi i t/p},
$$

其中 $p>2L$ 为素数，$h$ 为满足 $p\nmid h$ 的整数。作解析估计时，我们假设 $p\le L^{3/2}$。有限恒等式和下界对每个素数 $p>2L$ 都成立。权函数 $u,v,w:I\to\mathbb{C}$ 逐项满足 $|u_n|,|v_n|,|w_n|\le1$，并可依赖于 $L,p,h$。令

$$
\begin{aligned}
T(u,v,w)&=\sum_{d,m,k\in I}u_dv_mw_ke_p(hdmk),\\
Q&=\max_{u,v,w}|T(u,v,w)|,\qquad Q_0=\frac{L^3}{\sqrt N},
\end{aligned}
\tag{1.1}
$$

并记 $M=Q/L^{3/2}$。连续函数 $|T|$ 在由 $3L$ 个闭单位圆盘构成的紧致直积空间上取得最大值。

对于给定的权函数三元组，定义它相对于共同特征标的均方偏差为

$$
\Delta=\min_{\chi\ne\chi_0}\ \max_{a\in\{u,v,w\}}\ \min_{|\zeta|=1} \frac1L\sum_{n\in I}|a_n-\zeta\overline{\chi(n)}|^2,
\tag{1.2}
$$

其中 $\chi_0$ 为模 $p$ 的主特征标。非主特征标共有 $p-2\ge1$ 个。由紧致性，对每组权函数，相位因子都可取到使均方偏差最小的值。因此，选取一个共同特征标和三个彼此独立的相位因子即可实现式 (1.2) 中的最小值。

#### 定理 1.1 · 精确渐近式与共同特征标稳定性

固定 $1<\beta<9/7$。由 Chen、Gupta 和 Li 的定理 2.1，对满足 $2L<p\le L^\beta$ 的素数和满足 $p\nmid h$ 的整数，一致地有

$$
Q=(1+o(1))Q_0\quad\Longleftrightarrow\quad M=(1+o(1))\frac{L^{3/2}}{\sqrt p}.
\tag{1.3}
$$

在同一范围内，固定 $\beta$ 并令 $L\to\infty$。若一列权函数三元组满足

$$
\frac{|T(u,v,w)|}{Q}\longrightarrow1
\tag{1.4}
$$

则 $\Delta\to0$。

等价地，对每个 $\varepsilon>0$，存在 $\delta>0$ 和 $L_0$，二者仅依赖于 $\beta,\varepsilon$，使得在上述整个范围内，只要 $L\ge L_0$ 且 $|T|/Q>1-\delta$，就有 $\Delta<\varepsilon$。这一一致性表述立即推出序列表述。反过来，若一致性表述不成立，则可固定一个 $\varepsilon$，依次取 $L\ge j$ 和 $\delta=1/(j+1)$，构造出一列三元组，使相应的比值趋于 1 而 $\Delta\ge\varepsilon$，这与序列表述矛盾。由伯特兰假设，对所有充分大的 $L$，都可找到满足 $2L<p\le4L\le L^\beta$ 的素数，故上述范围非空。

沿任一满足条件的参数序列，将一个取到最大值的三元组的三个分量都乘以 $\rho=1-1/\log L$。从 $\log L\ge1$ 时开始作此缩放，在此之前直接取达到最大值的三元组。于是从某一项起有 $|T|/Q=\rho^3\to1$。缩放后每一项的模至多为 $\rho$，而特征标在 $I$ 上的每个值的模都为 1。由反三角不等式得 $\Delta\ge(1-\rho)^2=(\log L)^{-2}$。对上述同一序列，不等式 $\Delta>C/L^c$ 对任意固定的 $C,c>0$ 都从某一项起成立。

如果存在仅依赖于相对亏损的估计 $\Delta\ll(1-|T|/Q)^\kappa$，其中 $\kappa>0$，那么在该估计的适用范围内，每个达到最大值的三元组都必须满足 $\Delta=0$。这样的估计能否成立仍是一个悬而未决的问题。

#### 注 1.2 · 结果的来源与适用范围

我们从大值定理重新推导出这一推论，并给出稳定性证明。本文不主张首创。论证无需广义黎曼猜想（GRH）。由于权函数可以随 $L,p,h$ 变化，本文不涉及固定权函数下的带符号素数相关问题。我们也不要求权函数的 $\ell^2$ 范数为 1。

对有限个特征标取平均即可得到下界。

#### 命题 1.3 · 由共同特征标给出的下界

对所有满足条件的 $L,p,h$，一致地有 $Q\ge Q_0$。

由大值估计可得下列界。记号 $X\le L^{o(1)}Y$ 表示对每个 $\delta>0$，都存在常数 $C_\delta$，使 $X\le C_\delta L^\delta Y$ 对所指明的参数一致成立。常数还可依赖于确定取值范围的固定参数。

#### 命题 1.4 · 依赖于 Chen–Gupta–Li 定理的一般上界

由定理 2.1，在 $2L<p\le L^{3/2}$ 且 $p\nmid h$ 时，一致地有

$$
M\le L^{o(1)}\left(\frac{L^{3/2}}{\sqrt p}+L^{1/2}p^{1/4}+p^{2/3}+L^{1/5}p^{1/2}\right).
\tag{1.5}
$$

特别地，若 $c_1L^{4/3}\le p\le c_2L^{4/3}$，其中 $0<c_1<c_2$ 固定，则

$$
L^{5/6}\ll M\le L^{8/9+o(1)},
\tag{1.6}
$$

这里的下界无条件成立，上界使用了定理 2.1。

当 $p\asymp L^{4/3}$ 时，主项常数和共同特征标稳定性仍未确定。式 (1.6) 中上、下界的指数之间尚有差距。

#### 相关文献

Dong、Wang、Zhang 和 Zhao [3，定理 1.3 及第 4.4 节] 研究了初始区间上加权特征标和的绝对矩，求矩时遍历所有非主特征标。区间长度为 $H$，模数 $q$ 为奇素数，且 $2\le H\le(q-1)/2$。对三阶矩（$k=3/2$），他们给出的上确界的精确渐近式适用于 $H/q^{5/6}\to\infty$ 的情形。本文涉及平移后的区间、保留符号的三线性和以及稳定性，均需另行论证。

对于可分离的权函数，Macourt、Petridis、Shkredov 和 Shparlinski [4，定理 6.1] 要求大小居中的集合的基数至多为 $\sqrt p$。这里三个集合的基数均为 $L\ge p^{2/3}$。将权函数相应地移到 $hI,I,I$ 上并应用 Petridis 和 Shparlinski [5，定理 1.1] 的结果，得到的上界为 $O(p^{1/4}L^{19/8})$，不足以确定主项常数。

## 2 外部定理与特征标的精确恒等式

在下述定理中，我们只用到适用于所有情形的估计。本文不再证明该定理。

#### 定理 2.1 · Chen–Gupta–Li [1，定理 1.1，第 1–2 页，arXiv:2507.08296v2]

设 $q,\ell$ 为正整数。取本原特征标 $\chi$，其模数为 $q$，再取满足 $|a_n|\le1$ 的系数，指标范围为 $\ell<n\le2\ell$。令

$$
\mathcal D_\ell(t,\chi)=\sum_{\ell<n\le2\ell}a_n\chi(n)n^{it}.
$$

给定 $T\ge1$ 和 $V>0$，设 $W$ 是由数对 $(t,\chi)$ 组成的有限集，其中 $\chi$ 为本原特征标，模数为 $q$，且 $|t|\le T$。对任意两个不同的数对，或者它们的特征标不同，或者它们的时间参数之差的绝对值至少为 1。若 $|\mathcal D_\ell(t,\chi)|\ge V$ 在 $W$ 上成立，且 $\ell\ge(qT)^{2/3}$，则

$$
\begin{aligned}
|W|&\le(qT)^{o(1)}\Bigl(\ell^2V^{-2}+(qT)^{1/2}\ell^3V^{-4}\\
&\quad{}+q^{4/3}T\ell^2V^{-4}+qT\ell^{12/5}V^{-4}\Bigr).
\end{aligned}
$$

按照文献 [1，第 1.1 节] 的约定，对每个 $\delta>0$，损失因子可取为 $C_\delta(qT)^\delta$，适用范围为 $qT\ge X_\delta$。这两个常数均与其他参数无关。

对于 $qT<X_\delta$ 的情形，只需增大 $C_\delta$ 即可得到相同的估计。对每个特征标，映射 $t\mapsto\lfloor t+T\rfloor$ 在所允许的时间参数集合上是单射，故 $|W|\le q(\lfloor2T\rfloor+1)\le3qT$。若 $W$ 非空，则由三角不等式有 $V\le\ell$，从而 $\ell^2V^{-2}\ge1$。由于 $qT\ge1$，将 $C_\delta$ 换成 $\max(C_\delta,3X_\delta)$ 即可，$q=1$ 时也适用。空集情形显然成立。

取 $\ell=L$、$q=p$ 和 $T=1$，并选取所有形如 $(0,\chi)$ 且非主特征标 $\chi$ 满足大值条件的数对。这些特征标的导子都整除 $p$，又不可能为 1，故它们都是本原特征标。它们两两不同，且 $p\le L^{3/2}$ 等价于 $L\ge p^{2/3}$。记

$$
\mathcal{A}=p^{1/2}L^3+p^{4/3}L^2+pL^{12/5},
\tag{2.1}
$$

以 $R_a(V)$ 表示满足 $|D_a(\chi)|\ge V$ 的非主特征标个数，其中 $D_a$ 见式 (2.3)。则有

$$
R_a(V)\le L^{o(1)}\left(L^2V^{-2}+\mathcal{A} V^{-4}\right),
\tag{2.2}
$$

这一估计对所有有界权函数 $a$、所有 $V>0$ 和上述素数一致成立。事实上，损失因子 $p^{2\delta/3}$ 至多为 $L^\delta$。

对任意权函数 $a$ 和任意狄利克雷特征标 $\chi$（模 $p$），定义

$$
\begin{aligned}
D_a(\chi)&=\sum_{n\in I}a_n\chi(n),\\
x_a(\chi)&=\frac{D_a(\chi)}L,\qquad |x_a(\chi)|\le1.
\end{aligned}
\tag{2.3}
$$

#### 引理 2.2 · 反演、主特征标项与帕塞瓦尔恒等式

令

$$
c_\chi=\frac1N\sum_{r\in\mathbb{F}_p^\times}e_p(hr)\overline{\chi(r)},
\tag{2.4}
$$

则有

$$
\begin{aligned}
T&=\sum_\chi c_\chi D_u(\chi)D_v(\chi)D_w(\chi),\\
c_{\chi_0}&=-\frac1N,\qquad |c_\chi|=\frac{\sqrt p}{N}\quad(\chi\ne\chi_0).
\end{aligned}
\tag{2.5}
$$

此外，

$$
\sum_\chi|D_a(\chi)|^2=N\sum_{n\in I}|a_n|^2\le NL.
\tag{2.6}
$$

**证明**

由乘法特征标的正交关系得

$$
\mathbf1_{dmk\equiv r\pmod p}=\frac1N\sum_\chi\chi(dmk)\overline{\chi(r)},
$$

对 $r$ 求和即得所需展开式。主特征标的系数为 $-1/N$，因为 $\sum_{r\ne0}e_p(hr)=-1$ 在 $p\nmid h$ 时成立。对非主特征标 $\chi$，记 $G=Nc_\chi$。在 $|G|^2$ 的二重求和式中作代换 $r=ts$，其中 $s,t\in\mathbb{F}_p^\times$，便得到

$$
\begin{aligned}
|G|^2&=\sum_{t\ne0}\overline{\chi(t)} \sum_{s\ne0} e_p(hs(t-1))\\
&=N-\sum_{t\ne0,1}\overline{\chi(t)}=N+1=p.
\end{aligned}
$$

最后，

$$
\begin{aligned}
\sum_\chi D_a(\chi)\overline{D_a(\chi)}&=N\sum_{\substack{m,n\in I\\m\equiv n\pmod p}}a_m\overline{a_n}\\
&=N\sum_{n\in I}|a_n|^2,
\end{aligned}
$$

这里用到了 $2L<p$。

∎

**命题 1.3 的证明**

对于 $r\in\mathbb{F}_p^\times$，令 $n_r$ 为有序三元组 $(d,m,k)\in I^3$ 中满足 $dmk\equiv r\pmod p$ 的三元组个数，记 $T_\chi=T(\chi,\chi,\chi)=\sum_r n_r e_p(hr)\chi(r)$。由特征标的正交关系和柯西–施瓦茨不等式，得到

$$
\frac1N\sum_\chi|T_\chi|^2=\sum_r n_r^2 \ge\frac{(\sum_r n_r)^2}{N}=\frac{L^6}{N}.
$$

因此至少有一个共同特征标满足 $|T_\chi|\ge L^3/\sqrt N=Q_0$。取平均时也计入了主特征标。

∎

#### 引理 2.3 · 加权截断三阶矩

由定理 2.1，对每个有界权函数 $a$ 和每个满足 $1\le Y\le L$ 的截断参数，有

$$
\sum_{\substack{\chi\ne\chi_0\\|D_a(\chi)|\le Y}}|D_a(\chi)|^3 \le L^{o(1)}\left(L^2Y+\sqrt{\mathcal{A} pL}\right).
\tag{2.7}
$$

**证明**

令 $V_0=\sqrt{\mathcal{A}/(pL)}\ge1$，这里用到了 $\mathcal{A}\ge pL^{12/5}$。对满足 $|D_a|<V_0$ 的部分，由式 (2.6) 得

$$
\sum|D_a|^3\le V_0\sum|D_a|^2\le V_0pL=\sqrt{\mathcal{A} pL}.
$$

若 $Y\ge V_0$，取 $V=2^jV_0\le Y$，其中 $j\ge0$ 为整数。对每一层 $V\le |D_a|<2V$，只保留满足 $|D_a|\le Y$ 的项。由式 (2.2)，这一层的贡献至多为 $8V^3R_a(V)$，其上界为

$$
L^{o(1)}(L^2V+\mathcal{A} V^{-1}) \le L^{o(1)}(L^2Y+\sqrt{\mathcal{A} pL}),
$$

这里用到了 $V\le Y$ 和 $\mathcal{A}/V_0=\sqrt{\mathcal{A} pL}$。共有 $O(1+\log L)$ 层。为使总损失因子为 $L^\delta$ 这一量级，可将指数中的 $\delta/2$ 用于估计每层的特征标个数，另将 $\delta/2$ 用于估计层数。若 $Y<V_0$，则第一步估计已经足够。

∎

**命题 1.4 的证明**

在式 (2.5) 中分离出主特征标项，在式 (2.7) 中取 $Y=L$，再对三个因子应用赫尔德不等式，得到

$$
|T|\le\frac{L^3}{N}+L^{o(1)}\frac{\sqrt p}{N}(L^3+\sqrt{\mathcal{A} pL}).
$$

两边同除以 $L^{3/2}$。主特征标项 $L^{3/2}/N$ 可并入 $O(L^{3/2}/\sqrt p)$。利用 $N\asymp p$，再用各项平方根之和估计 $\mathcal{A}$ 中各项之和的平方根，即得式 (1.5)。对固定的 $c_2$，不等式 $c_2\le L^{1/6}$ 最终成立，故临界区间落在所需的范围内。此时四项的指数依次为 $5/6,5/6,8/9,13/15$。由命题 1.3 得 $M\ge c_2^{-1/2}L^{5/6}$。

∎

## 3 定理 1.1 的证明

固定 $\varepsilon=9/7-\beta>0$。为明确端点 $9/7$ 附近各项的衰减余量，记

$$
E=\frac{\sqrt{\mathcal{A} pL}}{L^3} \le\frac{p^{3/4}}L+\frac{p^{7/6}}{L^{3/2}}+\frac{p}{L^{13/10}}.
\tag{3.1}
$$

若 $p\le L^{9/7-\varepsilon}$，其中 $\varepsilon>0$ 固定，则

$$
\begin{aligned}
E&\le L^{-1/28-3\varepsilon/4}+L^{-7\varepsilon/6}+L^{-1/70-\varepsilon}=o(1),\\
\mathcal{A}/L^4&\ll L^{-2/7}.
\end{aligned}
\tag{3.2}
$$

事实上，以 $L^{9/7}$ 代替 $p$ 后，$\mathcal{A}/L^4$ 中三项的指数分别为 $-5/14,-2/7,-11/35$。在 $E$ 的上界中，第二个指数在 $\varepsilon=0$ 时等于零，故此估计无法给出端点处的衰减。

### 3.1 剔除至少有一个系数较小的特征标

令 $\eta=1/20$，并记

$$
S_a=\{\chi\ne\chi_0:|x_a(\chi)|\le L^{-\eta}\},\qquad a\in\{u,v,w\}.
$$

将式 (2.7) 两边除以 $L^3$，取 $Y=L^{1-\eta}$，得到

$$
\sum_{\chi\in S_a}|x_a(\chi)|^3 \le L^{o(1)}(L^{-\eta}+E)=o(1),
\tag{3.3}
$$

而取 $Y=L$ 则得到 $\sum_{\chi\ne\chi_0}|x_a(\chi)|^3\le L^{o(1)}$。为明确各项的衰减速度，令 $\gamma=\min(\varepsilon,1/70)$。于是 $E\le3L^{-\gamma}$ 且 $\eta\ge\gamma$。每次应用式 (2.7) 时，若允许指数损失 $\gamma/6$，则小系数部分和全体非主特征标上的三阶矩分别为 $O(L^{-5\gamma/6})$ 和 $O(L^{\gamma/6})$。在每个 $S_a$ 上对三个因子应用赫尔德不等式，其中一个因子用小系数部分的三阶矩估计，另外两个用完整三阶矩估计。将所得三个上界相加，得到

$$
\begin{aligned}
\sum_{\chi\in S_u\cup S_v\cup S_w}|x_u x_v x_w| &\ll L^{(-5+1+1)\gamma/18}\\
&=L^{-\gamma/6}=o(1).
\end{aligned}
$$

在非主特征标中取上述并集的补集，即三个系数同时较大的特征标所成的集合

$$
F=\{\chi\ne\chi_0:\min_{a\in\{u,v,w\}}|x_a(\chi)|>L^{-\eta}\}.
\tag{3.4}
$$

在式 (2.2) 中取 $V=L^{1-\eta}$，结合式 (3.2)，得到

$$
\begin{aligned}
|F|&\le L^{o(1)}(L^{2\eta}+\mathcal{A} L^{-4+4\eta})\\
&\le L^{2\eta+o(1)}=L^{1/10+o(1)}.
\end{aligned}
\tag{3.5}
$$

事实上，对每个 $\chi\in F$，只考察第一组权函数即可知它满足大值条件。

### 3.2 大值集合上的近似正交性

考虑如下格拉姆矩阵，它是厄米特矩阵。

$$
G_{\chi,\psi}=\frac1L\sum_{n\in I}\chi(n)\overline{\psi(n)},\qquad \chi,\psi\in F.
$$

对角元均为 1。对于不同的两个特征标，$\chi\overline\psi$ 是非主特征标，因而是模 $p$ 的本原特征标。在整数区间 $[L+1,2L]$ 上，波利亚–维诺格拉多夫不等式 [2，式 (1)] 给出非对角元的上界 $O(\sqrt p\log p/L)$。经形式化验证的版本中，常数可取 2。当 $F$ 非空时，在特征向量中选取模最大的一个分量，即可用矩阵各行元素的绝对值之和的最大值控制算子范数。由式 (3.5) 得

$$
\|G\|_{\mathrm{op}}\le1+2|F|\frac{\sqrt p\log p}{L}=1+o(1).
\tag{3.6}
$$

具体而言，在式 (3.5) 中允许指数损失 $1/100$，则除去对数因子后，误差项的指数至多为 $11/100+9/14-1=-173/700$。右端给出的是上界。空矩阵的范数为零，单元素情形下矩阵的范数为 1。令 $A_{\chi n}=\chi(n)$，则 $AA^*=LG$ 且 $(Aa)_\chi=D_a(\chi)$。由 $\|A\|_{\mathrm{op}}^2=L\|G\|_{\mathrm{op}}$ 可知，对每组权函数都有

$$
\begin{aligned}
\sum_{\chi\in F}|x_a(\chi)|^2 &=\frac1{L^2}\sum_{\chi\in F}\left|\sum_{n\in I}a_n\chi(n)\right|^2\\
&\le\frac{\|a\|_2^2}{L}\|G\|_{\mathrm{op}}\le1+o(1).
\end{aligned}
\tag{3.7}
$$

记 $S_F=\sum_{\chi\in F}|x_ux_vx_w|$。令 $m=\max_{\chi\in F}|x_u(\chi)|$（当 $F\ne\varnothing$ 时），否则令 $m=0$。由柯西–施瓦茨不等式得

$$
\begin{aligned}
S_F&\le m\left(\sum_F|x_v|^2\right)^{1/2} \left(\sum_F|x_w|^2\right)^{1/2}\\
&\le m(1+o(1))\le1+o(1).
\end{aligned}
\tag{3.8}
$$

另一方面，由式 (2.5) 和对小系数部分的估计得

$$
\frac{|T|}{Q_0}\le N^{-1/2}+\sqrt{\frac pN}\bigl(S_F+o(1)\bigr).
\tag{3.9}
$$

对每组参数，选取一个达到 $Q$ 的三元组，并在式 (3.5)–(3.9) 中始终使用它所对应的集合 $F$。误差估计关于三组权函数一致成立。由此得到 $Q/Q_0\le1+o(1)$，而由命题 1.3 有 $Q/Q_0\ge1$。由于 $M/(L^{3/2}/\sqrt p)=(Q/Q_0)\sqrt{p/N}$，且 $\sqrt{p/N}\to1$ 一致成立，式 (1.3) 的两种表述均得证。

### 3.3 近等号条件迫使三个分量集中于同一特征标

假设式 (1.4) 成立，则 $|T|/Q_0=(|T|/Q)(Q/Q_0)\to1$。整理式 (3.9) 得 $S_F\ge1-o(1)$，再由式 (3.8) 得 $S_F\to1$。特别地，从某一项起 $F$ 非空。选取 $\chi_*\in F$ 使 $|x_u|$ 达到最大值。由式 (3.8) 的第一个不等式和能量上界，必有

$$
|x_u(\chi_*)|=1-o(1).
\tag{3.10}
$$

令 $E_*=\sum_{F\setminus\{\chi_*\}}|x_u|^2$。从式 (3.7) 中减去 $|x_u(\chi_*)|^2$，得到 $E_*=o(1)$。由于 $|x_w|\le1$，有

$$
\begin{aligned}
\sum_{F\setminus\{\chi_*\}}|x_ux_vx_w| &\le E_*^{1/2}\left(\sum_F|x_vx_w|^2\right)^{1/2}\\
&\le E_*^{1/2}\left(\sum_F|x_v|^2\right)^{1/2}=o(1).
\end{aligned}
\tag{3.11}
$$

因此，这个特征标所对应的乘积必满足

$$
|x_u(\chi_*)x_v(\chi_*)x_w(\chi_*)|=1-o(1).
\tag{3.12}
$$

每个因子的模都不超过 1，故该特征标对应的三个系数的模均为 $1-o(1)$。

对每组权函数，取 $\zeta_a=x_a(\chi_*)/|x_a(\chi_*)|$，这里假设 $x_a(\chi_*)\ne0$。这样就使 $\Re(\overline{\zeta_a}x_a(\chi_*))$ 达到最大值。若系数为零，则所有相位给出的值都相同，此时相位因子取 1。展开平方得

$$
\begin{aligned}
&\frac1L\sum_{n\in I}|a_n-\zeta_a\overline{\chi_*(n)}|^2\\
&\quad=\frac1L\sum_{n\in I}|a_n|^2+1-2|x_a(\chi_*)|\\
&\quad\le2-2|x_a(\chi_*)|=o(1).
\end{aligned}
\tag{3.13}
$$

这正是式 (1.2) 所要求的同一个特征标 $\chi_*$ 和三个彼此独立的相位因子。定理得证。

∎

## 4 中心化能量的精确恒等式与障碍

本节的恒等式对每个素数 $p>2L$ 都成立，无需解析估计。对有界权函数 $a,b$，令

$$
\begin{aligned}
\mathcal{B}(y)&=\sum_{m,k\in I}a_mb_ke_p(ymk),\\
A_0&=D_a(\chi_0)D_b(\chi_0),
\end{aligned}
$$

$$
\begin{aligned}
E_h&=\sum_{y\in hI}|\mathcal{B}(y)|^2,\\
E_{\mathrm{full}}&=\sum_{y\ne0}|\mathcal{B}(y)|^2,\\
D_{ab}(h)&=\frac{N}{L^5}E_h-\frac{E_{\mathrm{full}}}{L^4}.
\end{aligned}
$$

乘以 $h\ne0$ 在 $I$ 上是单射，故 $E_h$ 也等于 $\sum_{n\in I}|\mathcal{B}(hn)|^2$。对非主特征标 $\chi$，定义

$$
\begin{aligned}
g_\chi&=\frac1{\sqrt p}\sum_{r\ne0}e_p(r)\overline{\chi(r)},\\
z_\chi&=g_\chi\chi(h)x_a(\chi)x_b(\chi),\\
\mathscr{B}(n)&=\sum_{\chi\ne\chi_0}z_\chi\chi(n).
\end{aligned}
$$

记

$$
\begin{aligned}
P_{ab}&=\sum_{\chi\ne\chi_0}|x_a(\chi)x_b(\chi)|^2,\\
\operatorname{Off}_{ab}(h)&=\frac{p}{NL}\sum_{n\in I}|\mathscr{B}(n)|^2-\frac pN P_{ab}.
\end{aligned}
$$

#### 命题 4.1 · 补全与中心化恒等式

对每个 $n\in\mathbb{F}_p^\times$，有

$$
\mathscr{B}(n)=\frac{N\mathcal{B}(hn)+A_0}{\sqrt p\,L^2},
\tag{4.1}
$$

$$
E_{\mathrm{full}}=\frac pN L^4P_{ab}+\frac{|A_0|^2}{N},
\tag{4.2}
$$

以及

$$
\begin{aligned}
\operatorname{Off}_{ab}(h)&=D_{ab}(h)\\
&\quad{}+\frac{2}{L^5}\Re\!\left(A_0\overline{\sum_{n\in I}\mathcal{B}(hn)}\right) +\frac{2|A_0|^2}{NL^4}.
\end{aligned}
\tag{4.3}
$$

这些恒等式也包括 $E_{\mathrm{full}}=0$ 的情形。固定 $a,b$，让 $h$ 遍历所有非零剩余类，则有

$$
\frac1N\sum_{h\ne0}D_{ab}(h)=0.
\tag{4.4}
$$

最后，若 $T$ 的两个分量取 $a,b$，余下一个分量取任意有界权函数 $f$，则

$$
\frac{NE_h}{L^5}\ge\frac{|T|^2}{Q_0^2}.
\tag{4.5}
$$

**证明**

作代换 $s=hr$，得到 $\overline{\chi(h^{-1}s)}=\chi(h)\overline{\chi(s)}$，从而 $c_\chi=(\sqrt p/N)g_\chi\chi(h)$。当 $n\ne0$ 时，去掉主特征标项后，由正交关系可得

$$
\sum_{r\ne0}e_p(hr)\sum_{\chi\ne\chi_0}\overline{\chi(r)}\chi(mkn) =Ne_p(hmkn)+1,
$$

乘以相应的权并求和即得式 (4.1)。当 $n=0$ 时，式 (4.1) 左端为零，而右端等于 $\sqrt p$（取 $a=b\equiv1$ 时）。

按乘积 $r=mk$ 在 $\mathbb{F}_p^\times$ 中的取值将有序对分组，记 $b'_r=\sum_{mk\equiv r\pmod p}a_mb_k$。加法和乘法的帕塞瓦尔恒等式分别给出 $p\sum_r|b'_r|^2$ 和 $N\sum_r|b'_r|^2$。于是

$$
\sum_{y\in\mathbb{F}_p}|\mathcal{B}(y)|^2=\frac pN\sum_{\chi}|D_a(\chi)D_b(\chi)|^2.
$$

减去 $|\mathcal{B}(0)|^2=|A_0|^2$，主特征标项剩下 $(p/N-1)|A_0|^2=|A_0|^2/N$，即得式 (4.2)。

由式 (4.1) 与 $\operatorname{Off}_{ab}$ 的定义得

$$
\begin{aligned}
\operatorname{Off}_{ab}(h)&=\frac{N}{L^5}E_h\\
&\quad{}+\frac{2}{L^5}\Re\!\left(A_0\overline{\sum_{n\in I}\mathcal{B}(hn)}\right) +\frac{|A_0|^2}{NL^4}-\frac pN P_{ab}.
\end{aligned}
$$

代入式 (4.2) 后，式 (4.3) 中的正项 $|A_0|^2/(NL^4)$ 出现了两次，一次来自平方展开，另一次来自消去 $P_{ab}$。

若 $E_{\mathrm{full}}=0$，则由式 (4.2) 必有 $P_{ab}=0$ 且 $A_0=0$。每个非零频率处的值都为零，且 $\mathcal{B}(0)=A_0=0$。因此无需除以能量，恒等式依然成立。

固定 $a,b$。对每个 $y\ne0$ 和每个 $n\in I$，恰有一个 $h\ne0$ 使得 $y=hn$。因此 $\sum_{h\ne0}E_h=LE_{\mathrm{full}}$，式 (4.4) 得证。无论将 $f$ 放在哪个位置，由对称性都有 $T=\sum_{n\in I}f_n\mathcal{B}(hn)$。由柯西–施瓦茨不等式及 $\sum_n|f_n|^2\le L$ 得 $|T|^2\le LE_h$，这与式 (4.5) 等价。

∎

#### 注 4.2 · 未中心化能量的障碍

对达到最大值的三元组，由命题 1.3 和式 (4.5) 可知，任取一对权函数都有 $NE_h/L^5\ge1$。沿任一由取到最大值的三元组组成的序列，这三项中的最小值也至少为 1。因此，即使选取能量最小的一对，也无法得到一致的 $o(1)$ 上界。恒等式 (4.3) 尚未解决一致上界 $\min_{ab}D_{ab}(h)\le o(1)$ 能否成立以及这一上界是否必要的问题。临界情形下另一个关于带符号高阶项的估计问题也仍未解决。

## 5 尚未解决的临界问题

当 $p\asymp L^{4/3}$ 时，是否有 $Q/Q_0\to1$？每个满足 $|T|/Q\to1$ 的三元组序列是否都有 $\Delta\to0$？命题 1.4 中上下界的指数还相差 $1/18$，这里的指数是就归一化后的 $M$ 而言。命题 4.1 给出了精确的有限恒等式，但尚未在带符号的和或中心化能量上给出一致的改进估计。定理 1.1 的端点 $\beta=9/7$ 同样不在已证范围内。

## 参考文献

[1] Bin Chen, Vishal Gupta, and Yung Chi Li, *Large Value Estimates for Dirichlet Polynomials with Characters and Zero Density of Dirichlet $L$-Functions*, [`arXiv:2507.08296v2`](https://arxiv.org/abs/2507.08296v2), 27 July 2026, Theorem 1.1, pp. 1–2, and §1.1.

[2] Bryce Kerr, *On the constant in the Pólya–Vinogradov inequality*, [`arXiv:1807.09573v1`](https://arxiv.org/abs/1807.09573v1), 25 July 2018, equation (1).

[3] Zikang Dong, Weijia Wang, Hao Zhang, and Shengbo Zhao, *Moments of orders two to four for character sums and zeta sums*, [`arXiv:2612.12677v2`](https://arxiv.org/abs/2612.12677v2), 16 December 2026, Theorem 1.3 and §4.4.

[4] Simon Macourt, Giorgis Petridis, Ilya D. Shkredov, and Igor E. Shparlinski, *Bounds of trilinear and trinomial exponential sums*, SIAM J. Discrete Math. **34** (2020), no. 4, 2124–2136. [`arXiv:2003.03493v1`](https://arxiv.org/abs/2003.03493v1), Theorem 6.1.

[5] Giorgis Petridis and Igor E. Shparlinski, *Bounds on trilinear and quadrilinear exponential sums*, J. Anal. Math. **138** (2019), 613–641. [`arXiv:1604.08469v4`](https://arxiv.org/abs/1604.08469v4), Theorem 1.1.

## Lean 4 验证说明

随附的 Lean 4.37.0 形式化工作在相应假设下验证了有限恒等式、下界以及缩放所揭示的障碍。区间形式的波利亚–维诺格拉多夫不等式已在随附的 CSLib Frontier 源码中证明。整个论证无需广义黎曼猜想。

外部输入为 `SATG.CGLAsymptoticStatement`，即定理 2.1 中对 $qT$ 设有阈值的大值估计。有界范围内的估计和时间参数为零的特例均已分别证明。声明 `SATG.Data.paper_main` 从这一输入推出式 (1.3) 的两种表述和共同特征标稳定性的两种表述。一般上界和式 (1.6) 的上界使用同一外部输入。此次形式化未涵盖定理 2.1 本身的证明。结论与声明对照表列出了对应的具体声明、证明路径和验证依据。端点情形及第 5 节中的问题仍然悬而未决。
