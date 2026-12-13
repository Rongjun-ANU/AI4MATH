# Bounded and Unbounded Homological Sum-Free Obstructions on Snarks: Four-Pole Saturation, Exact Blanuša Plateaux, Goldberg Linear Divergence, and Orthogonality with Oddness and Resistance

Gemini 4 Neon, GPT 6.3 Astra and Igniz

December 13, 2026

[简体中文](snark_sum_free_rank_bounds_CN.md) · [PDF](snark_sum_free_rank_bounds.pdf) · [LaTeX source](snark_sum_free_rank_bounds.tex) · [Lean theorem map](lean/README.md#reading-the-formal-statements)

[Interactive guide for beginners](interactive_guide_snark_sum_free_rank_bounds.html)

[Main results](#main-results) · [Census](#tab-census) · [Blanuša](#sec-3) · [Goldberg](#sec-4) · [Oddness and resistance](#sec-5) · [Open problem](#problem-goldberg) · [References](#references)

## Abstract

The homological sum-free rank $r_{\mathrm{sf}}(G)$ of a connected bridgeless non-$3$-edge-colorable cubic graph (snark) $G$ is the minimum dimension $r \ge 1$ of an $\mathbb{F}_2$-linear quotient $\phi : Z_1(G; \mathbb{F}_2) \to \mathbb{F}_2^r$ mapping the set $\mathcal{F}_2(G)$ of all $2$-factors of $G$ into a sum-free subset of $`\mathbb{F}_2^r \setminus \{0\}`$; equivalently, $r_{\mathrm{sf}}(G)$ is the critical number of the simple binary matroid represented by $`(\mathcal{F}_2(G) \cup \mathcal{F}_2(G)^{\oplus 3}) \setminus \{0\}`$ in its span. Building on our companion paper [[8](#ref-8)], we resolve the asymptotic dichotomy between bounded and unbounded homological sum-free rank across classical infinite snark families and prove complete two-way orthogonality with oddness and resistance.

First, we determine the exact homological sum-free rank of *both* infinite generalized Blanuša snark families: in the Paper I numbering (where $B^1_2$ has $20$ perfect matchings and $B^2_2$ has $19$, reversing Ghebleh's type numbering),

```math
\begin{gathered}
r_{\mathrm{sf}}(B^1_2) = 4, \quad r_{\mathrm{sf}}(B^1_k) = 5 \;\; (k \ge 3), \\
r_{\mathrm{sf}}(B^2_2) = 5, \quad r_{\mathrm{sf}}(B^2_k) = 6 \;\; (k \ge 3).
\end{gathered}
```

The universal upper bounds $r_{\mathrm{sf}}(G) \le 5$ and $r_{\mathrm{sf}}(G) \le 6$ hold for *every* bridgeless non-$3$-edge-colorable cubic graph containing the $18$-vertex $4$-pole fragment $F_{B^1}$ or $F_{B^2}$, respectively, via explicit local linear maps whose local images are inclusion-maximal aperiodic sum-free sets of sizes $9$ in $\mathbb{F}_2^5$ and $17$ in $\mathbb{F}_2^6$. The matching lower bounds for all $k \ge 3$ follow from a reflected-block pullback lemma ($r_{\mathrm{sf}}(B^i_k) \le r_{\mathrm{sf}}(B^i_{k+2})$ for $`i \in \{1, 2\}`$ and all $k \ge 2$) combined with verified exact base cases $k = 3, 4$ (and independently confirmed at $k = 5$).

Second, we prove that the canonical Goldberg snarks $G_k$ ($`|V(G_k)| = 8k`$) satisfy $`r_{\mathrm{sf}}(G_k) \ge k = |V(G_k)|/8 \to \infty`$ for all odd $k \ge 5$, via a $k$-dimensional subspace $U_6$ of internal $6$-cycles whose nonzero elements are universally saturated by $\mathcal{F}_2(G_k)^{\oplus 3}$, certified by the $10$ reachable odd nonzero-word products of two $64 \times 64$ boolean transfer matrices.

Third, a cyclic ring $R_m$ of $m \ge 2$ copies of $F_{B^1}$ ($`|V(R_m)| = 18m`$) yields cyclically $4$-edge-connected girth-$5$ snarks with $m \le \operatorname{res}(R_m) \le \operatorname{odd}(R_m)$ yet $r_{\mathrm{sf}}(R_m) \le 5$, contrasting with the Flower and Goldberg snarks ($\operatorname{odd} = \operatorname{res} = 2$, girth at least $5$, yet $r_{\mathrm{sf}} = \Theta(n)$).

Finally, we report an exact census starting at rank $1$ with full optimal-kernel image-size distributions across $15$ snarks and both $4$-poles.

<a id="sec-1"></a>

## 1. Introduction

A *snark* is a connected bridgeless cubic graph with no $3$-edge-coloring (Tait coloring); nontriviality conditions such as cyclic $4$-edge-connectivity and girth at least $5$ are often imposed and will be stated explicitly whenever assumed. Since a $3$-edge-coloring of a cubic graph $G$ is equivalent to a triple of $2$-factors $(F_1, F_2, F_3) \in \mathcal{F}_2(G)^3$ satisfying $F_1 \oplus F_2 \oplus F_3 = 0$ in the binary cycle space $Z_1(G; \mathbb{F}_2)$, a connected bridgeless cubic graph $G$ is non-$3$-edge-colorable if and only if $\mathcal{F}_2(G)$ is a *sum-free* subset of $Z_1(G; \mathbb{F}_2)$ (i.e., $0 \notin \mathcal{F}_2(G)$ and $F_1 \oplus F_2 \notin \mathcal{F}_2(G)$ for all $F_1, F_2 \in \mathcal{F}_2(G)$).

In [[8](#ref-8)], we introduced the *homological sum-free rank* $r_{\mathrm{sf}}(G)$ to measure the minimum dimension into which this sum-free obstruction can be linearly compressed.

<a id="def-rsf"></a>

#### Definition 1.1 · Homological sum-free rank [[8](#ref-8)]

Let $G$ be a connected bridgeless cubic graph with $2$-factor set $\mathcal{F}_2(G) \subset Z_1(G; \mathbb{F}_2)$. If $G$ is $3$-edge-colorable, then $\mathcal{F}_2(G)$ contains three complementary $2$-factors summing to $0$ (for instance, the three $2$-factors of $K_4$); every linear image preserves this zero-sum triple, so no finite sum-free quotient exists and we set $r_{\mathrm{sf}}(G) = \infty$ by convention.

When $G$ is non-$3$-edge-colorable, a linear map $\phi : Z_1(G; \mathbb{F}_2) \to \mathbb{F}_2^r$ is a *sum-free quotient* of $G$ if $\phi(\mathcal{F}_2(G))$ is a sum-free subset of $`\mathbb{F}_2^r \setminus \{0\}`$. Equivalently, writing $K = \ker(\phi)$, $\phi$ is a sum-free quotient if and only if

```math
K \cap \Big(\mathcal{F}_2(G) \cup \mathcal{F}_2(G)^{\oplus 3}\Big) = \emptyset,
```

where $`\mathcal{F}_2(G)^{\oplus 3} = \{F_1 \oplus F_2 \oplus F_3 : F_1, F_2, F_3 \in \mathcal{F}_2(G)\}`$. The *homological sum-free rank* $r_{\mathrm{sf}}(G)$ is the minimum integer $r \ge 1$ admitting a sum-free quotient $\phi : Z_1(G; \mathbb{F}_2) \to \mathbb{F}_2^r$.

<a id="rem-domain"></a>

#### Remark 1.2 · Domain invariance and binary matroid interpretation

Because every $2$-factor of a cubic graph on $n$ vertices has $n$ edges (hence even weight), we have $\mathcal{F}_2(G) \subseteq V := \mathrm{span}_{\mathbb{F}_2}(\mathcal{F}_2(G)) \subseteq Z_1^{\mathrm{even}}(G; \mathbb{F}_2) \subseteq Z_1(G; \mathbb{F}_2)$. For any non-bipartite connected cubic graph, $\dim Z_1(G; \mathbb{F}_2) = n/2 + 1$ and edge-weight parity is nonzero, so $\dim Z_1^{\mathrm{even}}(G; \mathbb{F}_2) = n/2$. Restricting a sum-free quotient to $V$ or $Z_1^{\mathrm{even}}(G; \mathbb{F}_2)$, or extending a quotient on $V$ by zero on a linear complement, leaves the minimum dimension $r_{\mathrm{sf}}(G)$ unchanged.

For a non-$3$-edge-colorable graph $G$, in binary matroid terminology [[2](#ref-2)], $r_{\mathrm{sf}}(G)$ is precisely the *critical number* of the simple binary matroid represented by the nonzero forbidden set $`\mathcal{B}(G) := (\mathcal{F}_2(G) \cup \mathcal{F}_2(G)^{\oplus 3}) \setminus \{0\}`$ inside $V = \mathrm{span}_{\mathbb{F}_2}(\mathcal{F}_2(G))$ (note that non-$3$-edge-colorability is essential here: for $K_4$, this matroid has critical number $2$ while Definition [1.1](#def-rsf) sets $r_{\mathrm{sf}}(K_4) = \infty$).

In our companion paper [[8](#ref-8)], we established the foundational behavior of $r_{\mathrm{sf}}(G)$:

- $r_{\mathrm{sf}}(G) = 1$ holds when $G$ contains a Petersen brick in its tight-cut decomposition; in particular, $r_{\mathrm{sf}}(P_{10}) = 1$ (intersection parity with any fixed pentagon of $P_{10}$ equals $1$ on all six $2$-factors).

- Every cyclically $4$-edge-connected snark other than $P_{10}$ satisfies $r_{\mathrm{sf}}(G) \ge 4$ (attained by the first Blanuša snark $B^1_2$ with $r_{\mathrm{sf}}(B^1_2) = 4$, while the second Blanuša snark satisfies $r_{\mathrm{sf}}(B^2_2) = 5$).

- The odd Flower Snarks $J_k$ ($k \ge 5$ odd, $`|V(J_k)| = 4k`$) satisfy full saturation $`r_{\mathrm{sf}}(J_k) = 2k = |V(J_k)|/2 \to \infty`$; for $k = 3$ ($n = 12$, girth $3$), Paper I notes that $54$ of the $63$ nonzero vectors are forbidden, and Table [1](#tab-census) below establishes the exact values $r_{\mathrm{sf}}(J_3) = 4$ and $6$ optimal kernels.

<a id="main-results"></a>

### 1.1 Blanuša Family Convention and Main Results

To avoid any ambiguity with the literature, we fix our Blanuša indexing explicitly. Label $P_{10}$ on $`\{0, \dots, 9\}`$ with outer $5$-cycle $(i, (i+1)\bmod 5)$, inner $5$-star $(5+i, 5+((i+2)\bmod 5))$, and spokes $(i, i+5)$ for $i = 0, \dots, 4$. Removing $e_1 = (0,1)$ and a second edge $e_2$ from $P_{10}$ defines two non-isomorphic $10$-vertex anchor blocks:

- **Family $B^1_k$ (Paper I ordering; Ghebleh type 2):** $e_2 = (7, 9)$, which has minimum endpoint distance $2$ in $P_{10}$ (line-graph distance $3$). At $k = 2$, $B^1_2$ has $20$ perfect matchings and $r_{\mathrm{sf}}(B^1_2) = 4$.

- **Family $B^2_k$ (Paper I ordering; Ghebleh type 1):** $e_2 = (2, 3)$, which has minimum endpoint distance $1$ in $P_{10}$ (line-graph distance $2$). At $k = 2$, $B^2_2$ has $19$ perfect matchings and $r_{\mathrm{sf}}(B^2_2) = 5$.

In Ghebleh [[3](#ref-3), Section 2, Figure 2] (following Watkins [[13](#ref-13)]), type 1 uses line-graph distance $2$ and type 2 uses line-graph distance $3$, which reverses the numbering above. We retain the Paper I ordering ($B^1_k$ first, $B^2_k$ second) consistently throughout this paper and both accompanying programs.

<a id="thm-blanusa"></a>

#### Theorem 1.3 · Exact generalized Blanuša plateaux and universal $4$-pole upper bounds

Let $F_{B^1}$ and $F_{B^2}$ denote the $18$-vertex $4$-pole fragments formed by joining the anchor $`A = P_{10} \setminus \{e_1, e_2\}`$ (with $e_2 = (7,9)$ for $F_{B^1}$ and $e_2 = (2,3)$ for $F_{B^2}$) to one $8$-vertex Petersen link block $`B = P_{10} \setminus \{0, 1\}`$.

**1.** *(Universal $4$-pole upper bounds.)* Every connected bridgeless non-$3$-edge-colorable cubic graph $G$ containing $F_{B^1}$ as an induced $4$-pole satisfies $r_{\mathrm{sf}}(G) \le 5$, with a quotient whose global image is contained in an inclusion-maximal aperiodic sum-free set of size $9$ in $\mathbb{F}_2^5$. Every such graph $G$ containing $F_{B^2}$ as an induced $4$-pole satisfies $r_{\mathrm{sf}}(G) \le 6$, with a quotient whose global image is contained in an inclusion-maximal aperiodic sum-free set of size $17$ in $\mathbb{F}_2^6$.

**2.** *(Exact plateaux for both generalized Blanuša families.)* For every $k \ge 3$,

```math
\begin{gathered}
r_{\mathrm{sf}}(B^1_2) = 4, \quad r_{\mathrm{sf}}(B^1_k) = 5 \quad (k \ge 3), \\
r_{\mathrm{sf}}(B^2_2) = 5, \quad r_{\mathrm{sf}}(B^2_k) = 6 \quad (k \ge 3).
\end{gathered}
```

<a id="thm-goldberg"></a>

#### Theorem 1.4 · Linear divergence of Goldberg snarks

Let $G_k$ ($k \ge 3$ odd, $`|V(G_k)| = 8k`$) be the canonical Goldberg snark [[5](#ref-5)]. For every odd $k \ge 5$, the $k$-dimensional subspace $U_6 = \mathrm{span}_{\mathbb{F}_2}(C_0^{(6)}, \dots, C_{k-1}^{(6)}) \subset Z_1^{\mathrm{even}}(G_k; \mathbb{F}_2)$ generated by the edge-disjoint internal $6$-cycles of the $k$ Goldberg blocks satisfies

```math
U_6 \setminus \{0\} \subset \mathcal{F}_2(G_k)^{\oplus 3}.
```

Consequently, every sum-free quotient of $G_k$ is injective on $U_6$, and

```math
r_{\mathrm{sf}}(G_k) \ge k = \frac{|V(G_k)|}{8} \longrightarrow \infty \qquad (\text{for all odd } k \ge 5).
```

For $k = 3$, both $G_3$ and the twisted Goldberg snark $TG_3$ [[4](#ref-4)] ($n = 24$, girth $3$) satisfy $r_{\mathrm{sf}}(G_3) = r_{\mathrm{sf}}(TG_3) = 10$.

<a id="thm-orthogonality"></a>

#### Theorem 1.5 · Two-way orthogonality with oddness and resistance

On cyclically $4$-edge-connected snarks of girth at least $5$, the homological sum-free rank $r_{\mathrm{sf}}(G)$ is completely orthogonal to both oddness $\operatorname{odd}(G)$ and resistance $\operatorname{res}(G)$:

**1.** For every integer $m \ge 2$, the cyclic ring $R_m$ of $m$ copies of $F_{B^1}$ is a cyclically $4$-edge-connected girth-$5$ snark on $18m$ vertices satisfying

```math
m \le \operatorname{res}(R_m) \le \operatorname{odd}(R_m) \qquad\text{and}\qquad r_{\mathrm{sf}}(R_m) \le 5.
```

**2.** Conversely, the odd Flower Snarks $J_k$ ($k \ge 5$ odd; girth $5$ for $k = 5$ and girth $6$ for $k \ge 7$) and the odd Goldberg snarks $G_k$ ($k \ge 5$ odd; exact girth $5$) are cyclically $4$-edge-connected snarks of girth at least $5$ satisfying

```math
\operatorname{odd}(G) = \operatorname{res}(G) = 2 \qquad\text{and}\qquad r_{\mathrm{sf}}(G) = \Theta(|V(G)|) \longrightarrow \infty.
```

<a id="sec-2"></a>

## 2. Exact Census Starting at Rank 1 and Image-Size Distributions

Our C++17 and Python programs enumerate sum-free quotient kernels in the factor span $V=\mathrm{span}_{\mathbb{F}_2}(\mathcal{F}_2(G))$. Both reject the instance if $0$ belongs to $\mathcal{B}=\mathcal{F}_2(G)\cup\mathcal{F}_2(G)^{\oplus 3}$, as it does for $K_4$. Otherwise they try target dimensions $r=1,2,\ldots$ in order.

Fix a basis $e_0,\ldots,e_{D-1}$ of $V$. At step $i$ let $K_i$ be the kernel on the span of the preceding basis vectors. If the next column is independent of the preceding columns, normalize it to the next standard unit vector. For each dependent choice $y$, take any vector $t$ in the preceding span with image $y$. The new part of the kernel is the coset $(e_i\oplus t)+K_i$, independent of the choice of $t$. Reject the choice if this coset meets $\mathcal B$.

For a fixed kernel, the successive prefix ranks determine the independent positions. Their normalization fixes a unique full-rank quotient with that kernel. Thus the search counts each admissible codimension-$r$ kernel exactly once, and the first successful $r$ is the minimum.

We also include both Loupekine snarks ($n = 22$, girth $5$): take three copies of $`P_{10} \setminus \{0, 1, 2\}`$, join the vertex formerly labeled $6$ in each copy to a single central vertex, and connect former vertices $(3, 7)$ of copy $t$ to $(4, 5)$ of copy $(t+1) \bmod 3$; swapping the two destinations on one seam yields Loupekine 2. Table [1](#tab-census) reports all $15$ snarks and both $4$-pole local spaces, including the new exact $k = 5$ rows ($D = 21$) and the complete quotient image-size distributions across all optimal kernels.

<a id="tab-census"></a>

**Table 1.** Exact homological sum-free rank $r_{\mathrm{sf}}$, optimal kernel count $K$, and full quotient image-size distribution (size with multiplicity) across $15$ snarks and both $4$-pole local spaces. Here $D = \dim \mathrm{span}(\mathcal{F}_2)$ and Avail $`= (2^D - 1) - |\mathcal{B} \setminus \{0\}|`$.

| Graph or $4$-pole | $n$ | Girth | $D$ | $\lvert\mathcal{F}_2\rvert$ | Avail | $r_{\mathrm{sf}}$ | $K$ | Image size (multiplicity) |
|:---|---:|---:|---:|---:|---:|---:|---:|:---|
| $P_{10}$ (Petersen) | 10 | 5 | 5 | 6 | 15 | **1** | 1 | 1 (1) |
| $J_3$ (Flower) | 12 | 3 | 6 | 8 | 9 | **4** | 6 | 5 (6) |
| $J_5$ (Flower) | 20 | 5 | 10 | 32 | 0 | **10** | 1 | 32 (1) |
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
| Twisted $TG_3$ | 24 | 3 | 12 | 50 | 242 | **10** | 398 | 44 (3), 47 (4), 48 (57), 49 (18), 50 (316) |
| $F_{B^1}$ (local $4$-pole) | 18 | — | 11 | 38 | 221 | **5** | 4 | 9 (4) |
| $F_{B^2}$ (local $4$-pole) | 18 | — | 11 | 38 | 205 | **6** | 6 | 17 (6) |

<a id="sec-3"></a>

## 3. Proof of Theorem 1.3: Local Certificates and Reflected-Block Pullback

### 3.1 Standard Indexing of $P_{10}$, $B$, $F_{B^1}$, $F_{B^2}$, and $B^i_k$

In the interleaved edge ordering of $P_{10}$ (for $i = 0, \dots, 4$: $(i, (i+1)\bmod 5)$, $(5+i, 5+((i+2)\bmod 5))$, $(i, i+5)$):

- The *anchor block* $`A = P_{10} \setminus \{e_1, e_2\}`$ has $10$ vertices and $13$ internal edges $A_0, \dots, A_{12}$ (retaining the interleaved order), with $e_1 = (0,1)$ and $e_2 = (7,9)$ (type 1) or $e_2 = (2,3)$ (type 2).

- The *link block* $`B = P_{10} \setminus \{0, 1\}`$ has $8$ vertices re-indexed $0, \dots, 7$ (corresponding to $2, \dots, 9$ of $P_{10}$) and $10$ internal edges $B_0, \dots, B_9$. Its ordered left attachment pair is $(2, 3)$ (originally $4, 5$) and its ordered right attachment pair is $(0, 4)$ (originally $2, 6$).

- For $k \ge 2$, the generalized Blanuša snark $B^i_k$ ($`i \in \{1, 2\}`$) joins $A$ and $k-1$ copies $B_0, \dots, B_{k-2}$ of $B$ in a ring via the link pairs

```math
\begin{gathered}
L_0 = \{(0, B_0.2),\, (1, B_0.3)\}, \\
M_j = \{(B_j.0, B_{j+1}.2),\, (B_j.4, B_{j+1}.3)\} \quad (0 \le j \le k - 3),
\end{gathered}
```

and $`R = \{(B_{k-2}.0, e_2^{(1)}),\, (B_{k-2}.4, e_2^{(2)})\}`$, where $e_2 = (e_2^{(1)}, e_2^{(2)})$.

- The $18$-vertex $4$-pole $F_{B^i}$ ($`i \in \{1, 2\}`$) consists of $A \cup R \cup B_{k-2}$ with four boundary half-edges $L_{0,a}, L_{0,b}$ at $(A.0, A.1)$ and $M_a, M_b$ at $(B_{k-2}.2, B_{k-2}.3)$.

### 3.2 Proof of Part 1 (Universal 4-Pole Upper Bounds and Scope of Local Images)

**Proof of Theorem [1.3](#thm-blanusa)(1).**

Let $G$ be any connected bridgeless non-$3$-edge-colorable cubic graph containing $F = F_{B^i}$ ($`i \in \{1, 2\}`$) as an induced $4$-pole with $4$-edge boundary $`\partial F = \{L_{0,a}, L_{0,b}, M_a, M_b\}`$. Since $`|V(F)| = 18`$ is even, every global perfect matching of $G$ meets $\partial F$ in an even number of edges, so the restriction of every global $2$-factor of $G$ to $E_{\mathrm{int}}(F) \cup \partial F$ ($29$ edges) belongs to the local $2$-factor set $\mathcal{F}_2^{\mathrm{loc}}(F)$ across the $8$ even-parity boundary states $`s \in \{0, 3, 5, 6, 9, 10, 12, 15\}`$, where the $4$-bit mask $s$ encodes the *perfect matching* on $(L_{0,a}, L_{0,b}, M_a, M_b)$ with low bit first (so the complementary $2$-factor carries mask $15 \oplus s$).

Direct enumeration yields $38$ local $2$-factors for each fragment, with boundary-state counts $(8, 4, 4, 4, 4, 4, 6, 4)$ for $F_{B^1}$ and $(8, 4, 4, 4, 4, 4, 7, 3)$ for $F_{B^2}$, each spanning an $11$-dimensional local space. Any $\mathbb{F}_2$-linear map $\Phi : \mathbb{F}_2^{29} \to \mathbb{F}_2^r$ supported on $E_{\mathrm{int}}(F) \cup \partial F$ extends by zero outside $E_{\mathrm{int}}(F) \cup \partial F$ to a map $\widetilde{\Phi} : Z_1(G; \mathbb{F}_2) \to \mathbb{F}_2^r$ whose global image $\widetilde{\Phi}(\mathcal{F}_2(G))$ is *contained in* $\Phi(\mathcal{F}_2^{\mathrm{loc}}(F))$.

Our exact solver (starting at $r = 1$, Table [1](#tab-census)) shows that the local $4$-pole sum-free rank is $5$ for $F_{B^1}$ ($4$ optimal kernels) and $6$ for $F_{B^2}$ ($6$ optimal kernels), witnessed by the explicit linear maps $\Phi_{B^1} : \mathbb{F}_2^{29} \to \mathbb{F}_2^5$ and $\Phi_{B^2} : \mathbb{F}_2^{29} \to \mathbb{F}_2^6$:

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

The local images $`I_1 = \Phi_{B^1}(\mathcal{F}_2^{\mathrm{loc}}(F_{B^1})) \subset \mathbb{F}_2^5 \setminus \{0\}`$ and $`I_2 = \Phi_{B^2}(\mathcal{F}_2^{\mathrm{loc}}(F_{B^2})) \subset \mathbb{F}_2^6 \setminus \{0\}`$ are sum-free of sizes $`|I_1| = 9`$ and $`|I_2| = 17`$. Both satisfy $I_i \cup (I_i \oplus I_i) = \mathbb{F}_2^{r_i}$ (inclusion-maximal) and have odd cardinality (hence aperiodic), matching the Davydov–Tombak bound $2^{r-2} + 1$ for *aperiodic inclusion-maximal* sum-free sets [[1](#ref-1), [10](#ref-10)]. The unrestricted non-hyperplane maxima are $`5\cdot 2^{r-4}\in\{10,20\}`$. For example, let $S$ consist of the four standard basis vectors of $\mathbb{F}_2^4$ and their sum. Deleting one point from the sum-free set $S\times\mathbb{F}_2^2$ gives an aperiodic set of size $19$ in $\mathbb{F}_2^6$ that can still be enlarged. Hence $r_{\mathrm{sf}}(G) \le 5$ (resp. $r_{\mathrm{sf}}(G) \le 6$) whenever $G$ contains $F_{B^1}$ (resp. $F_{B^2}$) as an induced $4$-pole. □

<a id="rem-strict"></a>

#### Remark 3.1 · Strict containment of global images

For an arbitrary graph $G$ containing $F_{B^i}$, the global image $\widetilde{\Phi}_{B^i}(\mathcal{F}_2(G))$ can be a *strict* subset of $I_i$. Indeed, closing $F_{B^i}$ by adding two adjacent vertices $p, q$ with $p$ joined to $(A.0, A.1)$ and $q$ joined to $(B.2, B.3)$ yields a simple bridgeless $20$-vertex cubic graph realizing only the $5$ boundary states $`\{0, 5, 6, 9, 10\}`$ ($24$ perfect matchings), on which $\widetilde{\Phi}_{B^1}$ and $\widetilde{\Phi}_{B^2}$ attain image sizes $`5 < 9`$ and $`9 < 17`$, respectively. For $k = 2$, the two pairs of half-edges of $F_{B^i}$ are identified directly, so the exact ranks $r_{\mathrm{sf}}(B^1_2) = 4$ and $r_{\mathrm{sf}}(B^2_2) = 5$ are taken directly from Table [1](#tab-census).

### 3.3 Proof of Part 2 (Reflected-Block Pullback Lemma and Both Exact Plateaux)

<a id="lem-pullback"></a>

#### Lemma 3.2 · Reflected-block pullback

For either anchor $`i \in \{1, 2\}`$ and every $k \ge 2$,

```math
r_{\mathrm{sf}}(B^i_k) \le r_{\mathrm{sf}}(B^i_{k+2}).
```

**Proof.**

Consider the reflection $j \mapsto (1 - j) \bmod 5$ on both rings of $P_{10}$ (sending $0 \leftrightarrow 1$, $2 \leftrightarrow 4$, $3 \mapsto 3$, $5 \leftrightarrow 6$, $7 \leftrightarrow 9$, $8 \mapsto 8$). This is an automorphism of $P_{10}$ exchanging the removed vertices $0$ and $1$, so it restricts to an automorphism of the $8$-vertex link block $`B = P_{10} \setminus \{0, 1\}`$. Under our re-indexing $v \mapsto v - 2$, this automorphism is the involution

```math
\rho = (0\;2)(3\;4)(5\;7) \in \mathrm{Aut}(B),
```

which swaps the ordered left attachment pair $(2, 3)$ and right attachment pair $(0, 4)$ entry by entry ($\rho(2) = 0$, $\rho(3) = 4$).

Fix any link block $B_{\mathrm{pos}}$ ($0 \le \mathrm{pos} \le k - 2$) in $B^i_k$, and form $B^i_{k+2}$ by replacing $B_{\mathrm{pos}}$ with three consecutive copies of $B$, reflecting the middle copy by $\rho$. Define a coordinate-copying linear map $T : \mathbb{F}_2^{E(B^i_k)} \to \mathbb{F}_2^{E(B^i_{k+2})}$ as follows: keep every edge coordinate outside $B_{\mathrm{pos}}$ and its two incident link pairs unchanged; if $B_{\mathrm{pos}}$ carries left link pair $L \in \mathbb{F}_2^2$, internal edge vector $X \in \mathbb{F}_2^{10}$, and right link pair $R \in \mathbb{F}_2^2$, assign the three replacement blocks the ordered patterns

```math
(L,\, X,\, R), \qquad (R,\, \rho X,\, L), \qquad (L,\, X,\, R).
```

At the two new internal seams, both incident blocks prescribe the identical $2$-bit vector ($R$ at the first seam and $L$ at the second), so $T$ is a well-defined $\mathbb{F}_2$-linear map. At every vertex of $B^i_{k+2}$, the triple of incident edge coordinates is a permutation of the incident triple at a vertex of $B^i_k$ (equivalently, this defines an $H$-coloring of $B^i_{k+2}$ by $B^i_k$; cf. Hakobyan–Mkrtchyan [[7](#ref-7), Lemma 1(c)]). Therefore $T$ maps every $2$-factor of $B^i_k$ to a valid $2$-factor of $B^i_{k+2}$, and preserves $Z_1^{\mathrm{even}}$: vertex parity is preserved at every vertex, and the edge-weight change is $`2|X| + |L| + |R| \equiv |L| + |R| \equiv 0 \pmod 2`$ since every cycle meets the $4$-edge boundary of $B_{\mathrm{pos}}$ evenly.

Now let $\psi : Z_1(B^i_{k+2}; \mathbb{F}_2) \to \mathbb{F}_2^r$ be any sum-free quotient of $B^i_{k+2}$. Then $\psi \circ T : Z_1(B^i_k; \mathbb{F}_2) \to \mathbb{F}_2^r$ maps $\mathcal{F}_2(B^i_k)$ into $\psi(\mathcal{F}_2(B^i_{k+2}))$, which is a sum-free subset of $`\mathbb{F}_2^r \setminus \{0\}`$. Hence $\psi \circ T$ is a sum-free quotient of $B^i_k$, proving $r_{\mathrm{sf}}(B^i_k) \le r$. Taking the minimum over $\psi$ yields $r_{\mathrm{sf}}(B^i_k) \le r_{\mathrm{sf}}(B^i_{k+2})$. □

**Proof of Theorem [1.3](#thm-blanusa)(2).**

For $k = 2$, Table [1](#tab-census) gives $r_{\mathrm{sf}}(B^1_2) = 4$ and $r_{\mathrm{sf}}(B^2_2) = 5$. For the base cases $`k \in \{3, 4\}`$, Table [1](#tab-census) establishes $r_{\mathrm{sf}}(B^1_3) = r_{\mathrm{sf}}(B^1_4) = 5$ and $r_{\mathrm{sf}}(B^2_3) = r_{\mathrm{sf}}(B^2_4) = 6$ (independently confirmed at $k = 5$ as well). By induction on odd $k \ge 3$ and even $k \ge 4$ separately using Lemma [3.2](#lem-pullback), we obtain $r_{\mathrm{sf}}(B^1_k) \ge 5$ and $r_{\mathrm{sf}}(B^2_k) \ge 6$ for all $k \ge 3$. Since $B^i_k$ contains $F_{B^i}$ as an induced $4$-pole for every $k \ge 3$, Part 1 supplies the matching upper bounds $r_{\mathrm{sf}}(B^1_k) \le 5$ and $r_{\mathrm{sf}}(B^2_k) \le 6$. □

As an implementation cross-check, both accompanying programs additionally verify the vertex-star condition and every individual $2$-factor lift across all $20$ replacement positions for $B^1_k$ and $B^2_k$ ($k = 2, 3, 4, 5$), totaling $5{,}952$ lifts with zero errors.

<a id="sec-4"></a>

## 4. Proof of Theorem 1.4: Linear Divergence of Goldberg Snarks

Recall the canonical Goldberg snark $G_k$ ($k \ge 3$ odd, $`|V(G_k)| = 8k`$) [[5](#ref-5)]. For each $i \in \mathbb{Z}_k$, block $B_i$ has $8$ vertices $`\{u_i, v_i, x_i, y_i, z_i, w_i, s_i, t_i\}`$ and $9$ internal edges

```math
E_{\mathrm{int}}(B_i) = \{u_i v_i,\, x_i y_i,\, x_i z_i,\, y_i w_i,\, z_i v_i,\, z_i t_i,\, v_i w_i,\, w_i s_i,\, s_i t_i\}.
```

Consecutive blocks $B_i$ and $B_{i+1}$ (indices modulo $k$) are joined by the $3$-edge *link set* $`E_{i,i+1} = \{t_i s_{i+1},\, y_i x_{i+1},\, u_i u_{i+1}\}`$. The twisted Goldberg snark $TG_k$ [[4](#ref-4), Figure 1] replaces the final link set $E_{k-1,0}$ by $`\{t_{k-1} x_0,\, y_{k-1} s_0,\, u_{k-1} u_0\}`$ (swapping the destinations of $t_{k-1}$ and $y_{k-1}$ while retaining $u_{k-1} u_0$). Each block $B_i$ contains the internal $6$-cycle

```math
C_i^{(6)} = (z_i - x_i - y_i - w_i - s_i - t_i - z_i) \in Z_1^{\mathrm{even}}(G_k; \mathbb{F}_2).
```

Since $C_0^{(6)}, \dots, C_{k-1}^{(6)}$ are edge-disjoint, they span the $k$-dimensional subspace

```math
U_6 = \mathrm{span}_{\mathbb{F}_2}\bigl(C_0^{(6)}, \dots, C_{k-1}^{(6)}\bigr) \subset Z_1^{\mathrm{even}}(G_k; \mathbb{F}_2).
```

**Proof of Theorem [1.4](#thm-goldberg).**

Let $`Z = \bigoplus_{i=0}^{k-1} b_i C_i^{(6)} \in U_6 \setminus \{0\}`$, represented by the nonzero binary word $`b = (b_0, \dots, b_{k-1}) \in \{0,1\}^k \setminus \{0^k\}`$ of odd length $k \ge 5$. For a single block $B_i$, let $`s_L \in \{0,1\}^3`$ (on $(s_i, x_i, u_i)$) and $`s_R \in \{0,1\}^3`$ (on $(t_i, y_i, u_i)$) denote the left and right link-set indicators of a local perfect matching $P$. Because $`|V(B_i)| = 8`$ is even, the parity $`\pi(P) := |s_L| \bmod 2 = |s_R| \bmod 2 \in \{0, 1\}`$ is conserved across every block. Direct enumeration yields exactly $22$ local perfect matchings ($12$ with $\pi = 0$ and $10$ with $\pi = 1$), realizing $21$ distinct $(s_L, s_R)$ pairs.

We restrict to triples $(P^{(1)}, P^{(2)}, P^{(3)})$ of local matchings with fixed parity signature $(0, 0, 1)$. Each parity class contains $4$ link-set states ($`\{000, 011, 101, 110\}`$ for $\pi = 0$; $`\{001, 010, 100, 111\}`$ for $\pi = 1$), giving a state space $\Omega$ of size $4^3 = 64$. A triple $(F_1, F_2, F_3) \in \mathcal{F}_2(G_k)^3$ satisfies $F_1 \oplus F_2 \oplus F_3 = Z$ if and only if on every link set $E_{i,i+1}$ the three matching indicators satisfy $s^{(1)} \oplus s^{(2)} \oplus s^{(3)} = 111_2$ (only $16$ of the $64$ triples in $\Omega$ satisfy this condition), and on every block $B_i$ the internal matching XOR satisfies

```math
P_i^{(1)} \oplus P_i^{(2)} \oplus P_i^{(3)} = E_{\mathrm{int}}(B_i) \oplus b_i C_i^{(6)}.
```

Define two $64 \times 64$ boolean transfer matrices $M_0, M_1$ over $\Omega$, setting $(M_\beta)_{\omega_L, \omega_R} = 1$ if and only if a parity-$(0,0,1)$ local matching triple transitions from $\omega_L$ to $\omega_R$ with $s_L^{(1)} \oplus s_L^{(2)} \oplus s_L^{(3)} = s_R^{(1)} \oplus s_R^{(2)} \oplus s_R^{(3)} = 111_2$ and internal XOR $E_{\mathrm{int}}(B_i) \oplus \beta C_i^{(6)}$. Direct construction gives $24$ nonzero entries in $M_0$ and $32$ nonzero entries in $M_1$. For any word $b = (b_0, \dots, b_{k-1})$, $Z \in \mathcal{F}_2(G_k)^{\oplus 3}$ holds whenever the boolean product $M(b) := M_{b_0} M_{b_1} \cdots M_{b_{k-1}}$ has a nonzero diagonal entry ($\mathrm{tr}_{\mathrm{bool}}(M(b)) = 1$).

Given any nonzero odd-length word $`b \in \{0,1\}^k \setminus \{0^k\}`$ ($k \ge 5$), cyclically rotate $b$ to a word $b'$ whose first letter is $1$ (in particular, whose length-$5$ prefix is nonzero). Because a closed walk on $\Omega$ can start at any of its vertices, $\mathrm{tr}_{\mathrm{bool}}(M(b)) = \mathrm{tr}_{\mathrm{bool}}(M(b'))$. Starting from the $31$ products $M(w)$ over $`w \in \{0,1\}^5 \setminus \{0^5\}`$ and closing on the right under the four length-$2$ products $`\{M_0^2, M_0 M_1, M_1 M_0, M_1^2\}`$ reaches *exactly $10$ distinct $64 \times 64$ boolean matrices* (note that these $10$ reachable odd nonzero-word products do not form a semigroup under ordinary multiplication, as $9$ of their $100$ pairwise products lie outside the set).

An independent closure starting from all $32$ length-$5$ words tracked by $`(\text{length parity},\, \text{has\_one})`$ under single-letter right multiplication by $M_0, M_1$ reaches the identical set of $10$ odd nonzero-word products. Every one of these $10$ matrices has a diagonal $1$.

Hence $`U_6 \setminus \{0\} \subset \mathcal{F}_2(G_k)^{\oplus 3}`$ for all odd $k \ge 5$. Any sum-free quotient $\phi : Z_1(G_k; \mathbb{F}_2) \to \mathbb{F}_2^r$ therefore satisfies $`\ker(\phi) \cap U_6 = \{0\}`$, forcing $`r \ge \dim_{\mathbb{F}_2} U_6 = k = |V(G_k)|/8`$. The exact $k = 3$ values $r_{\mathrm{sf}}(G_3) = r_{\mathrm{sf}}(TG_3) = 10$ are established in Table [1](#tab-census). □

<a id="sec-5"></a>

## 5. Proof of Theorem 1.5: Complete Two-Way Orthogonality

Recall that the *oddness* $\operatorname{odd}(G)$ of a bridgeless cubic graph $G$ is the minimum number of odd circuits in a $2$-factor of $G$, and the *resistance* $\operatorname{res}(G)$ is the minimum number of edges whose deletion leaves a $3$-edge-colorable subgraph [[12](#ref-12)]. Deleting one edge from each odd circuit of a minimum-$2$-factor, alternating two colors on the resulting paths and even circuits, and assigning the third color to the complementary perfect matching shows $\operatorname{res}(G) \le \operatorname{odd}(G)$.

**Proof of Theorem [1.5](#thm-orthogonality).**

#### Part 1 ($18m$-vertex ring construction $R_m$)

Following the Petersen-multipole ring construction of Lukoťka, Máčajová, Mazák, and Škoviera [[11](#ref-11), Sections 5 and 7, Figure 3] (which uses an endpoint-distance-$1$ anchor), we take $m \ge 2$ copies of our endpoint-distance-$2$ fragment $F_{B^1}$ and join their free pairs cyclically, connecting $(B.2, B.3)$ of each link block to $(A.0, A.1)$ of the next anchor. The resulting simple cubic graph $R_m$ has $18m$ vertices and alternates between $10$-vertex anchor blocks $A$ and $8$-vertex link blocks $B$ across $2$-edge interfaces.

**1.** *Block bridgelessness.* Every $3$-edge cut of $P_{10}$ isolates a single vertex: a smaller shore of size $`s \in \{2, 3, 4\}`$ induces a forest (by girth $5$) and thus has at least $3s - 2(s - 1) = s + 2 \ge 4$ boundary edges, while a shore of size $5$ induces at most $5$ edges (at most one $5$-cycle) and has at least $15 - 10 = 5$ boundary edges. Consequently, deleting two independent edges from $P_{10}$ cannot create a bridge in $A$, and $B$ has a spanning $8$-cycle; thus both $A$ and $B$ are connected and bridgeless.

**2.** *Cyclic $4$-edge-connectivity.* Any edge cut $C$ of size $`|C| \le 3`$ splits at most one block (since splitting a bridgeless block costs at least $2$ internal edges). If $C$ splits no block, then any nonempty proper segment of the ring has at least $4$ crossing edges across its two bounding $2$-edge interfaces. Otherwise, all remaining whole blocks lie on one side of $C$ (as the path of whole blocks cannot afford an additional crossing pair), so the opposite shore $U$ lies entirely inside one block. If $U \subset V(B)$, its cut size in $R_m$ equals its cut size in $P_{10}$ (with $`\{0, 1\} \cap U = \emptyset`$). If $U \subset V(A)$, its cut size in $R_m$ equals its cut size in $P_{10}$ plus twice the number of deleted edges ($e_1, e_2$) with both endpoints in $U$. In either case, $`|C| \le 3`$ forces $`|U| = 1`$ (a shore missing a single vertex of $A$ already contains an entire deleted edge and costs at least $5$, while a full anchor costs $4$). Hence $R_m$ is cyclically $4$-edge-connected.

**3.** *Girth $5$.* Each block has girth at least $5$. No two interface edges share an endpoint. A cycle using at least three interface edges therefore has length at least $6$. A cycle using exactly two must return across the same interface because the ring has $2m\ge4$ blocks. The paths between the two ports in the adjacent blocks have lengths at least $4$ in $A$ and at least $3$ in $B$ by the girth of $P_{10}$. A single interface edge cannot close a cycle. The pentagon $(0,4,3,8,5,0)$ survives in $A$, so the girth of $R_m$ is exactly $5$.

**4.** *Resistance, oddness, and sum-free rank.* Each copy of $F_{B^1}$ is non-$3$-edge-colorable even with free half-edges: a $3$-edge-coloring would partition its edges into three local perfect matchings whose complementary local $2$-factors XOR to $0$, contradicting the existence of the sum-free local map $\Phi_{B^1}$. Deleting only external edges incident to $F_{B^1}$ cannot remove this obstruction, since at each distinct port vertex any missing half-edge can be assigned the unique color missing from its two internal incident edges. Hence any edge set whose deletion renders $R_m$ $3$-edge-colorable must contain at least one internal edge from each of the $m$ disjoint copies of $F_{B^1}$, giving $m \le \operatorname{res}(R_m) \le \operatorname{odd}(R_m)$. On the other hand, since $R_m$ contains $F_{B^1}$ as an induced $4$-pole, Theorem [1.3](#thm-blanusa)(1) yields $r_{\mathrm{sf}}(R_m) \le 5$ for all $m \ge 2$.

#### Part 2 (Low oddness and resistance with linear sum-free rank)

For odd $k \ge 5$, the Flower Snarks $J_k$ are cyclically $4$-edge-connected with girth $5$ for $k = 5$ and girth $6$ for $k \ge 7$ [[6](#ref-6), Sections 3.2 and 5.2], and satisfy $`r_{\mathrm{sf}}(J_k) = 2k = |V(J_k)|/2`$ [[8](#ref-8)].

For the Goldberg snarks $G_k$ ($k \ge 5$ odd), each block contains the $5$-cycle $(x_i, y_i, w_i, v_i, z_i, x_i)$ and no $3$- or $4$-cycle; any cycle meeting a link set either returns across a different link (whose two ports on each side are non-adjacent, giving length $\ge 6$) or traverses all $k \ge 5$ link sets, so $G_k$ has exact girth $5$.

For cyclic $4$-edge-connectivity, observe that the three tracks through each block use $x_i y_i$, $s_i t_i$, and $u_i$, while the remaining $7$ internal edges $`\{uv, vz, vw, zx, zt, wy, ws\}`$ form a spanning tree $T_i$ with leaves $`\{x, y, s, t, u\}`$. Any edge cut $C$ of size $`|C| \le 3`$ splits at most $3$ blocks, leaving at least $2$ whole blocks for $k \ge 5$, which must all lie on one side (since opposite whole blocks require $3$ crossings on each arc).

Put all whole blocks on the opposite shore from $U$. Each track met by $U$ costs at least two cut edges, since that track visits a whole block outside $U$. If $U$ meets no track, it induces a forest. Otherwise $U$ meets exactly one track and at most one tree edge crosses. Each block met by $U$ costs at least one tree edge because its tree $T_i$ spans the block and no whole block lies in $U$; hence $U$ lies in a single block $B_i$. Cutting an internal edge of $T_i$ leaves vertices of at least two tracks on each side, so the crossing tree edge must be pendant, and only its singleton side can meet just one track. Hence $G_k$ is cyclically $4$-edge-connected.

By Jin and Steffen [[9](#ref-9), Proposition 3.5], both $J_k$ and $G_k$ satisfy $\operatorname{odd}(G) = 2$. Since $\operatorname{res}(G) \le \operatorname{odd}(G) = 2$ and $\operatorname{res}(G) = 1$ is impossible in any cubic snark (by parity, the two endpoints of a single deleted edge would have the same missing color, extending the $3$-edge-coloring to $G$), we obtain $\operatorname{odd}(G) = \operatorname{res}(G) = 2$. Combining Theorem [1.4](#thm-goldberg) with the trivial upper bound $`r_{\mathrm{sf}}(G_k) \le \dim Z_1^{\mathrm{even}}(G_k) = |V(G_k)|/2`$ gives $`r_{\mathrm{sf}}(G_k) = \Theta(|V(G_k)|)`$. □

<a id="sec-6"></a>

## 6. Concluding Remarks and Open Problem

The local maps give uniform upper bounds for all graphs containing these fragments. The reflected-block pullback (Lemma [3.2](#lem-pullback)) and the two parity bases make the bounds sharp for the generalized Blanuša families from $k = 3$ onward. In contrast, cyclic $3$-edge-link snark families such as $J_k$ and $G_k$ delocalize parity constraints around the ring and force $r_{\mathrm{sf}}(G) = \Theta(n)$ despite having minimum possible oddness and resistance.

<a id="problem-goldberg"></a>

#### Open Problem 6.1

Does the odd-index asymptotic slope $`\lim_{k \to \infty,\; k \text{ odd}} r_{\mathrm{sf}}(G_k) / |V(G_k)|`$ exist for the Goldberg snarks $G_k$, and if so, what is its value? Theorem [1.4](#thm-goldberg) establishes the bounds $`\frac{1}{8} \le \liminf r_{\mathrm{sf}}(G_k)/|V(G_k)| \le \limsup r_{\mathrm{sf}}(G_k)/|V(G_k)| \le \frac{1}{2}`$, while $G_3$ attains $r_{\mathrm{sf}}(G_3) = 10 = D(G_3) - 2$.

### Reproducibility

The C++17 engine [`snark_sum_free_rank_bounds_engine.cpp`](snark_sum_free_rank_bounds_engine.cpp) and the Python verifier [`verify_snark_sum_free_rank_bounds.py`](verify_snark_sum_free_rank_bounds.py) use only their standard libraries. Both reject $K_4$, reproduce the rank and kernel census with the full image-size distributions for the $15$ snarks and two $4$-poles in Table [1](#tab-census), and check both local maps and their $(p,q)$-closures. Each program checks all $5{,}952$ lifts at $20$ positions, computes both Goldberg closures, and finds that $9$ of the $100$ pairwise products leave the set. Both also confirm that $R_2$ has girth $5$, $192$ perfect matchings and a $9$-element sum-free image under $\Phi_{B^1}$.

The C++ engine additionally checks all graph girths in Table [1](#tab-census) and the cyclic edge-connectivity of $R_2$. Among the $26{,}289$ sets of one, two or three edges, exactly $36$ disconnect $R_2$, each isolating a single vertex. Deleting the four edges between the two fragments separates two cyclic components of order $18$. The Python verifier requires assertions to be enabled.

<a id="references"></a>

## References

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
