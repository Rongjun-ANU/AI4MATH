# Homological Sum-Free Obstructions to Tait Colorings of Snarks on Surfaces

Gemini 4 Neon, GPT 6.3 Astra and Igniz

December 10, 2026

[简体中文](homological_snark_obstructions_CN.md) · [PDF](homological_snark_obstructions.pdf) · [LaTeX source](homological_snark_obstructions.tex) · [Lean theorem map](lean/README.md#manuscript-statements) · [Interactive guide](interactive_guide_homological_snark_obstructions.html)

## Abstract

When the Petersen graph $P_{10}$ is embedded in the real projective plane $\mathbb{R}P^2$ as the hemi-dodecahedron, all six of its $2$-factors represent the unique nonzero homology class $1 \in H_1(\mathbb{R}P^2;\mathbb{F}_2)$, yielding a two-line topological proof that $P_{10}$ admits no Tait coloring ($3$-edge-coloring): a sum-free subset cannot contain three classes summing to $0$. Motivated by recent classifications of projective-planar and toroidal snarks, we investigate when the $2$-factor homology image $\mathcal{H}_{2,\iota}(G,\Sigma) \subseteq H_1(\Sigma;\mathbb{F}_2)$ of a connected bridgeless cubic graph $G$ mapped into a closed surface $\Sigma$ can be sum-free. We establish three main results.

First, combining the cubic specialization of Lovász's Matching Lattice Theorem (1987) with tight-cut rigidity in cubic graphs and the affine-hyperplane structure of sum-free subsets of $\mathbb{F}_2^r$ ($r\le 3$), we prove a universal low-genus *No-Go Theorem*: no cyclically $4$-edge-connected snark $G \not\cong P_{10}$ admits a continuous map (in particular, any embedding) into $S^2$, $\mathbb{R}P^2$, the torus $T^2$, the Klein bottle $K$, or $N_3$ ($\beta_1(\Sigma;\mathbb{F}_2)\le 3$) with sum-free $\mathcal{H}_{2,\iota}(G,\Sigma)$. Moreover, for any connected bridgeless cubic graph $G$, $\mathcal{F}_2(G)$ lies in an affine hyperplane avoiding $0$ (equivalently, $r_{\mathrm{sf}}(G)=1$ when $G$ is non-$3$-edge-colorable) if and only if its tight-cut decomposition contains a Petersen brick, demonstrating via $P_{10}\oplus_2 P_{10}$ that $2$-edge-connectivity alone does not suffice.

Second, we define the algebraic sum-free rank $r_{\mathrm{sf}}(G)$ and prove that on the infinite family of Flower snarks $J_k$ ($k\ge 5$ odd, $`|V(J_k)|=4k`$), the forbidden set $\mathcal{F}_2(J_k)\cup \mathcal{F}_2(J_k)^{\oplus 3}$ saturates $`100\%`$ of the nonzero even cycle space $`Z_1^{\mathrm{even}}(J_k;\mathbb{F}_2)\setminus\{0\}`$. Our proof reduces saturation to a finite $27\times 27$ boolean transfer-matrix semigroup whose odd-length closure for $k\ge 5$ has exactly $316$ nonzero-word matrices, all with positive twisted trace (whereas $k=3$ covers only $54/63$). Consequently, $`r_{\mathrm{sf}}(J_k) = \dim Z_1(J_k)-1 = 2k = |V(J_k)|/2 \to \infty`$, and no cellular embedding of $J_k$ with $F\ge 3$ faces on any closed surface can yield a sum-free $\mathcal{H}_{2,\iota}(J_k,\Sigma)$.

Third, at the critical threshold $r=4$ where non-hyperplane sum-free sets first appear (uniquely of size $5$ up to $\mathrm{GL}(4,\mathbb{F}_2)$), we uncover a sharp algebraic-versus-geometric separation on the two $18$-vertex Blanuša snarks: Blanuša 1 ($`|\mathrm{Aut}|=8`$, $20$ two-factors) achieves the algebraic minimum $r_{\mathrm{sf}}(B_1)=4$ via two codimension-$4$ kernels in $\mathrm{span}(\mathcal{F}_2(B_1))$ (yielding $32$ extensions in $Z_1(B_1;\mathbb{F}_2)$), yet admits $0/432$ sum-free orientable embeddings on $\Sigma_2$ and $0$ sum-free cellular realizations on $N_4$, first becoming sum-free at orientable genus $g=3$ ($24/17{,}296$ rotations, forming five $\mathrm{Aut}(B_1)$-orbits of sizes $4,4,4,4,8$); Blanuša 2 ($`|\mathrm{Aut}|=4`$, $19$ two-factors) has exact rank $r_{\mathrm{sf}}(B_2)=5$ and $0/18{,}608$ sum-free embeddings at $g=3$, first succeeding at $g=4$ ($11{,}506/85{,}760$). Exact isomorphism deduplication across six larger Isaacs dot-product families ($185$ distinct snarks on $26\le n\le 30$ vertices) finds zero $r_{\mathrm{sf}}=4$ graphs, whereas a $20$-vertex cyclically $4$-edge-connected girth-$5$ witness from the House of Graphs catalogue attains $r_{\mathrm{sf}}=4$ yet admits no sum-free cellular embedding at $\beta_1=4$ by face-length bounds. The accompanying Python and C++17 programs reproduce Tables [1](#tab-named)–[3](#tab-blanusa-orient), the $20$-vertex witness calculation, and the Flower-snark transfer-matrix computation.

## 1. Introduction

Throughout this paper, all graphs are finite, connected, and loopless (and simple, except where parallel edges arise transiently in tight-cut contractions). A *Tait coloring* (proper $3$-edge-coloring) of a bridgeless cubic graph $G=(V,E)$ partitions $E(G)$ into three perfect matchings $M_1,M_2,M_3$, equivalently yielding three $2$-factors $F_i = E(G)\setminus M_i$ whose $\mathbb{F}_2$-sum in the cycle space $Z_1(G;\mathbb{F}_2)$ vanishes:

<a id="eq-tait-sum"></a>

$$
F_1 \oplus F_2 \oplus F_3 = \emptyset. \tag{1}
$$

Non-$3$-edge-colorable bridgeless cubic graphs are the obstructions to Tait's formulation of the Four Color Theorem; cyclically $4$-edge-connected cubic graphs of girth at least $5$ with chromatic index $4$ are called *nontrivial snarks*.

When the Petersen graph $P_{10}$ is embedded in the real projective plane $\mathbb{R}P^2$ as the hemi-dodecahedron, its dual is $K_6$; every mod-$2$ facial boundary sum corresponds to an edge cut of $K_6$, whose cardinality $`s(6-s)\in\{0,5,8,9\}`$ cannot equal $10$. Because each of the six $2$-factors of $P_{10}$ has $10$ edges, none is null-homologous, so every $2$-factor maps to $1\in H_1(\mathbb{R}P^2;\mathbb{F}_2)\cong\mathbb{F}_2$. Equivalently, since two disjoint essential loops in $\mathbb{R}P^2$ would have mod-$2$ self-intersection $1$, each complementary pair of pentagons comprises one facial (contractible, class $0$; a size-$5$ cut isolating a single vertex of $K_6$) and one essential (class $1$) $5$-cycle. Thus the image of $\mathcal{F}_2(P_{10})$ under $`\iota_*\colon Z_1(P_{10};\mathbb{F}_2)\to H_1(\mathbb{R}P^2;\mathbb{F}_2)`$ is the singleton $`\{1\}`$. Since $1+1+1 = 1 \neq 0$ in $\mathbb{F}_2$, equation [(1)](#eq-tait-sum) cannot hold even after passing to homology.

Recent advances in topological graph theory have sharpened the classification of low-genus snarks: Inoue, Kawarabayashi, Miyashita, Mohar, and Sonobe [[10](#ref-10)] proved that $P_{10}$ is the unique nontrivial snark embeddable in $\mathbb{R}P^2$ (with Kidner, Steffen, and Yu [[13](#ref-13)] establishing $r$-edge-colorability for projective-planar $r$-graphs without Petersen minors for $r=4,5$), and subsequently [[11](#ref-11), Theorem 1.3] proved the toroidal case of Grünbaum's 1968 conjecture (whose all-surfaces version fails at genus $5$), classifying all nontrivial toroidal snarks as $P_{10}$ together with the Blanuša-H and Blanuša-V families obtained by iterated Isaacs dot products of copies of $P_{10}$. This raises a natural topological question:

> **Guiding question**
>
> Does the two-line $\mathbb{F}_2$-homological sum-free proof of non-$3$-edge-colorability for $P_{10}$ on $\mathbb{R}P^2$ extend to any other nontrivial snark on the torus $T^2$, the Klein bottle $K$, or higher-genus surfaces $\Sigma$?

We show that the answer is a decisive *no* for all surfaces with $\beta_1(\Sigma;\mathbb{F}_2)\le 3$, and that even on higher-genus surfaces the homological obstruction rank can grow linearly to the theoretical maximum.

### 1.1 Summary of Main Results

For any connected cubic graph $G$, let $\mathcal{F}_2(G)\subset Z_1(G;\mathbb{F}_2)$ denote the set of all $2$-factors of $G$, and for any continuous map (in particular, any embedding) $\iota\colon G\to \Sigma$ into a closed surface $\Sigma$, write

$$
\mathcal{H}_{2,\iota}(G,\Sigma) \mathrel{:=} \{\iota_*[F] \in H_1(\Sigma;\mathbb{F}_2) : F \in \mathcal{F}_2(G)\}
$$

(abbreviated $\mathcal{H}_2(G,\Sigma)$ when $\iota$ is clear from context). A subset $S\subseteq \mathbb{F}_2^r$ is *sum-free* if there exist no $a,b,c\in S$ (not necessarily distinct) with $a+b+c=0$ (equivalently $a+b=c$; in particular $0\notin S$). If $\mathcal{H}_{2,\iota}(G,\Sigma)$ is sum-free, then [(1)](#eq-tait-sum) is obstructed purely at the level of $H_1(\Sigma;\mathbb{F}_2)$.

**Definition 1.1 (Algebraic Sum-Free Rank)**

For a non-$3$-edge-colorable connected bridgeless cubic graph $G$, its *algebraic sum-free rank* $r_{\mathrm{sf}}(G)$ is the minimum integer $r\ge 1$ for which there exists an $\mathbb{F}_2$-linear map $\phi\colon Z_1(G;\mathbb{F}_2)\to\mathbb{F}_2^r$ such that $\phi(\mathcal{F}_2(G))$ is sum-free.

Since every non-$3$-edge-colorable bridgeless cubic graph $G$ has no three $2$-factors summing to $0$ in $Z_1(G;\mathbb{F}_2)$ (Lemma [2.1](#lem-snark-z1)), $r_{\mathrm{sf}}(G)$ is well-defined and satisfies $`1 \le r_{\mathrm{sf}}(G) \le \dim Z_1(G;\mathbb{F}_2) = |E|-|V|+1`$. Moreover, every such $G$ is non-bipartite (bipartite cubic graphs are $3$-edge-colorable by König's theorem), so the *even cycle space* $`Z_1^{\mathrm{even}}(G;\mathbb{F}_2) \mathrel{:=} \{Z\in Z_1(G;\mathbb{F}_2) : |Z|\equiv 0\pmod 2\}`$ has codimension $1$ in $Z_1(G;\mathbb{F}_2)$. Because every $2$-factor has even cardinality $`|V(G)|`$, $\mathcal{F}_2(G)\subseteq Z_1^{\mathrm{even}}(G;\mathbb{F}_2)$ and therefore $`r_{\mathrm{sf}}(G) \le \dim Z_1(G;\mathbb{F}_2) - 1 = |V(G)|/2`$.

**1.** **Low-Genus No-Go and Brick Characterization (Theorem [3.1](#thm-nogo)).** For a connected bridgeless cubic graph $G$, $\mathcal{F}_2(G)$ lies in an affine hyperplane of $Z_1(G;\mathbb{F}_2)$ avoiding $0$ (equivalently, $r_{\mathrm{sf}}(G)=1$ when $G$ is non-$3$-edge-colorable) if and only if its tight-cut decomposition contains a Petersen brick. In particular, every cyclically $4$-edge-connected snark $G\not\cong P_{10}$ satisfies $r_{\mathrm{sf}}(G)\ge 4$ and therefore admits *no* continuous map into $S^2$, $\mathbb{R}P^2$, $T^2$, $K$, or $N_3$ ($0\le \beta_1(\Sigma;\mathbb{F}_2)\le 3$) with sum-free $\mathcal{H}_{2,\iota}(G,\Sigma)$. The $2$-edge-sum $P_{10}\oplus_2 P_{10}$ shows that $2$-edge-connectivity alone does not prevent $r_{\mathrm{sf}}=1$.

**2.** **Maximal Saturation and Linear Divergence on Flower Snarks (Theorem [4.1](#thm-flower)).** For every odd $k\ge 5$, the Flower snark $J_k$ ($`|V|=4k`$) satisfies complete even-cycle saturation:

$$
\mathrm{Forb}(J_k) \mathrel{:=} \mathcal{F}_2(J_k) \cup \mathcal{F}_2(J_k)^{\oplus 3} = Z_1^{\mathrm{even}}(J_k;\mathbb{F}_2)\setminus\{0\}.
$$

Hence $`r_{\mathrm{sf}}(J_k) = \dim Z_1(J_k)-1 = 2k = |V(J_k)|/2 \to \infty`$, achieving the absolute upper bound. Geometrically, no cellular embedding of $J_k$ with $F\ge 3$ faces on any orientable or non-orientable closed surface can yield a sum-free $\mathcal{H}_{2,\iota}(J_k,\Sigma)$.

**3.** **Sharp Algebraic-Geometric Separation at $r=4$ (Theorem [5.1](#thm-blanusa) and Section [5](#sec-r4)).** On the two $18$-vertex Blanuša snarks, Blanuša 1 ($`|\mathrm{Aut}|=8`$, $20$ two-factors) achieves $r_{\mathrm{sf}}(B_1)=4$ via two codimension-$4$ kernels in $\mathrm{span}(\mathcal{F}_2)$, yet admits $0/432$ sum-free orientable embeddings on $\Sigma_2$ and $0$ sum-free cellular realizations on $N_4$, first achieving sum-free homology at orientable genus $g=3$ ($24/17{,}296$ rotations, decomposing into five $\mathrm{Aut}(B_1)$-orbits of sizes $4,4,4,4,8$). Blanuša 2 ($`|\mathrm{Aut}|=4`$, $19$ two-factors) has exact rank $r_{\mathrm{sf}}(B_2)=5$ and $0/18{,}608$ sum-free embeddings at $g=3$, first succeeding at $g=4$ ($11{,}506/85{,}760$). Exact isomorphism deduplication across six larger Isaacs dot-product families ($185$ distinct snarks on $26\le n\le 30$ vertices) yields zero $r_{\mathrm{sf}}=4$ graphs, while a $20$-vertex cyclically $4$-edge-connected girth-$5$ witness from the House of Graphs catalogue attains $r_{\mathrm{sf}}=4$ yet admits no sum-free cellular embedding at $\beta_1=4$.

## 2. Cycle Space, Matching Lattices, and Sum-Free Hyperplane Rigidity

We begin by recording three foundational results linking $2$-factors, Lovász's Matching Lattice Theorem, and sum-free sets in $\mathbb{F}_2^r$.

<a id="lem-snark-z1"></a>

**Lemma 2.1 ($Z_1$ Sum-Freeness Characterizes Non-$3$-Edge-Colorability)**

A connected bridgeless cubic graph $G$ is non-$3$-edge-colorable if and only if $\mathcal{F}_2(G)$ is sum-free in $Z_1(G;\mathbb{F}_2)$.

**Proof**

If $G$ has a Tait coloring with color classes $M_1,M_2,M_3$, then $F_i=E\setminus M_i\in\mathcal{F}_2(G)$ satisfy $F_1\oplus F_2\oplus F_3=\emptyset$. Conversely, suppose $F_1,F_2,F_3\in\mathcal{F}_2(G)$ satisfy $F_1\oplus F_2\oplus F_3=\emptyset$, and let $M_i=E\setminus F_i$ be the complementary perfect matchings. Every edge lies in $0$ or $2$ of $`\{F_1,F_2,F_3\}`$, hence in $3$ or $1$ of $`\{M_1,M_2,M_3\}`$. At any vertex $v$, $\sum_{i=1}^3\deg_{M_i}(v)=3$; if some incident edge belonged to all three $M_i$, the remaining two edges at $v$ would belong to none, contradicting the parity condition. Thus every edge belongs to exactly one $M_i$, so $(M_1,M_2,M_3)$ is a Tait coloring.  ◻

Define the *forbidden set* of a non-$3$-edge-colorable cubic graph $G$ by

$$
\mathrm{Forb}(G) \mathrel{:=} \mathcal{F}_2(G) \cup \{F_1\oplus F_2\oplus F_3 : F_1,F_2,F_3\in\mathcal{F}_2(G)\} \subseteq Z_1^{\mathrm{even}}(G;\mathbb{F}_2)\setminus\{0\}.
$$

(Taking $F_1=F_2$ already recovers $\mathcal{F}_2(G)$, so $\mathrm{Forb}(G)$ is the set of all triple $\mathbb{F}_2$-sums of not-necessarily-distinct $2$-factors.) A linear map $\phi\colon Z_1(G;\mathbb{F}_2)\to\mathbb{F}_2^r$ produces a sum-free image $\phi(\mathcal{F}_2(G))$ if and only if $\ker(\phi)\cap\mathrm{Forb}(G)=\emptyset$. In particular, for any cellular embedding $\iota\colon G\hookrightarrow\Sigma$ with facial boundary space $B_1(G,\Sigma)\subseteq Z_1(G;\mathbb{F}_2)$, the homology image $\mathcal{H}_{2,\iota}(G,\Sigma)$ is sum-free if and only if $B_1(G,\Sigma)\cap\mathrm{Forb}(G)=\emptyset$. In matroid-theoretic terms, $r_{\mathrm{sf}}(G)$ equals the *critical number* of the binary matroid represented by $\mathrm{Forb}(G)\subset Z_1(G;\mathbb{F}_2)$ (see Geelen and Nelson [[9](#ref-9)]), since restricting a kernel to $\mathrm{span}(\mathrm{Forb}(G))$ and extending across a complementary subspace preserves the minimum codimension.

<a id="lem-f2-hyp"></a>

**Lemma 2.2 ($\mathbb{F}_2^r$ Sum-Free Hyperplane Rigidity)**

For every $`r\in\{1,2,3\}`$, every sum-free subset $S\subseteq\mathbb{F}_2^r$ is contained in an affine hyperplane $`\{x\in\mathbb{F}_2^r : \ell(x)=1\}`$ avoiding $0$, for some nonzero linear functional $\ell\colon\mathbb{F}_2^r\to\mathbb{F}_2$. For $r=4$, a sum-free subset $S\subseteq\mathbb{F}_2^4$ fails to lie in any affine hyperplane avoiding $0$ if and only if $`|S|=5`$ and $S$ is $\mathrm{GL}(4,\mathbb{F}_2)$-equivalent to

$$
S_5 \mathrel{:=} \{e_1,\, e_2,\, e_3,\, e_4,\, e_1+e_2+e_3+e_4\}.
$$

There are exactly $`|\mathrm{GL}(4,\mathbb{F}_2)|/5! = 20{,}160/120 = 168`$ such non-hyperplane sum-free subsets in $\mathbb{F}_2^4$.

**Proof**

The general structure of sum-free subsets of $\mathbb{F}_2^r$ is classical (see Clark and Pedersen [[6](#ref-6)], cited in [[15](#ref-15)]); we give a short self-contained proof for all $r\le 4$. If $S=\emptyset$, any affine hyperplane avoiding $0$ contains $S$; assume henceforth that $S\neq\emptyset$. Since $S$ is sum-free, $0\notin S$ and no three elements of $S$ sum to $0$. Fix $a\in S$; the remaining $2^r-2$ nonzero vectors of $`\mathbb{F}_2^r\setminus\{a\}`$ partition into $2^{r-1}-1$ disjoint pairs $`\{y,a+y\}`$, and $S$ contains at most one element from each pair, so $`|S|\le 2^{r-1}`$.

- For $r=1$, $`S\subseteq\{1\}`$ lies in $`\{x_1=1\}`$.

- For $r=2$, $`|S|\le 2`$; any at most two nonzero vectors in $\mathbb{F}_2^2$ are linearly independent, hence extend to a basis on which a linear functional takes the value $1$ on $S$.

- For $r=3$, $`|S|\le 4`$. If $`|S|\le 3`$, then $S$ is linearly independent (any nontrivial dependence among $\le 3$ nonzero vectors is $a+b+c=0$, contradicting sum-freeness), so a linear functional maps $S$ to $1$. If $`|S|=4`$, pick three elements $a,b,c\in S$; they form a basis of $\mathbb{F}_2^3$, and their pairwise sums $a+b,b+c,a+c$ are excluded from $S$, forcing the fourth element to be $a+b+c$. The unique linear functional $\ell$ with $\ell(a)=\ell(b)=\ell(c)=1$ also satisfies $\ell(a+b+c)=1$.

- For $r=4$, the linear system $\ell(v)=1$ ($v\in S$) is inconsistent—equivalently, $`(0,1)\in\mathrm{span}\{(v,1):v\in S\}\subset\mathbb{F}_2^5`$—if and only if an odd number of the original vectors in $S$ sum to $0$ (since assigning $v\mapsto 1$ extends to a linear functional on $\mathrm{span}(S)$ precisely when it respects every linear relation among elements of $S$).

Let $T\subseteq S$ be a minimal odd-length zero-sum; by sum-freeness, $`|T|\ge 5`$. If $`|T|\ge 7`$, any five elements of $T$ are linearly dependent in $\mathbb{F}_2^4$ and hence contain a nonempty zero-sum $U$ of size $4$ or $5$; if $`|U|=5`$ then $U$ contradicts minimality, whereas if $`|U|=4`$ then $T\setminus U$ is an odd zero-sum of size $`|T|-4 < |T|`$, again a contradiction. Thus $`|T|=5`$.

Any four elements of $T$ are linearly independent (otherwise $T$ contains a zero-sum of size $\le 3$, or a $4$-term zero-sum forcing the fifth element to be $0$), so $T$ is $\mathrm{GL}(4,\mathbb{F}_2)$-equivalent to $S_5$. Moreover, $S_5$ is maximal sum-free in $\mathbb{F}_2^4$: its $\binom{5}{2}=10$ pairwise sums are all six weight-$2$ vectors and all four weight-$3$ vectors, exhausting $`\mathbb{F}_2^4\setminus(S_5\cup\{0\})`$. Hence $S=T$. Since the stabilizer of $S_5$ in $\mathrm{GL}(4,\mathbb{F}_2)$ permutes its five elements transitively as $\mathrm{Sym}(5)$ (order $120$), the orbit has size $`|\mathrm{GL}(4,\mathbb{F}_2)|/120 = 168`$ (also confirmed exhaustively in Group 1 of the accompanying scripts).  ◻

We now connect hyperplane obstructions to matching theory. Recall that a *matching-covered* graph is a connected graph in which every edge lies in a perfect matching; by Petersen's theorem and Schönberger's strengthening, every connected bridgeless ($2$-edge-connected) cubic graph is matching-covered. A cut $\partial(X)$ is *tight* if $`|M\cap\partial(X)|=1`$ for every perfect matching $M$ of $G$, and *nontrivial* if $`|X|,|V\setminus X|\ge 3`$. Recursively contracting shores of nontrivial tight cuts decomposes $G$ into a unique multiset of *braces* (bipartite) and *bricks* (non-bipartite, $3$-connected, bicritical) up to parallel edges [[16](#ref-16)]. Let $P(G)\subset\mathbb{R}^{E(G)}$ be the perfect matching polytope of $G$ and $\mathrm{Lat}(\mathcal{M}(G))\subseteq\mathbb{Z}^{E(G)}$ the integer lattice generated by incidence vectors $\chi_M$ of perfect matchings of $G$.

<a id="thm-lovasz"></a>

**Theorem 2.3 (Cubic Specialization of Lovász's Matching Lattice Theorem [[16](#ref-16), [17](#ref-17), [5](#ref-5), [1](#ref-1)])**

For every connected bridgeless cubic graph $G$, the all-ones vector $\mathbf{1}\in\mathbb{Z}^{E(G)}$ belongs to $\mathrm{Lat}(\mathcal{M}(G))$ if and only if the tight-cut decomposition of $G$ contains no Petersen brick.

**Remark on hypotheses**

For a general matching-covered graph $G$ with no Petersen brick, Lovász's Matching Lattice Theorem [[16](#ref-16)] (see also [[1](#ref-1), Theorems 1.1–1.2]) asserts that $\mathrm{Lat}(\mathcal{M}(G)) = \mathrm{lin}_{\mathbb{R}}(P(G))\cap\mathbb{Z}^{E(G)}$. The linear-span hypothesis is essential in general (e.g., a $6$-cycle with a single main chord is bipartite and matching-covered, hence has no Petersen brick, yet $\mathbf{1}\notin\mathrm{lin}_{\mathbb{R}}(P(G))$).

When $G$ is connected, bridgeless, and cubic, the vector $x=\frac{1}{3}\mathbf{1}$ satisfies $x\ge 0$, $x(\partial(v))=1$ for all $v\in V$, and $`x(\partial(U))=\frac{1}{3}|\partial(U)|\ge 1`$ for every odd set $U\subset V$ (since $`|\partial(U)|`$ is odd and $\ge 2$, hence $\ge 3$). By Edmonds' matching polytope theorem, $\frac{1}{3}\mathbf{1}\in P(G)$, so $\mathbf{1}\in\mathrm{lin}_{\mathbb{R}}(P(G))\cap\mathbb{Z}^{E(G)}$ holds automatically. Conversely, if $G$ contains a Petersen brick, then as shown in the proof of Theorem [3.1](#thm-nogo)(a) below, every perfect matching meets a fixed pentagon $C$ of that brick in an even number of edges whereas $\mathbf{1}(C)=5$ is odd, forcing $\mathbf{1}\notin\mathrm{Lat}(\mathcal{M}(G))$.  ◻

<a id="lem-tight-3cut"></a>

**Lemma 2.4 (Kothari–de Carvalho–Lucchesi–Little [[14](#ref-14), Theorem 8])**

In every connected $2$-edge-connected cubic graph $G$, every tight cut has cardinality $3$.

**Proof sketch**

Since $x=\frac{1}{3}\mathbf{1}\in P(G)$ is a convex combination of perfect matchings, any tight cut $\partial(X)$ satisfies $`1 = x(\partial(X)) = \frac{1}{3}|\partial(X)|`$, giving $`|\partial(X)|=3`$.  ◻

## 3. Low-Genus No-Go Theorem and Brick Characterization

Combining Lemmas [2.2](#lem-f2-hyp)–[2.4](#lem-tight-3cut) with Theorem [2.3](#thm-lovasz) yields our first main result.

<a id="thm-nogo"></a>

**Theorem 3.1 (Hyperplane Characterization and Low-Genus No-Go)**

Let $G$ be a connected bridgeless cubic graph.

**(a)** $\mathcal{F}_2(G)$ is contained in an affine hyperplane of $Z_1(G;\mathbb{F}_2)$ avoiding $0$ (equivalently, $r_{\mathrm{sf}}(G)=1$ when $G$ is non-$3$-edge-colorable) if and only if the tight-cut decomposition of $G$ contains a Petersen brick.

**(b)** If $G\not\cong P_{10}$ is cyclically $4$-edge-connected and non-$3$-edge-colorable, then $\mathcal{F}_2(G)$ admits an odd-length zero-sum over $\mathbb{F}_2$ and satisfies $r_{\mathrm{sf}}(G)\ge 4$. Consequently, for every closed surface $\Sigma$ with $0\le \beta_1(\Sigma;\mathbb{F}_2)\le 3$—namely $S^2$, $\mathbb{R}P^2$, the torus $T^2$, the Klein bottle $K$, and $N_3$—there is *no* continuous map $\iota\colon G\to\Sigma$ (in particular, no cellular or non-cellular embedding) for which $\mathcal{H}_{2,\iota}(G,\Sigma)\subseteq H_1(\Sigma;\mathbb{F}_2)$ is sum-free.

**Proof**

(a) Suppose first that $G$ has no Petersen brick in its tight-cut decomposition. By Theorem [2.3](#thm-lovasz), there exist perfect matchings $M_1,\dots,M_s$ and integers $a_1,\dots,a_s\in\mathbb{Z}$ such that $\sum_{i=1}^s a_i\chi_{M_i}=\mathbf{1}$. Summing the coordinates incident to any vertex $v\in V(G)$ yields $\sum_{i=1}^s a_i = \deg_G(v) = 3 \equiv 1\pmod 2$. Let $`I\mathrel{:=} \{i : a_i \text{ is odd}\}`$; then $`|I|`$ is odd and $\sum_{i\in I}\chi_{M_i}\equiv\mathbf{1}\pmod 2$. Passing to the complementary $2$-factors $F_i=E(G)\setminus M_i$ (so $\chi_{F_i}=\mathbf{1}+\chi_{M_i}$ in $\mathbb{F}_2^{E(G)}$), we obtain

<a id="eq-odd-zerosum"></a>

$$
\sum_{i\in I}\chi_{F_i} = |I|\cdot\mathbf{1} + \sum_{i\in I}\chi_{M_i} = \mathbf{1}+\mathbf{1} = \mathbf{0} \in Z_1(G;\mathbb{F}_2). \tag{2}
$$

For any linear functional $\ell\colon Z_1(G;\mathbb{F}_2)\to\mathbb{F}_2$, if $\ell(F)=1$ held for all $F\in\mathcal{F}_2(G)$, then $`\ell\bigl(\sum_{i\in I}F_i\bigr)=|I|\cdot 1 = 1 \neq 0`$, contradicting [(2)](#eq-odd-zerosum). Thus $\mathcal{F}_2(G)$ cannot lie in any affine hyperplane avoiding $0$.

Conversely, suppose $G$ contains a Petersen brick $P_{10}$ in its tight-cut decomposition, and let $C\subseteq E(P_{10})\subseteq E(G)$ be the $5$-edge set of a fixed pentagon of that brick. Since every perfect matching $M$ of $G$ restricts to a perfect matching of each tight-cut contraction, $`|M\cap C|\in\{0,2\}`$ is even for every perfect matching $M$ of $G$ [[16](#ref-16), [5](#ref-5)]. Hence for every $2$-factor $F=E(G)\setminus M$,

$$
|F\cap C| = |C| - |M\cap C| \equiv 5 - 0 \equiv 1 \pmod 2,
$$

so the linear functional $`\ell_C(Z) \mathrel{:=} |Z\cap C|\bmod 2`$ satisfies $\ell_C(F)=1$ for all $F\in\mathcal{F}_2(G)$, placing $\mathcal{F}_2(G)$ in an affine hyperplane avoiding $0$ (and certifying $r_{\mathrm{sf}}(G)=1$).

(b) Let $G\not\cong P_{10}$ be cyclically $4$-edge-connected and non-$3$-edge-colorable. Then $G$ is $3$-edge-connected (a $2$-edge-cut in a cubic graph separates two cyclic components) and contains no nontrivial $3$-edge-cut. By Lemma [2.4](#lem-tight-3cut) (see also [[14](#ref-14), Corollary 9]), $G$ has no nontrivial tight cuts; being non-bipartite, $G$ is itself a single brick distinct from $P_{10}$. By part (a), $\mathcal{F}_2(G)$ satisfies an odd-length zero-sum [(2)](#eq-odd-zerosum) and lies in no affine hyperplane avoiding $0$.

Now let $\phi\colon Z_1(G;\mathbb{F}_2)\to\mathbb{F}_2^r$ be any $\mathbb{F}_2$-linear map with $r\le 3$ (in particular, $`\phi=\iota_*\colon Z_1(G;\mathbb{F}_2)\to H_1(\Sigma;\mathbb{F}_2)\cong\mathbb{F}_2^{\beta_1}`$ for any continuous map $\iota\colon G\to\Sigma$ with $0\le\beta_1(\Sigma;\mathbb{F}_2)\le 3$; when $\beta_1=0$, $`\iota_*=0`$ and $0\in\mathcal{H}_{2,\iota}$ is never sum-free). If $\phi(\mathcal{F}_2(G))$ were sum-free, Lemma [2.2](#lem-f2-hyp) would place $\phi(\mathcal{F}_2(G))$ in an affine hyperplane $`\{\ell(x)=1\}`$ of $\mathbb{F}_2^r$; pulling $\ell$ back along $\phi$ would place $\mathcal{F}_2(G)$ in the affine hyperplane $`\{\ell\circ\phi = 1\}`$ of $Z_1(G;\mathbb{F}_2)$, contradicting [(2)](#eq-odd-zerosum). Hence $r_{\mathrm{sf}}(G)\ge 4$.  ◻

**Remark 3.2 (Odd Perfect-Matching Covers and Binary Matching Spaces)**

Equation [(2)](#eq-odd-zerosum) is equivalent to an *odd cover* of $E(G)$ by perfect matchings (an odd-cardinality family $`\{M_i\}_{i\in I}`$ covering every edge an odd number of times). Theorem [3.1](#thm-nogo)(a) therefore characterizes the existence of an odd perfect-matching cover in connected bridgeless cubic graphs by the absence of a Petersen brick, answering the existence question formulated by Fouquet and Vanherpe [[8](#ref-8), Section 6, Problem 6.4]. For a non-Petersen brick, the binary matching-space dimension formula of de Carvalho and Little [[4](#ref-4), Theorem 1.1] provides a related binary route to the same obstruction.

<a id="rem-sharpness"></a>

**Remark 3.3 (Sharpness of Cyclic $4$-Edge-Connectivity)**

The cyclic $4$-edge-connectivity hypothesis in Theorem [3.1](#thm-nogo)(b) cannot be relaxed to $2$-edge-connectivity (bridgelessness) alone. Consider the $2$-edge-sum $G = P_{10}\oplus_2 P_{10}$ on $20$ vertices obtained by deleting an edge $e_i$ from each of two copies of $P_{10}$ and joining their endpoints across a $2$-edge-cut ($\lambda_c(G)=2$). This graph is bridgeless and has girth $5$, yet has $20$ two-factors and satisfies $r_{\mathrm{sf}}(G)=1$: any pentagon of the first copy avoiding $e_1$ meets every perfect matching in $0$ or $2$ edges. Indeed, $G$ contains a nontrivial tight $3$-edge-cut (explicitly, in the vertex labeling of Group 2 of our verification scripts, $`\partial(\{0,\dots,10\}) = \{(1,11),(10,14),(10,15)\}`$ is met once by all $20$ perfect matchings), whose contraction exposes $P_{10}$ as a brick. (By [[14](#ref-14), Corollary 9], any bridgeless cubic graph with no nontrivial $3$-edge-cuts is already a brick or a brace.)

**Remark 3.4 (Dialogue with Toroidal Snark Classification)**

By Inoue, Kawarabayashi, Miyashita, Mohar, and Sonobe [[11](#ref-11), Theorem 1.3], every nontrivial toroidal snark is $P_{10}$ or lies in the Blanuša-H or Blanuša-V dot-product families. Theorem [3.1](#thm-nogo)(b) shows that although an infinite family of nontrivial toroidal snarks exists, *none* of them (beyond $P_{10}$ itself) can have its non-$3$-edge-colorability witnessed by a sum-free $\mathbb{F}_2$-homology image $\mathcal{H}_{2,\iota}(G,T^2)$.

## 4. Complete Even-Cycle Saturation of Flower Snarks

We now show that $r_{\mathrm{sf}}(G)$ is not merely bounded below by $4$, but diverges linearly at the absolute theoretical maximum $`\dim Z_1(G;\mathbb{F}_2)-1 = |V(G)|/2`$ on Isaacs' Flower snarks [[12](#ref-12)].

For odd $k\ge 3$, the *Flower snark* $J_k$ has $4k$ vertices partitioned into $k$ petals $`\{a_i,b_i,c_i,d_i\}`$ ($i\in\mathbb{Z}_k$) with internal claw edges $a_ib_i,a_ic_i,a_id_i$ and $3$-edge sets of linking edges $`L_i = \{b_ib_{i+1},\, c_ic'_{i+1},\, d_id'_{i+1}\}`$ between petals $i$ and $i+1$, where $(c'_{i+1},d'_{i+1})=(c_{i+1},d_{i+1})$ for $0\le i\le k-2$ and $(c'_0,d'_0)=(d_0,c_0)$ at the twisted seam $i=k-1$. (For $k\ge 5$, $J_k$ is a cyclically $4$-edge-connected snark of girth $\ge 5$; $J_3$ contains a triangle.)

<a id="thm-flower"></a>

**Theorem 4.1 (Complete Even-Cycle Saturation of Flower Snarks)**

For every odd integer $k\ge 5$,

$$
\mathrm{Forb}(J_k) = \mathcal{F}_2(J_k)\cup \mathcal{F}_2(J_k)^{\oplus 3} = Z_1^{\mathrm{even}}(J_k;\mathbb{F}_2)\setminus\{0\}.
$$

Consequently:

**(a)** $`r_{\mathrm{sf}}(J_k) = \dim Z_1(J_k;\mathbb{F}_2) - 1 = 2k = |V(J_k)|/2`$.

**(b)** For every closed surface $\Sigma$ (orientable or non-orientable) and every cellular embedding $\iota\colon J_k\hookrightarrow\Sigma$ with $F\ge 3$ faces, the homology image $\mathcal{H}_{2,\iota}(J_k,\Sigma)$ is *not* sum-free. In particular, an orientable cellular embedding of $J_k$ can have sum-free $\mathcal{H}_{2,\iota}(J_k,\Sigma_g)$ only at $F=2$ faces, i.e., at the maximum orientable genus $\gamma_M(J_k)=k$.

Moreover, the threshold $k\ge 5$ is sharp: for $k=3$, $`|\mathrm{Forb}(J_3)| = 54 < 63 = |Z_1^{\mathrm{even}}(J_3;\mathbb{F}_2)\setminus\{0\}|`$.

**Proof**

We establish the saturation identity in four steps.

#### Step 1: Bijection between $\mathcal{F}_2(J_k)$ and twisted $k$-cycle $3$-colorings.

Let $M$ be any perfect matching of $J_k$ ($k\ge 3$ odd). Inside petal $i$, vertex $a_i$ matches one vertex of $`\{b_i,c_i,d_i\}`$, leaving the remaining two vertices to be matched by $L_{i-1}\cup L_i$; hence $`|M\cap L_{i-1}| + |M\cap L_i| = 2`$ for every $i\in\mathbb{Z}_k$. If $`|M\cap L_{i_0}|=0`$ for some $i_0$, then $`|M\cap L_i|`$ alternates $0,2,0,2,\dots$ around the odd $k$-cycle, a contradiction; similarly $`|M\cap L_{i_0}|=3`$ is impossible. Thus $`|M\cap L_i|=1`$ for all $i\in\mathbb{Z}_k$.

Identify the even-weight subspace $`\{000,011,101,110\}\subset\mathbb{F}_2^3`$ of each link set $L_i$ with the Klein four-group $`V_4=\{0,1,2,3\}`$ (where $1\leftrightarrow 011$, $2\leftrightarrow 101$, $3\leftrightarrow 110$, and the seam involution $\tau$ fixes $0,1$ and swaps $2\leftrightarrow 3$). For a complementary $2$-factor $F=E(J_k)\setminus M$, its restriction $`f_i\in V_4\setminus\{0\}=\{1,2,3\}`$ to $L_i$ is the bitwise complement of $M\cap L_i$. At each petal $i$, the two matched link edges in $L_{i-1}$ and $L_i$ must touch distinct vertices of $`\{b_i,c_i,d_i\}`$, which translates to $f_i\neq f'_{i-1}$ for all $i\in\mathbb{Z}_k$ (where $f'_{i-1}=f_{i-1}$ for $1\le i\le k-1$ and $f'_{k-1}=\tau(f_{k-1})$).

Conversely, any such twisted proper $3$-coloring $`(f_0,\dots,f_{k-1})\in\{1,2,3\}^k`$ uniquely determines the spoke matched to $a_i$ in every petal, giving a bijection with $\mathcal{F}_2(J_k)$. Letting $A=J_3-I_3$ be the $3\times 3$ transition matrix of distinct colors and $T$ the $3\times 3$ permutation matrix of $\tau$ on $`\{1,2,3\}`$, this recovers $`|\mathcal{F}_2(J_k)|=\mathrm{Tr}(TA^k)=2^k`$ (see Fouquet, Thuillier, and Vanherpe [[7](#ref-7), Theorem 5]).

#### Step 2: Identification of $Z_1^{\mathrm{even}}(J_k;\mathbb{F}_2)$ with $V_4^k$.

Deleting all $3k$ linking edges leaves $k$ disjoint stars $K_{1,3}$. In any $\mathbb{F}_2$-cycle $Z\in Z_1(J_k;\mathbb{F}_2)$, the parity condition at $b_i,c_i,d_i$ uniquely determines the three spoke edges in petal $i$ from $Z\cap L_{i-1}$ and $Z\cap L_i$, while the parity condition at $a_i$ forces $`|Z\cap L_{i-1}|\equiv |Z\cap L_i|\pmod 2`$. Hence $`|Z\cap L_i|\bmod 2`$ is a constant $p\in\mathbb{F}_2$ across all $i$. Each petal contributes an even number of spoke edges ($`\equiv |Z\cap L_{i-1}|+|Z\cap L_i|\equiv 0\pmod 2`$), so $`|Z|\equiv k\cdot p\equiv p\pmod 2`$ since $k$ is odd. Therefore $Z\in Z_1^{\mathrm{even}}(J_k;\mathbb{F}_2)$ if and only if $p=0$, establishing an $\mathbb{F}_2$-linear isomorphism

$$
Z_1^{\mathrm{even}}(J_k;\mathbb{F}_2) \xrightarrow{\;\sim\;} V_4^k, \qquad Z \longmapsto (z_0,\dots,z_{k-1}).
$$

#### Step 3: Reduction to a $27\times 27$ boolean transfer-matrix semigroup.

Under Step 1 and Step 2, a nonzero even cycle $`z=(z_0,\dots,z_{k-1})\in V_4^k\setminus\{0\}`$ lies in $\mathrm{Forb}(J_k)$ if and only if there exist three twisted proper $3$-colorings $`f^{(1)},f^{(2)},f^{(3)}\in\{1,2,3\}^k`$ (not necessarily distinct) with $f^{(1)}_i\oplus f^{(2)}_i\oplus f^{(3)}_i = z_i$ for every $i\in\mathbb{Z}_k$.

Index the $27$ ordered triples $`A=(a_1,a_2,a_3)\in\{1,2,3\}^3`$, and for each $u\in V_4$ define the $27\times 27$ boolean matrix $M(u)$ by

$$
M(u)_{A,B} = 1 \iff a_r\neq b_r \text{ for all } r\in\{1,2,3\} \quad\text{and}\quad b_1\oplus b_2\oplus b_3 = u.
$$

Let $T_\tau$ be the $27\times 27$ permutation matrix induced by $\tau(a_1,a_2,a_3)=(\tau(a_1),\tau(a_2),\tau(a_3))$. In boolean matrix multiplication, the $(A,\tau(A))$-entry of $P(z)\mathrel{:=} M(z_0)M(z_1)\cdots M(z_{k-1})$ is $1$ if and only if there exist states $X_{-1}=A, X_0,\dots,X_{k-1}=\tau(A)$ with coordinatewise distinct transitions and $\bigoplus_{r=1}^3 X_{i,r}=z_i$; setting $f^{(r)}_i = X_{i,r}$ gives $f^{(r)}_0\neq X_{-1,r}=\tau(f^{(r)}_{k-1})$, i.e., three valid $2$-factors summing to $z$. Thus

$$
z \in \mathrm{Forb}(J_k) \iff \mathrm{Tr}\bigl(M(z_0)M(z_1)\cdots M(z_{k-1})T_\tau\bigr) > 0.
$$

#### Step 4: Finite semigroup fixed-point closure.

Every odd $k\ge 5$ has the form $k=5+2m$ ($m\ge 0$). Let $\mathcal{R}_5$ be the set of all pairs $(P(z),\mathbf{1}[z\neq 0])$ over the $4^5=1{,}024$ words $z\in V_4^5$ (there are $185$ distinct pairs). Taking the breadth-first closure of $\mathcal{R}_5$ under right-multiplication by all $16$ two-step matrices $M(u)M(v)$ ($u,v\in V_4$), while updating the nonzero-word flag by $\mathrm{hnz}' = \mathrm{hnz}\vee(u\neq 0)\vee(v\neq 0)$, yields the exact finite set $\mathcal{R}_{\mathrm{odd}\ge 5}$ of all matrix-flag pairs achievable by words of any odd length $k\ge 5$. Exact computation (Group 5 of both accompanying verification programs) terminates at

$$
|\{(P,\mathrm{True})\in\mathcal{R}_{\mathrm{odd}\ge 5}\}| = 316, \qquad |\{(P,\mathrm{False})\in\mathcal{R}_{\mathrm{odd}\ge 5}\}| = 1,
$$

where every one of the $316$ nonzero-word matrices satisfies $`\mathrm{Tr}(PT_\tau)>0`$ ($0$ failures) and the unique all-zero-word matrix has zero twisted trace. Hence $`\mathrm{Forb}(J_k)=Z_1^{\mathrm{even}}(J_k;\mathbb{F}_2)\setminus\{0\}`$ for all odd $k\ge 5$.

For consequences (a) and (b): any subspace $B\subseteq Z_1(J_k;\mathbb{F}_2)$ disjoint from $\mathrm{Forb}(J_k)$ satisfies $`B\cap Z_1^{\mathrm{even}}(J_k;\mathbb{F}_2)=\{0\}`$. Since $Z_1^{\mathrm{even}}$ has codimension $1$ in $Z_1$, we obtain $\dim B\le 1$, so $r_{\mathrm{sf}}(J_k)=\dim Z_1 - 1 = 2k$.

In any cellular embedding $\iota\colon J_k\hookrightarrow\Sigma$ with $F$ faces, $\dim B_1(J_k,\Sigma)=F-1$ (the sum of all $F$ facial $\mathbb{F}_2$-boundaries is $0$ and no proper nonempty subset sums to $0$ by connectedness of the dual graph); thus $B_1\cap\mathrm{Forb}(J_k)=\emptyset$ forces $F-1\le 1$, i.e., $F\le 2$. For orientable embeddings, Euler's formula $4k-6k+F = 2-2g$ forces $F=2+2(k-g)$ to be even, so $F\le 2$ holds only when $g=k$ and $F=2$.

To see explicitly that $k$ is the maximum orientable genus $\gamma_M(J_k)$, take all $3k$ spoke edges together with $k-1$ consecutive $b$-links as a spanning tree; its cotree consists of a $2k$-cycle on the $c,d$-vertices plus one leftover $b$-link, hence has one odd component, and since every cotree has $2k+1$ edges in total, every spanning tree leaves at least one odd component, giving $\gamma_M(J_k)=(2k+1-1)/2=k$ by Xuong's theorem [[19](#ref-19)].

(Note that $F=2$ is necessary; sum-freeness at $F=2$ holds precisely when the unique nonzero mod-$2$ facial boundary has odd total edge support, which may be a disconnected union of cycles of odd total length.) Finally, direct evaluation over $`V_4^3\setminus\{0\}`$ shows $54/63$ nonzero vectors have positive twisted trace at $k=3$, with $(0,1,1)$ among the $9$ uncovered vectors.  ◻

<a id="sec-r4"></a>

## 5. The Critical Threshold $r=4$: Census, Witnesses, and Blanuša Separation

By Lemma [2.2](#lem-f2-hyp) and Theorem [3.1](#thm-nogo), $r=4$ is the smallest homology dimension at which a cyclically $4$-edge-connected snark $G\not\cong P_{10}$ can admit a sum-free quotient $\phi\colon Z_1(G;\mathbb{F}_2)\to\mathbb{F}_2^4$, and up to $\mathrm{GL}(4,\mathbb{F}_2)$ the image must be the unique $5$-element non-hyperplane set $S_5$.

### 5.1 Forbidden-Set Density, Exact Dot-Product Census, and Additional $r_{\mathrm{sf}}=4$ Witnesses

To count distinct codimension-$4$ kernels $K\le \mathrm{span}_{\mathbb{F}_2}(\mathcal{F}_2(G))$ yielding $\phi(\mathcal{F}_2(G))\subseteq S_5$, observe that whenever $G$ admits a $5$-tuple zero-sum $F_1\oplus\dots\oplus F_5=\emptyset$ in $\mathcal{F}_2(G)$ (verified for every cyclically $4$-edge-connected snark $G\not\cong P_{10}$ in our census), the images $\phi(F_1),\dots,\phi(F_5)\in S_5$ must be pairwise distinct (repeating any element cancels a pair and leaves a $3$-term zero-sum in $S_5$, impossible). Since the stabilizer of $S_5$ in $\mathrm{GL}(4,\mathbb{F}_2)$ acts sharply transitively on ordered listings of its five distinct elements, fixing $(\phi(F_1),\dots,\phi(F_4))=(e_1,e_2,e_3,e_4)$ places valid linear extensions in exact $1$-to-$1$ correspondence with distinct codimension-$4$ kernels $K\le\mathrm{span}(\mathcal{F}_2(G))$.

Tables [1](#tab-named) and [2](#tab-dots) report the exact census verified in Groups 2 and 3 of both accompanying programs, where Table [2](#tab-dots) uses exact backtracking graph isomorphism for deduplication.

<a id="tab-named"></a>

**Table 1.** Hyperplane obstruction ($r_{\mathrm{sf}}=1$), minimal odd zero-sum length $k_{\min}^{\mathrm{odd}}$, forbidden-set saturation in $`Z_1^{\mathrm{even}}\setminus\{0\}`$, and exact $r=4$ kernel counts for named cubic graphs and the $20$-vertex House of Graphs witness.

| Graph $G$ | $\lvert V\rvert$ | $\lvert \mathcal{F}_2(G)\rvert$ | $r_{\mathrm{sf}}=1$? | $k_{\min}^{\mathrm{odd}}$ | $\lvert \mathrm{Forb}(G)\rvert/(2^{\dim Z_1-1}-1)$ | $r=4$ kernels |
|:---|---:|---:|---:|---:|---:|---:|
| Petersen $P_{10}$ | 10 | 6 | Yes | $\infty$ | $16/31$ (51.61%) | — |
| $P_{10}\oplus_2 P_{10}$ ($\lambda_c=2$) | 20 | 20 | Yes | $\infty$ | — | — |
| Blanuša 1 ($\lvert \mathrm{Aut}\rvert=8$) | 18 | 20 | No | 5 | $452/511$ (88.45%) | **2** |
| Blanuša 2 ($\lvert \mathrm{Aut}\rvert=4$) | 18 | 19 | No | 5 | $443/511$ (86.69%) | 0 |
| HoG $n=20$ witness | 20 | 26 | No | 5 | — | **1** |
| Flower $J_5$ | 20 | 32 | No | 5 | $1{,}023/1{,}023$ (100.00%) | 0 |
| Loupekine $L_1$ | 22 | 36 | No | 5 | $1{,}935/2{,}047$ (94.53%) | 0 |
| Loupekine $L_2$ | 22 | 36 | No | 5 | $1{,}977/2{,}047$ (96.58%) | 0 |
| Goldberg $G_3$ (girth $3$) | 24 | 52 | No | 5 | — | 0 |
| Flower $J_7$ | 28 | 128 | No | 5 | $16{,}383/16{,}383$ (100.00%) | 0 |

<a id="tab-dots"></a>

**Table 2.** Exact $r=4$ non-hyperplane kernel census across Isaacs dot-product families deduplicated by exact graph isomorphism ($B_1,B_2$ denote Blanuša 1 and 2). Across the six larger families ($245$ memberships), cross-family deduplication yields $185$ pairwise non-isomorphic snarks, none with $r_{\mathrm{sf}}=4$.

| Dot-product family | Order $\lvert V\rvert$ | Non-isomorphic snarks | Snarks with $r_{\mathrm{sf}}=4$ |
|:---|---:|---:|---:|
| $P_{10}\cdot P_{10}$ | 18 | 2 | **1** (Blanuša 1) |
| $B_1\cdot P_{10}$ | 26 | 45 | 0 |
| $B_2\cdot P_{10}$ | 26 | 71 | 0 |
| $P_{10}\cdot B_1$ | 26 | 21 | 0 |
| $P_{10}\cdot B_2$ | 26 | 32 | 0 |
| $J_5\cdot P_{10}$ | 28 | 28 | 0 |
| $L_1\cdot P_{10}$ | 30 | 48 | 0 |
| Six larger families (union) | 26–30 | 185 | 0 |

Although none of the $185$ distinct dot-product snarks in Table [2](#tab-dots) on $26\le n\le 30$ vertices attains $r_{\mathrm{sf}}=4$, Blanuša 1 is *not* the unique nontrivial snark with $r_{\mathrm{sf}}=4$. The House of Graphs snark catalogue [[3](#ref-3)] contains a $20$-vertex cyclically $4$-edge-connected girth-$5$ snark with graph6 string

```text
S?hW@eOGG??B_?O@g???C?a???wC@??Oc
```

having $26$ two-factors and a unique codimension-$4$ kernel in $\mathrm{span}(\mathcal{F}_2)$ (verified in Group 2 of both accompanying programs: indexing the $30$ edges from $0$ in graph6 order, the four edge-parity masks `0x10220000`, `0x20010200`, `0x14a00000`, `0x11830200` map all $26$ two-factors onto $`\{1,2,4,8,15\}`$).

While this graph admits ordinary cellular embeddings on $\Sigma_2$ (indeed, all six $20$-vertex snarks in this catalogue have orientable genus $2$; see Orbanić et al. [[18](#ref-18), Theorem 2]), any *sum-free* cellular embedding of this witness on $\Sigma_2$ or $N_4$ ($\beta_1=4$) requires $F=8$ distinct nonzero facial boundaries in one of the $16$ odd-cycle extensions of its unique codimension-$4$ kernel; across all $16$ extensions, the minimum sum of the $8$ smallest nonzero boundary-support weights is $`63 > 60 = 2|E|`$, excluding any sum-free cellular realization at $\beta_1=4$.

(An independent scan of the House of Graphs catalogue through $n=26$ reported during review identifies two further $r_{\mathrm{sf}}=4$ snarks—record $7$ at $n=22$ with $36$ two-factors and minimum support sum $`72>66`$, and record $161$ at $n=26$ with $56$ two-factors and minimum support sum $`83>78`$—which are likewise excluded from sum-free cellular realization at $\beta_1=4$ by face-length bounds.)

### 5.2 Algebraic-Geometric Gap on the Two Blanuša Snarks

Blanuša 1 and Blanuša 2 [[2](#ref-2)] are the only two nontrivial snarks on $18$ vertices (following Orbanić, Pisanski, Randić, and Servatius [[18](#ref-18)], $B_1$ is the *Blanuša double* with $`|\mathrm{Aut}|=8`$ and $20$ two-factors, and $B_2$ is the *Blanuša snark* with $`|\mathrm{Aut}|=4`$ and $19$ two-factors). Although $B_1$ achieves the algebraic minimum $r_{\mathrm{sf}}=4$ and admits ordinary cellular embeddings on $\Sigma_2$ and $N_4$, neither of its two $r=4$ kernels can be realized by any sum-free cellular embedding on $\Sigma_2$ or $N_4$.

<a id="thm-blanusa"></a>

**Theorem 5.1 (Blanuša Algebraic-Geometric Separation)**

Let $B_1$ ($`|\mathrm{Aut}|=8`$, $`|\mathcal{F}_2|=20`$) and $B_2$ ($`|\mathrm{Aut}|=4`$, $`|\mathcal{F}_2|=19`$) denote the first and second Blanuša snarks.

**(a)** $r_{\mathrm{sf}}(B_1)=4$ (with exactly $2$ distinct codimension-$4$ kernels in $\mathrm{span}(\mathcal{F}_2(B_1))$), whereas $r_{\mathrm{sf}}(B_2)=5$ (with $4$ optimal codimension-$5$ kernels in $\mathrm{span}(\mathcal{F}_2(B_2))$). Specifically, inside the $9$-dimensional space $\mathrm{span}(\mathcal{F}_2(G))$, the numbers of subspaces of dimension $d=0,1,\dots,6$ disjoint from $\mathrm{Forb}(G)$ are $(1,59,289,296,61,2,0)$ for $B_1$ and $(1,68,201,65,4,0,0)$ for $B_2$.

**(b)** Neither $B_1$ nor $B_2$ admits a cellular embedding on the double torus $\Sigma_2$ or the non-orientable surface $N_4$ ($\beta_1=4$) with sum-free $\mathcal{H}_{2,\iota}(G,\Sigma)$.

**(c)** Across all $2^{17}=131{,}072$ orientable rotation systems (up to global orientation reversal), the exact numbers of sum-free orientable embeddings by genus $g$ are given in Table [3](#tab-blanusa-orient). In particular, the minimum orientable genus supporting a sum-free $\mathcal{H}_{2,\iota}(G,\Sigma_g)$ is $g=3$ for $B_1$ ($24$ rotations, decomposing into five $\mathrm{Aut}(B_1)$-orbits of sizes $4,4,4,4,8$) and $g=4$ for $B_2$ ($11{,}506$ rotations).

<a id="tab-blanusa-orient"></a>

**Table 3.** Exhaustive count of sum-free orientable embeddings (out of all $2^{17}=131{,}072$ rotation systems up to global reversal) for Blanuša 1 and Blanuša 2.

| Genus $g$ | $\beta_1(\Sigma_g;\mathbb{F}_2)$ | Faces $F$ | Blanuša 1 (sum-free / total) | Blanuša 2 (sum-free / total) |
|:---|---:|---:|---:|---:|
| 1 | 2 | 9 | $0 / 0$ | $0 / 4$ |
| 2 | 4 | 7 | $0 / 432$ | $0 / 588$ |
| 3 | 6 | 5 | $\mathbf{24} / 17{,}296$ | $0 / 18{,}608$ |
| 4 | 8 | 3 | $9{,}872 / 85{,}696$ | $\mathbf{11{,}506} / 85{,}760$ |
| 5 | 10 | 1 | $27{,}648 / 27{,}648$ | $26{,}112 / 26{,}112$ |

**Proof**

Parts (a) and (c) are established by exact enumeration (Groups 3 and 4 of both verification programs): canonical reduced-row-echelon backtracking enumerates all $\mathrm{Forb}$-free subspaces of the $9$-dimensional span $\mathrm{span}(\mathcal{F}_2(G))$, giving maximum kernel dimensions $5$ for $B_1$ ($r_{\mathrm{sf}}(B_1)=9-5=4$) and $4$ for $B_2$ ($r_{\mathrm{sf}}(B_2)=9-4=5$).

For part (c), each of the $2^{17}$ rotation systems of $B_1$ and $B_2$ is traced to compute the $\mathbb{F}_2$-span $B_1(G,\Sigma_g)\subseteq Z_1(G;\mathbb{F}_2)$ and test $B_1(G,\Sigma_g)\cap\mathrm{Forb}(G)=\emptyset$; acting explicitly by the $8$ automorphisms of $B_1$ on the $24$ favourable genus-$3$ rotations (modulo global orientation reversal) partitions them into five orbits of sizes $4,4,4,4,8$ (four orbits have order-$2$ stabilizers).

For part (b), $B_2$ is excluded immediately by $r_{\mathrm{sf}}(B_2)=5$. Suppose $B_1$ ($`|V|=18`$, $`|E|=27`$, $\dim Z_1=10$) admits a cellular embedding $\iota\colon B_1\hookrightarrow\Sigma$ on a closed surface $\Sigma$ with $\beta_1(\Sigma;\mathbb{F}_2)=4$ (so $\Sigma\cong\Sigma_2$ or $N_4$) whose homology image $\mathcal{H}_{2,\iota}(B_1,\Sigma)$ is sum-free. By Euler's formula, $18-27+F=2-4=-2$, giving $F=7$ faces. Let $W_1,\dots,W_7$ be the facial boundary walks and $c_1,\dots,c_7\in Z_1(B_1;\mathbb{F}_2)$ their $\mathbb{F}_2$-cycles. Then:

1. $B_1(B_1,\Sigma) = \mathrm{span}_{\mathbb{F}_2}(c_1,\dots,c_7)$ has dimension $\dim Z_1 - 4 = 6$ and $c_1\oplus\dots\oplus c_7 = 0$; hence any $6$ of $`\{c_1,\dots,c_7\}`$ are linearly independent, so all $7$ cycles are pairwise distinct and nonzero.

2. Because $\mathcal{H}_{2,\iota}(B_1,\Sigma)$ is sum-free, $B_1(B_1,\Sigma)\cap\mathrm{span}(\mathcal{F}_2(B_1))$ must equal one of the $2$ codimension-$4$ kernels $K_1,K_2$ from part (a). Fixing one odd cycle $c_{\mathrm{odd}}\in Z_1\setminus\mathrm{span}(\mathcal{F}_2(B_1))$, each $K_j$ has exactly $16$ extensions to a $6$-dimensional subspace $B\subset Z_1$ with $B\cap\mathrm{span}(\mathcal{F}_2(B_1))=K_j$, yielding $32$ candidate subspaces in total.

3. Across the $7$ facial walks $W_1,\dots,W_7$, every edge $e\in E(B_1)$ is traversed exactly twice in total. Whenever $e\in c_i$, the walk $W_i$ traverses $e$ an odd number of times (hence at least once); therefore each edge belongs to at most two (and by $c_1\oplus\dots\oplus c_7=0$, exactly $0$ or $2$) of the cycles $c_1,\dots,c_7$. Furthermore, each walk $W_i$ has length $`|W_i|\ge |c_i|`$ (and $`|W_i|\ge |c_i|+2`$ if $c_i$ is disconnected), so $`\sum_{i=1}^7 \ell_{\min}(c_i) \le \sum_{i=1}^7 |W_i| = 2|E| = 54`$.

Exhaustive backtracking over all $32$ candidate $6$-dimensional subspaces (Group 4 of both verification programs) finds *zero* $7$-tuples $(c_1,\dots,c_7)$ satisfying conditions (1)–(3). Thus no sum-free cellular embedding of $B_1$ exists on $\Sigma_2$ or $N_4$.  ◻

## 6. Discussion and Open Problems

Our results show that the classical two-line homological non-$3$-edge-colorability proof for $P_{10}$ on $\mathbb{R}P^2$ is an isolated low-genus phenomenon governed by Lovász's matching lattice rigidity, and that on structured infinite families such as Flower snarks the forbidden triple-sum set completely saturates the even cycle space. Three natural open questions remain:

1. **Existence of a non-Petersen cellular $\beta_1=4$ sum-free snark.** The Petersen graph $P_{10}$ itself admits $120/332$ sum-free orientable genus-$2$ rotations (verified in Group 4 of our scripts). Does there exist *any* cyclically $4$-edge-connected snark $G\not\cong P_{10}$ admitting a cellular embedding $\iota\colon G\hookrightarrow\Sigma$ on $\Sigma_2$ or $N_4$ ($\beta_1=4$) with sum-free $\mathcal{H}_{2,\iota}(G,\Sigma)$? Both Blanuša 1 ($n=18$) and the $20$-vertex House of Graphs witness achieve $r_{\mathrm{sf}}=4$ algebraically yet admit no sum-free cellular embedding at $\beta_1=4$.

2. **Asymptotics of $r_{\mathrm{sf}}(G)$ on general snark families.** Does $r_{\mathrm{sf}}(G)\to\infty$ along every infinite family of cyclically $4$-edge-connected snarks (for instance, Loupekine snarks, Goldberg snarks, or iterated Isaacs dot products of $P_{10}$), or does there exist an infinite family with bounded $r_{\mathrm{sf}}(G)$?

3. **Beyond sum-free $\mathbb{F}_2$-homology on the torus.** For toroidal snarks $G\hookrightarrow T^2$ (classified in [[11](#ref-11)]), Theorem [3.1](#thm-nogo)(b) shows that $\mathcal{H}_{2,\iota}(G,T^2)$ is never sum-free when $G\not\cong P_{10}$. Combining $\mathcal{H}_{2,\iota}(G,T^2)$ with the orientable-surface symplectic intersection pairing $\omega([F_1],[F_2])$ and relative coloring signatures may provide finer low-genus obstructions.

## Reproducibility

All computational claims in Tables [1](#tab-named)–[3](#tab-blanusa-orient), the $20$-vertex House of Graphs witness check, Petersen genus-$2$ counts, $\mathrm{Forb}$-free subspace enumerations, exhaustive Blanuša rotation-system spectra and $\mathrm{Aut}(B_1)$ orbit decompositions, $N_4$ sum-free non-realizability checks, and the $316$-matrix boolean semigroup fixed-point proof of Theorem [4.1](#thm-flower) (including the zero-trace check on the all-zero word and the $(0,1,1)$ check at $k=3$) are independently verified by two zero-dependency programs: the Python 3 script [`verify_homological_snarks.py`](verify_homological_snarks.py) and the C++17 engine [`homological_snark_engine.cpp`](homological_snark_engine.cpp).

Compiled with `g++ -O3 -std=c++17 -Wall -Wextra -Werror` on x86_64 Linux, the C++17 engine executes all five verification groups in $`1.9\,`$s (and in $1.8$–$`2.4\,`$s under Apple Clang on arm64); CPython executes all five groups in $`\approx 46\,`$s.

## References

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
