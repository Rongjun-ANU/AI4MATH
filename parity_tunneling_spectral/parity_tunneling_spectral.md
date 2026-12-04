# Parity Tunneling, Kempe Spectral Bottlenecks, and Reconfiguration Structure on Fullerenes and Plane Cubic Graphs

Gemini 4 Neon, GPT 6.2 Astra and Igniz

December 4, 2026

[简体中文](parity_tunneling_spectral_CN.md) · [Interactive guide](interactive_guide_parity_tunneling_spectral.html) · [PDF](parity_tunneling_spectral.pdf)

## Abstract

We investigate the interplay between global branching connectivity, single-parity fragmentation, and intra-class Markov-chain spectral gaps in the Tait-coloring (nowhere-zero $`V_4`$-flow) reconfiguration graph $`\mathcal{K}(G)`$ of plane cubic graphs and fullerenes. First, synthesizing the triangle-move isomorphism of belcastro–Haas with the single-vertex branching increment of Paper I, we formulate a *Partial Vertex Truncation Lemma*: replacing any vertex subset $`U \subseteq V(G)`$ by triangles induces $`\mathcal{K}(\mathrm{Trunc}_U(G)) \cong \mathcal{K}(G)`$, shifts every Vigneron parity uniformly by $`-|U| \pmod 4`$, and transforms every coloring difference $`H=\mathrm{supp}(c_1+c_2)`$ by $`n_3(\tilde{H}) = n_3(H) + 2\,|V_3(H)\cap U|`$. Applying selective vertex protection yields two sharp structural theorems: (i) an *Unbounded Linear Parity-Tunneling Gap* via iterated partial truncation of the 3-class fullerene $`C_{40}\#11`$ ($`|F|=5`$, $`|U_0|=35`$), giving 3-connected plane cubic graphs $`G_m`$ of order $`5+35\cdot 3^m`$ with constant global threshold $`\beta_{\mathrm{conn}}(G_m)=4`$ yet linearly diverging within-parity threshold $`\beta_{\mathrm{same}}(G_m) = 4\cdot 3^m + 2 = \frac{4}{35}|V(G_m)| + \frac{10}{7}`$; and (ii) an explicit combinatorial isomorphism $`\mathrm{Le}^2(K_4) \cong \mathrm{Trunc}_{U_{\mathrm{apex}}}(C_{28}(T_d))`$, giving $`\beta_{\mathrm{conn}}(\mathrm{Le}^2(K_4)) = 8`$ and $`\beta_{\mathrm{same}}(\mathrm{Le}^2(K_4)) = 0`$.

For the simple-neighbor Kempe walk on five-fold nanotubes $C_{10k}$, the two component sizes approach equality at an exponential rate. In each component the three north sectors have degree-weighted volumes in the exact ratio $3:1:1$. The mean number of strictly interior cycles in disjoint belt pairs, conditioned on the second north sector and the component, is $(4-7\sqrt{5}/5)k/2+O(1)$. A polar cut gives a normalized-Laplacian gap of $O(1/k)$ in either component, and the largest component has diameter $\Omega(k/\log k)$. On six-fold nanotubes $C_{12k}$, the odd and even lengths have global thresholds $0$ and $4$, respectively. For odd $k\ge3$ the conductances of two explicit cuts are $3/(k+4)$ and $3/(k+16)$. For even $k\ge8$ the polar-cut bound on the largest component is $\lambda_2\le 8/(\delta_6\lfloor(k-1)/6\rfloor)$ with $\delta_6=1636/2251$. Thus the spectral gap tends to zero along both subsequences.

Finally, we report a complete, reproducible census of all $5{,}770$ fullerene isomers $C_{20}$–$C_{60}$ from the House of Graphs Atlas catalogue: $\beta_{\mathrm{conn}}\le 6$ holds throughout with $C_{28}(T_d)$ unique in this catalogue, and $\beta_{\mathrm{conn}}\le 4$ holds for all $5{,}765$ isomers of order $30\le |V|\le 60$. Single-parity fragmentation occurs in $5{,}185/5{,}770$ isomers ($89.9\%$), with $110$ strict-tunneling examples and tie-quantified opposite-parity star-hub rates of $5{,}072/5{,}179$ ($97.93\%$, existential) and $5{,}063/5{,}179$ ($97.76\%$, universal). Numerical normalized Laplacian gaps across all $1{,}838$ maximum-size components of the $1{,}828$ isomers with a defined gap through $C_{54}$ (with an explicit tie rule covering tied maxima such as $`C_{46}\#59`$) plus six targeted $C_{60}$ benchmarks exhibit measured gap and half-lazy relaxation-time ratios of $9.76\times$ between $C_{60}(I_h)$ and $`C_{60}\#598`$ and $49.03\times$ across $C_{52}$, with the slowest benchmark components displaying explicit articulation-point, bridge, and 2-edge sweep-cut bottlenecks.

## 1. Introduction

Understanding how the space of 3-edge-colorings (Tait colorings, equivalently nowhere-zero $V_4$-flows) of a bridgeless cubic graph is organized under Kempe-chain swaps sits at the crossroads of topological graph theory, combinatorial reconfiguration, and statistical mechanics [\[8\]](#ref-8), [\[16\]](#ref-16), [\[12\]](#ref-12), [\[3\]](#ref-3), [\[13\]](#ref-13). While Fisk [\[8\]](#ref-8) and belcastro–Haas [\[3, Corollary 4.3\]](#ref-3) proved that every 2-connected planar bipartite cubic graph has a single Kempe equivalence class, non-bipartite plane cubic graphs such as fullerenes typically fracture into multiple Kempe classes.

In our first paper [\[1\]](#ref-1), we introduced the branching complexity thresholds $\beta_{\min}(G)$ and $\beta_{\mathrm{conn}}(G)$, measuring the minimum number $n_3$ of degree-3 branching vertices in a $V_4$-cycle $H=\mathrm{supp}(c_1+c_2)$ required to connect all Tait colorings of $G$. We proved the Vigneron–$\Theta$ Parity Invariance Theorem ($\beta_{\mathrm{conn}}(G)\ge 4$ whenever both Vigneron parity sectors are populated), showed that full vertex truncation triples $\beta_{\mathrm{conn}}$ (yielding linear growth $\beta_{\mathrm{conn}} = 3|V|/14$ on triangle-rich plane cubic graphs), proved $\beta_{\mathrm{conn}}\le 4$ on infinite 5-fold ($C_{10k}$) and 6-fold ($C_{12k}$) nanotube families, and surveyed the $812$ fullerenes $C_{20}$–$C_{50}$ plus $18$ IPR isomers $C_{60}$–$C_{80}$, proposing Conjecture 7.1 that $\beta_{\mathrm{conn}}(G)\le 6$ for all fullerenes and $\le 4$ for $|V|\ge 30$. In our second paper [\[2\]](#ref-2), we showed that raising the genus to $g=1$ breaks saturation even without pentagons or triangles: equilateral chiral toroidal fullerenes $T(a,b)$ (all-hexagonal, bipartite, girth 6) satisfy $\beta_{\mathrm{conn}}(T(a,b)) = \Omega(n^{1/3})\to\infty$ along the family $a=b^3+1$, and for coprime $(a,b)$ with $b\to\infty$ and $a/b\to\rho>1$ irrational, lattice-coloring escape diverges, giving a diverging lower bound on global branching connectivity.

This third paper returns to the *planar* regime and resolves three structural and spectral questions left open by [\[1\]](#ref-1), [\[2\]](#ref-2):

1. **Within-parity obstacles vs. global connectivity (Parity Tunneling).** Once Vigneron parity is accounted for, is reconfiguration *within* a single parity sector easier than crossing between parities? We show the opposite: single-parity fragmentation is ubiquitous ($89.9\%$ of fullerenes $C_{20}$–$C_{60}$), and direct within-parity bridging $\beta_{\mathrm{same}}(G)$ can exceed $\beta_{\mathrm{conn}}(G)$ by an arbitrarily large linear margin (Theorem [3.3](#thm-tunneling)), while global connectivity stays pinned at $4$ because the opposite-parity giant component acts as a tunneling hub.

2. **Internal Kempe spectral bottlenecks on nanotubes.** Even when $\beta_{\mathrm{conn}}(G)\le 4$, how well-connected is the largest Kempe component $K_{\max}(G)$ under single Kempe swaps? For the simple-neighbor random walk $P=D^{-1}A$ on $K_{\max}(G)$, we prove that the normalized Laplacian spectral gap collapses as $\lambda_2 = O(1/k)\to 0$ on 5-fold nanotubes $C_{10k}$ (Theorem [4.2](#thm-c10k)) and on *both* odd- and even-length 6-fold nanotubes $C_{12k}$ (Theorems [4.3](#thm-c12k-odd) and [4.4](#thm-c12k-even)). Thus, while the odd/even distinction in Kempe connectivity survives ($\beta_{\mathrm{conn}}=0$ odd vs. $\beta_{\mathrm{conn}}=4$ even), the spectral gap vanishes along both subsequences.

3. **Complete fullerene census and structural boundaries.** Extending the exact census sevenfold to all $5{,}770$ House of Graphs fullerene isomers $C_{20}$–$C_{60}$ [\[10\]](#ref-10), [\[6\]](#ref-6), we confirm $\beta_{\mathrm{conn}}\le 6$ (with $C_{28}(T_d)$ unique in this catalogue) and $\beta_{\mathrm{conn}}\le 4$ on all $5{,}765$ isomers with $30\le |V|\le 60$. We quantify opposite-parity star-hub tunneling with explicit tie quantifiers, compute numerical normalized Laplacian gaps across all $1{,}838$ maximum-size components of the $1{,}828$ isomers with a defined gap through $C_{54}$ with an explicit tie rule, and contrast local 3-legged puncture behavior in planar examples against the non-planar triangle-free counterexample $P(9,2)$ [\[4\]](#ref-4).

## 2. Preliminaries

Let $G=(V,E)$ be a connected, bridgeless, 3-regular (cubic) plane graph equipped with a fixed counterclockwise (CCW) rotation system satisfying Euler's formula $|V|-|E|+|F|=2$. A *Tait coloring* is a proper edge-coloring $c:E\to\{1,2,3\}$, identified with a nowhere-zero $V_4$-flow via $1=(1,0)$, $2=(0,1)$, $3=(1,1)$ in $V_4=\mathbb{F}_2^2$. Throughout, we work modulo the global color-permutation group $S_3$ by fixing the three edges incident to a reference vertex $v_0$ to colors $(1,2,3)$ in CCW order.

For a Tait coloring $c$ and vertex $u\in V$, the *Vigneron sign* $s_c(u)\in\{+1,-1\}$ is $+1$ if the CCW cyclic order of colors around $u$ is an even permutation of $(1,2,3)$, and $-1$ otherwise. Let $N_+(c)=|\{u\in V: s_c(u)=+1\}|$ and $N_-(c)=|V|-N_+(c)$. By Vigneron's identity (see [\[1\]](#ref-1), [\[13\]](#ref-13)), $N_+(c)-N_-(c)\equiv 0\pmod 4$ and $N_+(c)\equiv |V|/2\pmod 2$, so the *Vigneron parity*

$$
\pi(c) \coloneqq N_+(c) \bmod 4
$$

takes at most two values (differing by $2\pmod 4$) on any fixed $G$.

The *Kempe reconfiguration graph* $\mathcal{K}(G)$ is the simple, unweighted graph with vertex set $\mathcal{T}(G)/S_3$ (Tait colorings modulo $S_3$), with an undirected edge between $[c]$ and $[c']$ whenever $[c']\ne [c]$ and a representative of $[c']$ is obtained from $c$ by swapping colors on a single bicolored cycle (a *Kempe switch*). Connected components of $\mathcal{K}(G)$ are *Kempe equivalence classes* $K_0,K_1,\dots,K_{r-1}$ ordered by non-increasing size (breaking size ties by increasing Vigneron residue $\pi$). By Vigneron–$\Theta$ invariance [\[1\]](#ref-1), $\pi(c)$ is constant on each Kempe class. When a graph has a unique largest component, we write $K_{\max}(G)=K_0$; when multiple components tie for the maximum size $M_{\max}=\max_i |K_i|\ge 2$, we define the worst-case (minimum) and maximum spectral gaps over all tied largest components:

$$
\lambda_2^{\min}(\mathcal{K}(G)) \coloneqq \min_{|K_i|=M_{\max}} \lambda_2(\mathcal{L}(K_i)), \qquad
\lambda_2^{\max}(\mathcal{K}(G)) \coloneqq \max_{|K_i|=M_{\max}} \lambda_2(\mathcal{L}(K_i)),
$$

and report both values whenever $\lambda_2^{\min} \ne \lambda_2^{\max}$.

For two colorings $c_1,c_2$, their symmetric difference $H=\mathrm{supp}(c_1+c_2)=\{e\in E: c_1(e)\ne c_2(e)\}$ is a $V_4$-cycle whose vertices have degrees in $\{0,2,3\}$. Denote by $V_3(H)=\{u\in V: \deg_H(u)=3\}$ its set of *branching vertices* and $n_3(H)=|V_3(H)|$. The *branching distance* between two Kempe classes $K_i,K_j$ is

$$
b(K_i,K_j) \coloneqq \min_{c_1\in K_i,\,c_2\in K_j,\,\sigma\in S_3} n_3\big(\mathrm{supp}(c_1+\sigma\circ c_2)\big).
$$

The *global branching connectivity threshold* $\beta_{\mathrm{conn}}(G)$ is the minimax spanning-tree edge weight on the complete weighted graph $(\{K_0,\dots,K_{r-1}\}, b)$. Partitioning the Kempe classes by Vigneron parity into sectors $\mathcal{S}_\pi=\{K_i: \pi(K_i)=\pi\}$, we define the *within-parity branching threshold*

$$
\beta_{\mathrm{same}}(G) \coloneqq \max_{\pi\in\{0,1,2,3\}} \beta_{\mathrm{conn}}(\mathcal{S}_\pi),
$$

where $\beta_{\mathrm{conn}}(\mathcal{S}_\pi)$ is the minimax spanning-tree weight restricted to classes inside $\mathcal{S}_\pi$ (and $0$ if $|\mathcal{S}_\pi|\le 1$). We say $G$ exhibits *single-parity fragmentation* if $|\mathcal{S}_\pi|\ge 2$ for some $\pi$, and *strict parity tunneling* if $\beta_{\mathrm{conn}}(G) < \beta_{\mathrm{same}}(G)$.

**Markov chain specification.**

For a connected simple graph $H=(W,E_H)$ with $|W|\ge 2$, vertex degrees $d_w>0$, and adjacency matrix $A$, the *simple-neighbor random walk* has transition matrix $P = D^{-1}A$ and reversible stationary distribution $\pi_{\mathrm{st}}(w) = d_w/\mathrm{vol}(H)$, where $\mathrm{vol}(S)=\sum_{w\in S} d_w$. Its *normalized Laplacian* is $\mathcal{L}(H) = I - D^{-1/2} A D^{-1/2}$ with eigenvalues $0=\lambda_1 < \lambda_2(\mathcal{L}(H)) \le \dots \le \lambda_{|W|}\le 2$ [\[7\]](#ref-7). The *conductance* of a non-empty proper subset $S\subset W$ is

$$
\phi(S) \coloneqq \frac{|E_H(S, W\setminus S)|}{\min\big(\mathrm{vol}(S),\,\mathrm{vol}(W\setminus S)\big)},
$$

and Cheeger's inequality [\[15\]](#ref-15), [\[7\]](#ref-7) asserts $\frac{1}{2}\phi(H)^2 \le \lambda_2(\mathcal{L}(H)) \le 2\phi(H)$, where $\phi(H)=\min_S \phi(S)$. For the *half-lazy walk* $P_{\mathrm{lazy}} = \frac{1}{2}(I+P)$, the spectral gap is $\gamma_{\mathrm{lazy}} = \lambda_2(\mathcal{L}(H))/2$, the relaxation time is $t_{\mathrm{rel}} = 1/\gamma_{\mathrm{lazy}} = 2/\lambda_2(\mathcal{L}(H))$, and the total-variation mixing time at tolerance $\varepsilon\in(0,1/2)$ satisfies $t_{\mathrm{mix}}(\varepsilon) \ge (t_{\mathrm{rel}}-1)\log\frac{1}{2\varepsilon}$ [\[11, Chapter 12\]](#ref-11). We note that the zero-temperature 4-state Potts Wang–Swendsen–Kotecký (WSK) cluster update [\[16\]](#ref-16), [\[12\]](#ref-12) selects a color pair and flips multiple bicolored clusters simultaneously; thus, while Kempe classes coincide with WSK communicating classes, there is no identity of Markov kernels or spectral gaps between $P_{\mathrm{lazy}}$ and WSK dynamics.

## 3. Partial Vertex Truncation, Linear Parity Tunneling, and the Double Leapfrog

### 3.1. The Partial Vertex Truncation Lemma

Given a bridgeless plane cubic graph $G=(V,E)$ and any subset $U\subseteq V$, let $\mathrm{Trunc}_U(G)$ denote the plane cubic graph obtained by replacing each vertex $u\in U$ by a clockwise-oriented triangle $\Delta_u = (u_a, u_b, u_c)$ whose three external edges inherit the CCW cyclic order of the three edges incident to $u$ in $G$. Clearly $|V(\mathrm{Trunc}_U(G))| = |V| + 2|U|$.

<a id="lem-partial-trunc"></a>

**Lemma 3.1 (Partial Vertex Truncation Lemma).**

Let $G=(V,E)$ be a 2-connected plane cubic graph and $U\subseteq V$ any subset. Then:

1. Every Tait coloring $c$ of $G$ lifts uniquely to a Tait coloring $\tilde{c}$ of $\mathrm{Trunc}_U(G)$, and this bijection commutes with global $S_3$-relabelling and induces a graph isomorphism $\mathcal{K}(\mathrm{Trunc}_U(G)) \cong \mathcal{K}(G)$.

2. Every Vigneron parity shifts uniformly: $\pi(\tilde{c}) \equiv \pi(c) - |U| \pmod 4$.

3. For any two Tait colorings $c_1,c_2$ of $G$ with difference $H=\mathrm{supp}(c_1+c_2)$, the lifted difference $\tilde{H}=\mathrm{supp}(\tilde{c}_1+\tilde{c}_2)$ has branching count

   $$
   n_3(\tilde{H}) = n_3(H) + 2\,|V_3(H)\cap U|.
   $$

**Proof.**

Part (1) is a direct consequence of belcastro–Haas [\[5, Proposition 2.5\]](#ref-5), who proved that replacing a vertex by a triangle (a triangle move) preserves the labelled Kempe reconfiguration graph of any 3-edge-colorable cubic multigraph; since the unique triangle-edge extension assigns to each triangle edge the color of its opposite external edge, the correspondence commutes with global $S_3$-relabelling and descends to $\mathcal{K}(\mathrm{Trunc}_U(G)) \cong \mathcal{K}(G)$.

For Part (2), replace $U$ one vertex $u$ at a time. If $u$ has CCW external colors $(1,2,3)$ (Vigneron sign $+1$), each of the three triangle vertices $u_a, u_b, u_c$ has CCW cyclic color order $(1,3,2)$ (sign $-1$), so $N_+$ decreases by $1$ and $N_-$ increases by $3$. If $u$ has sign $-1$, each triangle vertex has sign $+1$, so $N_+$ increases by $3 \equiv -1\pmod 4$. Summing over $u\in U$ gives $\pi(\tilde{c}) \equiv \pi(c) - |U| \pmod 4$.

For Part (3), Paper I [\[1, Theorem 2.2\]](#ref-1) proves that replacing a single vertex $u$ of a 2-connected plane cubic graph by a triangle transforms $n_3(H)$ by $+2\,\mathbf{1}_{u\in V_3(H)}$: if $\deg_H(u)\in\{0,2\}$, then $\tilde{H}$ has zero degree-3 vertices on $\Delta_u$, whereas if $\deg_H(u)=3$, all three vertices of $\Delta_u$ have degree $3$ in $\tilde{H}$ (a net change of $3-1=+2$). Since the triangles $\{\Delta_u : u\in U\}$ are vertex-disjoint, summing the single-vertex increments over $u\in U$ yields $n_3(\tilde{H}) = n_3(H) + 2\,|V_3(H)\cap U|$.

∎

<a id="cor-iterated"></a>

**Corollary 3.2 (Iterated Protected Truncation).**

Fix a protected subset $F\subseteq V(G)$ and set $U_0 = V(G)\setminus F$. Define recursively $G_0 = G$ and $G_{m} = \mathrm{Trunc}_{U_{m-1}}(G_{m-1})$, where $U_m = V(G_m)\setminus F$ consists of all non-protected vertices. Then for every $m\ge 0$:

1. $|V(G_m)| = |F| + |U_0|\cdot 3^m$, and $\mathcal{K}(G_m)\cong \mathcal{K}(G_0)$ preserves all Kempe classes and parity partitions.

2. For every pair of colorings $c_1,c_2$ of $G_0$ with difference $H=\mathrm{supp}(c_1+c_2)$, the lifted difference $H^{(m)}$ on $G_m$ satisfies

   $$
   n_3(H^{(m)}) = |V_3(H)\cap F| + 3^m\,|V_3(H)\cap U_0|.
   $$

**Proof.**

By induction on $m$, each vertex $u\in U_0$ has $3^m$ descendants in $U_m$, since each unprotected vertex is replaced by three at the next stage. If $u\notin V_3(H)$, none of its $3^m$ descendants is a branching vertex; if $u\in V_3(H)$, Lemma [3.1](#lem-partial-trunc)(3) implies by induction that all $3^m$ descendants lie in $V_3(H^{(m)})$. Vertices in $F$ are untouched.

∎

### 3.2. Unbounded Linear Parity-Tunneling Gap

While Lemma [3.1](#lem-partial-trunc) combines known local ingredients [\[5\]](#ref-5), [\[1\]](#ref-1), the selective protection of a small vertex subset $F$ in Corollary [3.2](#cor-iterated) yields a sharp separation between global and within-parity reconfiguration.

<a id="thm-tunneling"></a>

**Theorem 3.3 (Unbounded Linear Parity-Tunneling Gap).**

There exists an infinite family of 3-connected plane cubic graphs $\{G_m\}_{m\ge 0}$ with $|V(G_m)| = 5 + 35\cdot 3^m$ such that for every $m\ge 0$:

$$
\beta_{\mathrm{conn}}(G_m) = 4 \qquad \text{and} \qquad \beta_{\mathrm{same}}(G_m) = 4\cdot 3^m + 2 = \frac{4}{35}|V(G_m)| + \frac{10}{7}.
$$

In particular, $\beta_{\mathrm{same}}(G_m) - \beta_{\mathrm{conn}}(G_m) = 4\cdot 3^m - 2 = \Omega(|V(G_m)|)$.

**Proof.**

Take $`G_0 = C_{40}\#11`$ (matching entry 11 of the House of Graphs Atlas fullerene catalogue at order $40$). Exact enumeration of $\mathcal{T}(G_0)/S_3$ (verified in Group 1 of the Python verifier) gives $|\mathcal{T}(G_0)/S_3| = 151$ partitioned into three Kempe classes with Vigneron residues consistent with $N_+\equiv |V|/2 = 20 \equiv 0\pmod 2$:

$$
|K_0| = 92\ (\pi=2), \qquad |K_1| = 58\ (\pi=0), \qquad |K_2| = 1\ (\pi=2).
$$

Thus $K_0$ and $K_2$ share Vigneron parity $\pi=2$, while $K_1$ has opposite parity $\pi=0$. (Upon truncating $|U_0|=35$ vertices to form the $110$-vertex graph $G_1$, Lemma [3.1](#lem-partial-trunc)(2) shifts all residues by $-35\equiv +1\pmod 4$ to $(3,1,3)$.) In the zero-based vertex indexing of the Python verifier, there exist explicit cross-parity pairs $(c_0, c_1)\in K_0\times K_1$ and $(c_2, c_1')\in K_2\times K_1$ whose branching sets are

$$
V_3(H_{01}) = \{8,9,12,21\} \qquad \text{and} \qquad V_3(H_{21}) = \{8,12,21,25\}.
$$

Define the protected set $F = V_3(H_{01})\cup V_3(H_{21}) = \{8,9,12,21,25\}$ ($|F|=5$) and $U_0 = V(G_0)\setminus F$ ($|U_0|=35$). By Corollary [3.2](#cor-iterated), for every $m\ge 0$ the lifted cross-parity differences satisfy $V_3(H_{01})\cap U_0 = V_3(H_{21})\cap U_0 = \emptyset$, so $n_3(H_{01}^{(m)}) = n_3(H_{21}^{(m)}) = 4$. Since both parity sectors are populated, Vigneron–$\Theta$ parity invariance [\[1\]](#ref-1) gives $\beta_{\mathrm{conn}}(G_m)\ge 4$, hence $\beta_{\mathrm{conn}}(G_m)=4$ for all $m\ge 0$.

Now consider direct within-parity bridging between $K_0$ and $K_2$. Exhaustive evaluation over all $92\times 1\times 6 = 552$ relative comparisons $(c_0, \sigma\circ c_2)$ ($c_0\in K_0$, $c_2\in K_2$, $\sigma\in S_3$) establishes both lower bounds simultaneously:

$$
n_3(H) \ge 6 \qquad \text{and} \qquad |V_3(H)\cap U_0| \ge 4
$$

for every comparison, and both minima are attained simultaneously by exactly $3$ comparisons with $(|V_3(H)\cap F|, |V_3(H)\cap U_0|) = (2, 4)$. Consequently, for every $m\ge 0$ and every comparison $H$ between $K_0$ and $K_2$,

$$
n_3(H^{(m)}) = |V_3(H)\cap F| + 3^m\,|V_3(H)\cap U_0| \ge 2 + 4\cdot 3^m
$$

(if $|V_3(H)\cap U_0| = 4$, then $|V_3(H)\cap F| = n_3(H)-4 \ge 2$; if $|V_3(H)\cap U_0| \ge 5$, then $3^m|V_3(H)\cap U_0| \ge 5\cdot 3^m > 4\cdot 3^m + 2$ for all $m\ge 1$, while for $m=0$ we already have $n_3(H)\ge 6$). Equality is attained by the three $(2,4)$ witnesses, giving $\beta_{\mathrm{same}}(G_m) = 4\cdot 3^m + 2$. Since $G_0$ is 3-connected and replacing vertices by triangles preserves 3-connectivity, every $G_m$ is 3-connected. (We also directly enumerate the 110-vertex graph $G_1$ in the Python verifier and verify residues $(3,1,3)$, $\beta_{\mathrm{conn}}(G_1)=4$, and $\beta_{\mathrm{same}}(G_1)=14$.)

∎

<a id="rem-slopes"></a>

**Remark 3.4 (Cyclic connectivity and steeper tunneling slopes).**

For $m\ge1$, the three external edges of each newly inserted triangle form a cyclic cut. The triangle lies on one side, and the complement contains another inserted triangle. Thus these families leave the cyclically 5-edge-connected class.

Two further Atlas seeds give exact threshold formulas. In the original zero-based planar-code vertex order, take $F=\{0,1,2,3,4,6,8,10\}$ in $`C_{36}\#6`$, or $F=\{0,5,6,15,21,32,34,36\}$ in $`C_{46}\#91`$. Write $(s,d)=(5,28)$ or $(7,38)$, respectively. In both cases

$$
|V(G_m)|=8+d\,3^m,\qquad \beta_{\mathrm{conn}}(G_m)=4\quad(m\ge0),\qquad
\beta_{\mathrm{same}}(G_m)=s\,3^m+3\quad(m\ge2).
$$

Consequently $(\beta_{\mathrm{same}}(G_m)-\beta_{\mathrm{conn}}(G_m))/|V(G_m)|$ tends to $5/28$ and $7/38$, respectively.

To see this, write $(u,f)$ for the branching counts outside and inside $F$ in a comparison of two seed colorings. Corollary [3.2](#cor-iterated) gives the cost $3^m u+f$ for their lifts. Every lifted coloring comes from a seed coloring, and the class isomorphism transports Kempe paths. It therefore suffices to compare representatives of distinct seed classes under all six relative color permutations. Their class sizes are $(56,1,1,1,1,1,1)$ and $(520,2,2,2,2)$. In each seed the largest class is the sole class of its parity. Each other class has a comparison of profile $(0,4)$ with it, and every comparison between parities has $u+f\ge4$. This proves the global threshold at every depth.

For the remaining parity, join two classes if some comparison has profile lexicographically below $(s,3)$. Finite enumeration gives a disconnected graph. Including the comparisons at $(s,3)$ connects it (Group 1 of the Python verifier). Since $0\le f\le8<3^m$ for $m\ge2$, lexicographic comparison of $(u,f)$ agrees with comparison of the lifted costs. The least connecting budget is therefore $s\,3^m+3$.

### 3.3. Exact Threshold of the Double Leapfrog $\mathrm{Le}^2(K_4)$

The leapfrog transformation $\mathrm{Le}(G)$ of a plane cubic graph is the dual of the omnidirectional triangulation (equivalently, the truncation of the dual, multiplying $|V|$ by $3$). In Paper I [\[1\]](#ref-1) and our $5{,}770$-fullerene census (Section 5.1), $C_{28}(T_d)$ is the unique fullerene with $\beta_{\mathrm{conn}} = 6$ across all verified orders $C_{20}$–$C_{60}$. Applying Lemma [3.1](#lem-partial-trunc) to its four $T_d$ apex vertices (the vertices shared by three pentagons) gives an exact proof for $\mathrm{Le}^2(K_4)$.

<a id="thm-le2k4"></a>

**Theorem 3.5 (Double Leapfrog Threshold).**

Let $U_{\mathrm{apex}}\subset V(C_{28}(T_d))$ be the set of $4$ tetrahedral apex vertices of $C_{28}(T_d)$. There is a plane graph isomorphism $\mathrm{Le}^2(K_4) \cong \mathrm{Trunc}_{U_{\mathrm{apex}}}(C_{28}(T_d))$. Its Kempe graph $\mathcal{K}(\mathrm{Le}^2(K_4))$ has $30$ vertices and $2$ connected components ($|K_0|=20$ with $\pi=2$, and $|K_1|=10$ with $\pi=0$, i.e., opposite Vigneron parities), and

$$
\beta_{\mathrm{conn}}(\mathrm{Le}^2(K_4)) = 8, \qquad \beta_{\mathrm{same}}(\mathrm{Le}^2(K_4)) = 0.
$$

**Proof.**

Rather than relying on face-census heuristics (for the classification of trihexes—cubic polyhedra whose faces are triangles and hexagons—via trihex signatures, see Green–Li [\[9\]](#ref-9)), we construct $\mathrm{Le}^2(K_4)$ directly from $K_4$ by two iterations of the combinatorial leapfrog operator and exhibit an explicit bijection between its 36 vertices and 54 edges and those of $\mathrm{Trunc}_{U_{\mathrm{apex}}}(C_{28}(T_d))$ preserving cyclic face rotations (verified in Group 2 of the Python verifier).

By Lemma [3.1](#lem-partial-trunc)(1)–(2), $\mathcal{K}(\mathrm{Le}^2(K_4))\cong \mathcal{K}(C_{28}(T_d))$, which has $30$ vertices partitioned into two Kempe classes of sizes $|K_0|=20$ ($\pi=2$) and $|K_1|=10$ ($\pi=0$). Since $|U_{\mathrm{apex}}|=4\equiv 0\pmod 4$, both Vigneron residues $(2,0)$ are unchanged on $\mathrm{Le}^2(K_4)$; in particular each parity sector contains a single Kempe class, so $\beta_{\mathrm{same}}(\mathrm{Le}^2(K_4))=0$. Let $h(H) = |V_3(H)\cap U_{\mathrm{apex}}|$. Exhaustive inspection of all $20\times 10\times 6 = 1{,}200$ relative comparisons $(c_0, \sigma\circ c_1)$ between $K_0$ and $K_1$ on $C_{28}(T_d)$ yields

$$
\min n_3(\tilde{H}) = \min \big(n_3(H) + 2h(H)\big) = 8,
$$

attained by $96$ witnesses with $(n_3, h) = (6, 1)$ and $168$ witnesses with $(n_3, h) = (8, 0)$. The latter $168$ apex-avoiding pairs prove that $n_3(\tilde{H})=8$ is achieved directly and persists even if $U_{\mathrm{apex}}$ is truncated further. Hence $\beta_{\mathrm{conn}}(\mathrm{Le}^2(K_4)) = 8$.

∎

## 4. Exact Belt Conservation and Kempe Spectral-Gap Collapse on Nanotubes

We now turn to the internal geometry of $K_{\max}(G)$ on infinite fullerene nanotube families. Let $C_{2wk}$ ($w\in\{5,6\}$, $k\ge 2$) denote the $w$-fold capped zigzag hexagonal nanotube consisting of a north $w$-gon cap, $k-1$ hexagonal belts separated by $k$ circumferential cuts of $w$ axial spokes each, and a south $w$-gon cap, with total vertex count $|V(C_{2wk})| = 2wk$.

<a id="lem-belt-cons"></a>

**Lemma 4.1 (Exact Belt Multiplicity Conservation).**

In any Tait coloring $c$ of a $w$-fold zigzag nanotube $C_{2wk}$, let $m_i(t)$ denote the number of axial spokes of color $i\in\{1,2,3\}$ crossing the $t$-th circumferential cut ($t=1,\dots,k$). Then for every belt $t\in\{1,\dots,k-1\}$ and every color $i\in\{1,2,3\}$,

$$
m_i(t) = m_i(t+1) \equiv w \pmod 2.
$$

**Proof.**

Each hexagonal belt $B_t$ is a $2w$-cycle whose vertices alternate between $w$ north-facing vertices (incident to cut $t$) and $w$ south-facing vertices (incident to cut $t+1$). This bipartite layer count matches the precursor used by Pivotto–Royle [\[14, Sections 5--6\]](#ref-14) for Hamilton cycles on width-5 tubes. Fix color $i\in\{1,2,3\}$, and let $e_i$ be the number of color-$i$ edges in the $2w$-cycle $B_t$. Because $B_t$ is bipartite, each of these $e_i$ edges meets exactly one north-facing vertex and one south-facing vertex. Since color class $i$ is a perfect matching, counting its incidences separately on the $w$ north-facing vertices and on the $w$ south-facing vertices of $B_t$ yields

$$
m_i(t) + e_i = w = m_i(t+1) + e_i,
$$

whence $m_i(t) = m_i(t+1)$ identically. Finally, counting incidences of the color-$i$ matching on the $w$ vertices of the north $w$-gon cap gives $m_i(1) + 2e_i^{\mathrm{cap}} = w$, so $m_i(1) \equiv w \pmod 2$.

∎

By Lemma [4.1](#lem-belt-cons), the labelled spoke-multiplicity triple $(m_1, m_2, m_3)$ is strictly invariant across all $k$ cuts, with every entry having the parity of $w$.

### 4.1. Five-Fold Nanotubes $C_{10k}$: Exact Transfer Spectra and $O(1/k)$ Gap Collapse

On a 5-fold nanotube $C_{10k}$ ($w=5$), Lemma [4.1](#lem-belt-cons) forces all three spoke counts $m_1, m_2, m_3$ to be odd positive integers summing to $5$, immediately forcing the unordered multiset $(3,1,1)$ on every cut; hence the *majority color* $j\in\{1,2,3\}$ (the unique color with $m_j=3$) is conserved along the entire tube.

Order the three ports at the north reference vertex $v_0$ as the spoke, the outgoing pentagon edge and the incoming pentagon edge. Let $S_j$ be the set of quotient colorings whose majority spoke color occupies port $j$ at $v_0$. This definition is invariant under global color permutations.

Every coloring in $S_j$ has at most four simple Kempe neighbors outside $S_j$. A switch using the two minority colors fixes the majority matching and its reference port. For either pair consisting of the majority and one minority, four north spokes carry colors of the pair. A switch disjoint from the north cap preserves the sector, and the odd pentagon alone cannot support a bicolored cycle. Every cycle of the pair that meets the cap therefore uses at least two of those four spokes. The cycles of a fixed pair are vertex-disjoint, so at most two meet the cap. Summing over the two pairs bounds the number of distinct sector-changing neighbors by four.

<a id="thm-c10k"></a>

**Theorem 4.2 (Spectral-Gap Collapse and Diameter on $C_{10k}$).**

For $k\ge5$, the five-fold nanotube has two Kempe components, one for each Vigneron residue. Write $H$ for either component and $A_j=H\cap S_j$.

1. *Exact transfer spectrum and parity equipartition.* The unsigned two-belt transfer matrix $M_2$ on the $20$ admissible $(3,1,1)$ cut states with fixed majority color is symmetric, primitive ($\min(M_2^2)_{uv}=12$), with exact Perron eigenvalue $\rho_2 = 14+6\sqrt{5}$. The first $\mathbb{Z}_4$-character block $M_{\chi_1}$ of the parity-graded transfer matrix is Hermitian with exact characteristic polynomial over $\mathbb{Z}[x]$:

   $$
   (x+4)^2(x^2+3x+1)^4(x^2+7x+1)^2(x^2+12x+16)(x^2+27x+81)^2
   $$

   and spectral radius $\mu_1 = (27+9\sqrt{5})/2 \approx 23.5623 < \rho_2$. Moreover, the north signed cap row $a\in\mathbb{Z}[i]^{20}$ satisfies $a(M_{\chi_1}^2 + 12M_{\chi_1} + 16I) = 0$ identically, so the closed parity-difference growth rate is at most $6+2\sqrt{5} < \mu_1 < \rho_2$. Let $D_k = N_{k\bmod 2} - N_{(k\bmod 2)+2}$ denote the difference between the numbers of quotient colorings in the two admissible residues; then $D_{k+4} = -12 D_{k+2} - 16 D_k$ with $(D_2, D_3, D_4, D_5) = (10, -40, -120, 400)$, so $D_k \ne 0$ for every $k\ge 2$ (making $K_{\max}(C_{10k})$ unique for all $k\ge 5$), while the relative equipartition error satisfies $|D_k|/(N_{k\bmod 2} + N_{(k\bmod 2)+2}) = O\big(((6+2\sqrt{5})/\rho_2)^{k/2}\big)$.

2. *Sector volumes, cycle counts and spectral gap.* The sector volumes satisfy

   $$
   \mathrm{vol}_H(A_1)=3\mathrm{vol}_H(A_2),\qquad \mathrm{vol}_H(A_3)=\mathrm{vol}_H(A_2).
   $$

   From the north end, group the first $2n$ belts into $n=\lfloor(k-1)/2\rfloor$ consecutive pairs. Let $X_k$ count all bicolored cycles strictly interior to these pairs. For a uniform quotient coloring in $A_2$,

   $$
   \mathbb E_{A_2} X_k=\gamma n+O(1)=\gamma k/2+O(1),
   \qquad \gamma=4-7\sqrt5/5 .
   $$

   For fixed length parity and fixed residue, $\mathbb E_{A_2}X_k-\gamma n$ converges. In particular the average degree in $A_2$ is $\Theta(k)$. For $k\ge11$, put $b=\lfloor(k-1)/10\rfloor$ and $\delta_5=546/1135$. Then

   $$
   \phi_H(A_2)\le \frac{4}{\delta_5 b},\qquad
   \lambda_2(\mathcal L(H))\le \frac{8}{\delta_5 b}=O(1/k).
   $$

   The unique largest component has diameter $\Omega(k/\log k)$.

**Proof.**

Fix red as the majority color. Every $S_3$-orbit has exactly two such lifts, related by interchanging the two minority names. The action on named colorings is free because all three colors meet at $v_0$. Vigneron residue is constant on each orbit, so half the number of red-majority closed colorings of residue $r$ is precisely the quotient count $N_r$. Paper I [\[1, Theorem 5.1\]](#ref-1) identifies the two residue sets with the connected components for $k\ge5$. The initial values at $k=2,3,4$ count residue sets as well.

For each of the two alternating belt orientations, grade the single-belt transition between the $20$ red-majority cut words by the number of positive Vigneron vertices modulo four. Fourier transformation in that residue splits the $80$-state two-belt transfer into four $20\times20$ character blocks. The unsigned block $M_2$ is symmetric, and $\min_{u,v}(M_2^2)_{uv}=12$. Its two cut-word orbits have nonadjacent and adjacent minority spokes, respectively. Their row sums give

$$
Q=\begin{pmatrix}20&12\\12&8\end{pmatrix},\qquad
Q\binom{\varphi}{1}=(14+6\sqrt5)\binom{\varphi}{1},
\qquad \varphi=(1+\sqrt5)/2 .
$$

Lifting this vector gives a strictly positive eigenvector of $M_2$, so Perron–Frobenius gives $\rho_2=14+6\sqrt5$. Each relevant unsigned cap row and column is nonnegative and nonzero. Thus $N_{k\bmod2}+N_{(k\bmod2)+2}=\Theta(\rho_2^{k/2})$ for both length parities.

For the character $\chi_1(s)=i^s$, the block $M_{\chi_1}$ is Hermitian. Exact Gaussian-integer arithmetic gives the characteristic polynomial in part (1) and the north cap identity $a(M_{\chi_1}^2+12M_{\chi_1}+16I)=0$ (Python Group 3). Let $Z_k$ be the sum of $i^{N_+(c)}$ over closed red-majority colorings. With $r=k\bmod2$, the two lifts per quotient coloring give

$$
Z_k=2(i^r N_r+i^{r+2}N_{r+2})=2i^r D_k .
$$

Adding two belts inserts $M_{\chi_1}$ in this product. The cap identity therefore gives $D_{k+4}=-12D_{k+2}-16D_k$. Closing the first four products gives $(D_2,D_3,D_4,D_5)=(10,-40,-120,400)$.

Both starting pairs $(D_2,D_4)$ and $(D_3,D_5)$ have opposite signs and satisfy $|D_{k+2}|>2|D_k|$. The recurrence then reverses the sign again and gives $|D_{k+4}|>4|D_{k+2}|$. Induction proves that the two residue counts differ at every length. For $k\ge5$ the larger count selects the unique largest component. Finally, the roots of the recurrence are $-6\pm2\sqrt5$, so dividing by the unsigned count gives the relative error in part (1).

*Sector volumes.* Rotation by a fifth of a turn preserves single-cycle switches and hence degrees in the quotient graph. The component sizes are unequal, so the rotation preserves each $H$. Fix a coloring and vary the reference vertex over the north pentagon. Three of the five spokes have the majority color. The other two endpoints are matched to each other by the unique pentagon edge of that color, which occupies the outgoing port once and the incoming port once. Sum these five counts over the colorings of $H$, weighting each by its degree. Rotation makes each of the five reference positions contribute the same sector volume, and hence

$$
5\big(\mathrm{vol}_H(A_1),\mathrm{vol}_H(A_2),\mathrm{vol}_H(A_3)\big)
=(3,1,1)\,\mathrm{vol}(H).
$$

*The conditioned cycle count.* Write $P$ for the two-belt counting matrix on the $80$ pairs (red-majority cut word, accumulated residue modulo four), and $W$ for the corresponding matrix weighted by the number of interior cycles in each filling. Among the $520$ admissible word triples, respectively $160,310,20,30$ contain $0,1,2,3$ such cycles. The north condition and the four possible south closures give the following four-state reduction. With a row vector $a=(2,0,0,0)$, its two matrices are

$$
T=\begin{pmatrix}0&8&4&8\\8&0&8&4\\4&8&8&12\\8&4&12&8\end{pmatrix},
\qquad
J=\begin{pmatrix}0&8&4&4\\8&0&4&4\\4&4&4&16\\4&4&16&4\end{pmatrix}.
$$

Let $e_i$ denote the $i$th coordinate column. For $k=2n+1$, the south columns $z$ are $e_1,e_2$ for residues $1,3$. For $k=2n+2$, they are $2(e_1+e_3),2(e_2+e_4)$ for residues $0,2$, including the unpaired south belt.

Here is an explicit finite check of the reduction. Let $c$ be the direct south closure at residue $1$ on the $80$ states. Form an $80\times4$ incidence matrix $E$. Assign row $i$ to column $1$ when $c_i>0$. Among the remaining rows, assign column $3$ when $(Pc)_i=4$. When $(Pc)_i=8$, assign column $2$ if $(Wc)_i=8$ and column $4$ otherwise. All other rows are zero. Enumerating the belt and cap fillings gives $PE=ET$, $WE=EJ$, north row times $E$ equal to $a$, and the four south closures equal to $Ez$ (Python Group 3). Inserting $W$ successively at each of the $n$ positions now gives

$$
N=aT^n z,\qquad M=a\sum_{i=0}^{n-1}T^i J T^{n-1-i}z .
$$

These are the named population and the sum of $X_k$ with the prescribed north port and residue. Each quotient coloring has two red-majority lifts with the same cycles. Its population and cycle total are therefore $N/2$ and $M/2$, and its uniform mean is $M/N$.

The symmetric matrix $T$ has eigenvalues $\rho=14+6\sqrt5$, $14-6\sqrt5$ and $-6\pm2\sqrt5$. Its positive leading eigenvector is $h=(1,1,\varphi,\varphi)^t$ with $\varphi=(1+\sqrt5)/2$. Set $\Pi=hh^t/(h^th)$ and $\theta=(6+2\sqrt5)/\rho<1$. Then $T^i/\rho^i=\Pi+O(\theta^i)$, $a\Pi z>0$ for each closure, and $h^tJh/(\rho h^th)=\gamma$. In $M/\rho^n$ the leading term is $n\gamma\,a\Pi z$. The two sums with one remainder converge by geometric decay, and the sum with two remainders is $O(n\theta^{n-1})$. Since $N/\rho^n=a\Pi z+O(\theta^n)$, the difference $M/N-n\gamma$ has a finite limit for each closure. A switch strictly within a belt pair fixes all three edges at $v_0$. Different interior cycles have different edge supports and hence give distinct simple neighbors after normalization. This proves the linear lower bound on the average degree within $A_2$.

*A uniform cut bound.* Let $B$ count each two-belt filling once if it contains at least one interior cycle. Direct integer enumeration yields

$$
(P^2 B P^2)_{ij}\ \ge\ \delta_5(P^5)_{ij},\qquad
\delta_5=\frac{546}{1135},
$$

with equality for a positive denominator. These entries count ten-belt fillings with the central pair marked and all ten-belt fillings, respectively, at the same graded endpoints. Fix the exterior of any of the $b$ disjoint ten-belt blocks and the total residue. Each compatible filling gives one completion, with the north event already fixed by the exterior. The conditional proportion with a marked central pair is therefore at least $\delta_5$, on either side of $A_2$. Choosing one interior cycle in each marked block gives distinct neighbors by the reference-vertex argument above. Thus each side $U$ has $\mathrm{vol}_H(U)\ge\delta_5 b\,|U|$. The four-neighbor bound gives $|\partial_H A_2|\le4\min(|A_2|,|H\setminus A_2|)$. These inequalities give the asserted conductance bound, and Cheeger's upper inequality gives the gap bound.

For example, the 720-vertex component at $k=5$ has sector volumes $(2784,928,928)$. Its second sector has $144$ vertices and $128$ edges to its complement, so $\phi_H(A_2)=128/928=4/29$ and $\lambda_2(\mathcal L(H))\le8/29$.

*Diameter.* The unsigned transfer gives $|K_{\max}(C_{10k})|=\Theta(\rho^{k/2})$. Each of the three bicolored factors has at most $10k/4$ cycles, since a cycle has length at least four. Thus the maximum degree $\Delta$ is $O(k)$, which also supplies the upper degree bound in part (2). A ball of radius $D$ has at most $1+\Delta\sum_{i=0}^{D-1}(\Delta-1)^i$ vertices. Taking $D=\mathrm{diam}(K_{\max}(C_{10k}))$ gives $D=\Omega(k/\log k)$.

∎

### 4.2. Conductance and spectral gaps on six-fold nanotubes $C_{12k}$

On a six-fold nanotube $C_{12k}$, the three spoke counts are even and sum to six. By Lemma [4.1](#lem-belt-cons) the triple is the same on every cut of a coloring. Its unordered multiplicities partition the quotient colorings into two sets.

- The *balanced sector* $B_k \coloneqq S_{222}(C_{12k})$, where every cut has spoke-count multiset $(2,2,2)$.

- The *non-balanced sector* $S_{\mathrm{nb}} \coloneqq S_6 \cup S_{42}$, where every cut has spoke-count multiset $(6,0,0)$ (in $S_6$) or $(4,2,0)$ (in $S_{42}$).

As shown in Paper I [\[1, Theorem 5.2\]](#ref-1), the Vigneron parity of $S_{\mathrm{nb}}$ agrees with $B_k$ when $k$ is odd (so $\mathcal{K}(C_{12k})$ is connected, $\beta_{\mathrm{conn}}(C_{12k})=0$), whereas when $k$ is even, $S_{\mathrm{nb}}$ detaches into an opposite-parity component ($\beta_{\mathrm{conn}}(C_{12k})=4$). We now prove that the spectral gap of $K_{\max}(C_{12k})$ collapses as $O(1/k)$ in *both* cases.

<a id="thm-c12k-odd"></a>

**Theorem 4.3 (Odd-Length 6-Fold Exact Conductances).**

For every odd $k\ge 3$, $K_{\max}(C_{12k}) = \mathcal{K}(C_{12k})$ is connected, and the non-balanced subsets $S_6$ and $S_{\mathrm{nb}} = S_6\cup S_{42}$ satisfy the exact conductance identities

$$
\phi(S_6) = \frac{3}{k+4}, \qquad \phi(S_{\mathrm{nb}}) = \frac{3}{k+16}, \qquad \text{and} \qquad \lambda_2\big(\mathcal{L}(K_{\max}(C_{12k}))\big) \le \frac{6}{k+16} = O(1/k).
$$

**Proof.**

We establish the exact degree and boundary counts for *every* coloring in $S_{42}$ and $S_6$ by a finite-state boundary-pairing induction (verified in Group 4 of the Python verifier), together with a uniform volume lower bound for $B_k$.

*Step 1: Distinctness of quotient Kempe neighbors.*

For any coloring $c$ and any color pair $\{i,j\}$, the $\{i,j\}$-factor is a 2-factor of $C_{12k}$. If this factor consists of $2$ cycles, switching either cycle produces the same quotient coloring in $\mathcal{T}/S_3$ (their union is the full $\{i,j\}$-factor, i.e., a global swap of $i$ and $j$). If it consists of $r\ge 3$ cycles, switching distinct cycles produces distinct quotient neighbors (since the symmetric difference of two distinct single-cycle switches is a proper non-empty union of two cycles). Moreover, nontrivial switches on two *different* color pairs preserve different members of the three original perfect matchings, so they always produce distinct quotient neighbors.

*Step 2: Exact degrees in $S_{42}$.*

Fix labels for the majority color (4 spokes) and minority color (2 spokes) in $S_{42}$. On the north hexagon, there are exactly $6$ legal polar cuts (the two minority spokes must be adjacent), each with a unique north-cap filling and exactly $2$ valid continuations per hexagonal belt, yielding $|S_{42}| = 6\cdot 2^{k-1} = 3\cdot 2^k$ quotient colorings. For a capped prefix of $t$ cuts, record for each of the three color pairs the pairing of its open ports on cut $t$. Direct enumeration of all admissible $(4,2,0)$ belt fillings shows that every belt transports the open ports bijectively to the next cut and contains *zero* strictly interior bicolored cycles; hence the transported port-pairing completely determines the prefix state. Starting from the north cap, the $6$ reachable prefix states at $k=1$ recur identically at $k=3$ with the same next belt orientation, closing the induction for all odd $k\ge 1$. Closing any of these $6$ states with the unique compatible south cap yields the full cycle decomposition of all three color pairs: by Step 1, every coloring in $S_{42}$ has exact degree $4$ in $\mathcal{K}(C_{12k})$, partitioned as $1$ neighbor in $S_6$, $2$ neighbors in $S_{42}$, and $1$ neighbor in $B_k$. Thus $\mathrm{vol}(S_{42}) = 4\cdot 3\cdot 2^k = 12\cdot 2^k$, $|E(S_{42}, S_6)| = 3\cdot 2^k$, and $|E(S_{42}, B_k)| = 3\cdot 2^k$.

*Step 3: Exact degrees in $S_6$.*

In $S_6$, all $6$ spokes on every cut carry the same color (say color $1$); fixing the north-cap phase leaves $2$ alternating $\{2,3\}$-phases on each of the $k$ cuts, giving $|S_6| = 2^k$ quotient colorings. Every state in $S_6$ has $k+1$ horizontal $\{2,3\}$-rings—namely the $2$ hexagonal caps (6-cycles) and the $k-1$ hexagonal-belt rings (12-cycles)—contributing $k+1$ neighbors inside $S_6$ for all $k\ge 3$ (by Step 1, since $k+1\ge 4\ge 3$). For the two color pairs $\{1,2\}$ and $\{1,3\}$ containing the spoke color, tracking their open-port pairings from the north cap gives $2$ reachable prefix states whose sets at $k=2$ and $k=4$ coincide with the same next belt orientation. At every odd $k\ge 3$, closing with the south cap splits $S_6$ evenly ($2^{k-1}$ states each): one south phase gives $0$ outgoing neighbors to $S_{42}$ (degree $k+1$), and the other gives $6$ outgoing neighbors to $S_{42}$ (degree $k+7$). No single Kempe switch connects $S_6$ directly to $B_k$. Therefore

$$
\mathrm{vol}(S_6) = (k+4)\,2^k, \qquad |E(S_6, S_{42})| = 3\cdot 2^k, \qquad \mathrm{vol}(S_{\mathrm{nb}}) = \mathrm{vol}(S_6)+\mathrm{vol}(S_{42}) = (k+16)\,2^k,
$$

and $|E(S_{\mathrm{nb}}, B_k)| = 3\cdot 2^k$.

*Step 4: Complementary volume bound.*

Let $N_B(k) = |B_k|$. At the base length $k=3$ ($C_{36}$), direct enumeration (Group 4 of the Python verifier) gives $N_B(3)=120$ and exact volumes $\mathrm{vol}(S_6)=56$, $\mathrm{vol}(S_{42})=96$, and $\mathrm{vol}(B_3)=624 > 152 = \mathrm{vol}(S_{\mathrm{nb}})$ (note that the volume comparison settles $k=3$, even though $N_B(3) = 120 < 152$). For all odd $k\ge 5$, form the $90\times 90$ nonnegative two-belt transfer matrix $M$ on labelled $(2,2,2)$ cut states (detailed in Theorem [4.4](#thm-c12k-even) below) and the $90$-entry balanced cap-count vector $v_{\mathrm{cap}}$. Direct integer arithmetic (Group 5 of the Python verifier) verifies that for both belt orientations, $(M v_{\mathrm{cap}})_u \ge 20\,(v_{\mathrm{cap}})_u$ and $(M^T v_{\mathrm{cap}})_u \ge 20\,(v_{\mathrm{cap}})_u$ entrywise, whence $N_B(k+2) \ge 20\,N_B(k)$ for all $k\ge 3$. At $k=5$, $N_B(5) = 12{,}032 > (5+16)2^5 = 672$, and since $20(k+16) > 4(k+18)$ for all $k\ge 5$, induction yields $N_B(k) > (k+16)2^k = \mathrm{vol}(S_{\mathrm{nb}})$ for every odd $k\ge 5$. Because $\mathcal{K}(C_{12k})$ is connected, every vertex in $B_k$ has degree at least $1$, so $\mathrm{vol}(B_k) \ge N_B(k) > \mathrm{vol}(S_{\mathrm{nb}}) > \mathrm{vol}(S_6)$ for all odd $k\ge 5$ (and directly $\mathrm{vol}(B_3)=624 > 152 > 56$ at $k=3$). Thus $\mathrm{vol}(S_6)$ and $\mathrm{vol}(S_{\mathrm{nb}})$ are the smaller sides of their respective cuts for every odd $k\ge 3$, yielding $\phi(S_6)=\frac{3}{k+4}$, $\phi(S_{\mathrm{nb}})=\frac{3}{k+16}$, and $\lambda_2(\mathcal{L}(K_{\max}(C_{12k}))) \le 2\phi(S_{\mathrm{nb}}) = \frac{6}{k+16}$.

∎

We next resolve the even-length 6-fold nanotube family, showing that even after $S_{\mathrm{nb}}$ detaches into a separate parity component, the remaining balanced component $K_{\max}(C_{12k}) = B_k$ still suffers an $O(1/k)$ spectral-gap collapse.

<a id="thm-c12k-even"></a>

**Theorem 4.4 (Even-Length 6-Fold Spectral-Gap Collapse).**

For every even $k\ge 4$, the largest Kempe component of $C_{12k}$ is the balanced sector $K_{\max}(C_{12k}) = B_k = S_{222}(C_{12k})$ (while $S_{\mathrm{nb}}$ forms an opposite-parity component, giving $\beta_{\mathrm{conn}}(C_{12k})=4$). Let $S\subset B_k$ be the $S_3$-invariant subset of balanced colorings in which two opposite north spokes $e_0, e_3$ have the same color. Then for every even $k\ge 8$ (so $b=\lfloor(k-1)/6\rfloor \ge 1$),

$$
\phi(S) \le \frac{4}{\delta_6\lfloor(k-1)/6\rfloor} \qquad \text{and} \qquad \lambda_2\big(\mathcal{L}(K_{\max}(C_{12k}))\big) \le \frac{8}{\delta_6\lfloor(k-1)/6\rfloor} = O(1/k),
$$

where $\delta_6 = 1636/2251 \approx 0.726788$.

**Proof.**

By Paper I [\[1, Theorem 5.2\]](#ref-1), for even $k\ge 4$ the balanced sector $B_k$ and non-balanced sector $S_{\mathrm{nb}}$ are the two connected components of $\mathcal{K}(C_{12k})$. At $k=4$, $|B_4|=992 > |S_{\mathrm{nb}}| = 4\cdot 2^4 = 64$, and the recurrence $|B_{k+2}|\ge 20|B_k|$ from Theorem [4.3](#thm-c12k-odd) ensures $|B_k| > 4\cdot 2^k$ for all even $k\ge 4$, so $K_{\max}(C_{12k}) = B_k$.

Number the six north spokes cyclically $e_0,e_1,\dots,e_5$ and define $S = \{[c]\in B_k : c(e_0) = c(e_3)\}$. Equality of colors on $(e_0,e_3)$ is invariant under global $S_3$-relabelling. Among the $24$ labelled fillings of the north polar hexagon whose boundary cut is balanced of type $(2,2,2)$, exactly $12$ satisfy $c(e_0)=c(e_3)$ and $12$ satisfy $c(e_0)\ne c(e_3)$ (Group 5 of the Python verifier). Any Kempe switch crossing the cut $\partial S$ must recolor at least one of $e_0$ or $e_3$. Each spoke belongs to one bicolored cycle for each of its $2$ color pairs, so every vertex in $B_k$ has at most $4$ neighbors across $\partial S$, giving

$$
|E(S, B_k\setminus S)| \le 4\min(|S|,\, |B_k\setminus S|).
$$

To lower-bound the volume of *both* sides $S$ and $B_k\setminus S$, form the $90\times 90$ integer transfer matrix $M$ indexed by the $\binom{6}{2,2,2}=90$ labelled permutations of $(1,1,2,2,3,3)$, where $M_{uv}$ counts admissible fillings of two successive hexagonal belts of orientations $(+,-)$ between cut states $u$ and $v$, and let $W_{uv}$ count those two-belt fillings that contain at least one bicolored cycle strictly inside the two belts. Exact integer enumeration (Group 5 of the Python verifier) establishes

$$
\sum_{u,v} M_{uv} = 8{,}616, \qquad \sum_{u,v} W_{uv} = 5{,}412, \qquad \min_{u,v} (M^2)_{uv} = 9 > 0.
$$

For $k=4$, direct enumeration confirms that both $S$ and $B_4\setminus S$ are non-empty ($736$ and $256$ states; Remark [4.5](#rem-c48)); for every even $k\ge 6$, the $k-1\ge 5$ belts contain four consecutive belts yielding the strictly positive matrix $M^2 > 0$, followed by at least one remaining belt and a compatible south cap, ensuring that both $S$ and $B_k\setminus S$ are non-empty. For a block of *six* consecutive belts with the middle two belts marked by $W$, exact rational arithmetic over all $90\times 90$ endpoint pairs yields the uniform lower bound

$$
\delta_6 \coloneqq \min_{(M^3)_{uv}>0} \frac{(M W M)_{uv}}{(M^3)_{uv}} = \frac{1636}{2251} > 0.
$$

Now let $k\ge 8$ be even, and partition the $k-1$ hexagonal belts of $C_{12k}$ into $b = \lfloor(k-1)/6\rfloor \ge 1$ disjoint 6-belt blocks plus a remainder of fewer than $6$ belts. Under the uniform counting measure on labelled balanced colorings, fixing the coloring outside a given 6-belt block fixes its two boundary cut states $(u,v)$, and each compatible interior filling of the block produces exactly one completion of that exterior. Consequently, conditioning on *either* event $c(e_0)=c(e_3)$ or $c(e_0)\ne c(e_3)$ (both of which depend solely on the north cap, outside the interior blocks) preserves the uniform lower bound $\delta_6$ on the conditional probability that each block contains a strictly interior bicolored cycle. Every quotient coloring in $B_k$ has exactly $6$ labelled lifts, so the same lower bound $\delta_6$ holds in the uniform measure on $S$ and on $B_k\setminus S$. Each marked block supplies a Kempe switch strictly inside its middle two belts; switches from distinct blocks have disjoint edge supports and fix the reference vertex $v_0$ on the north cap, so they produce distinct neighbors in $K_{\max}(C_{12k})$. By linearity of expectation, the average degree on *each* side ($S$ and $B_k\setminus S$) is at least $\delta_6 b$. Therefore

$$
\min\big(\mathrm{vol}(S),\,\mathrm{vol}(B_k\setminus S)\big) \ge \delta_6 b \min(|S|,\,|B_k\setminus S|),
$$

whence $\phi(S) \le \frac{4}{\delta_6 b}$ and Cheeger's inequality yields $\lambda_2(\mathcal{L}(K_{\max}(C_{12k}))) \le 2\phi(S) \le \frac{8}{\delta_6\lfloor(k-1)/6\rfloor} = O(1/k)$.

∎

<a id="rem-c48"></a>

**Remark 4.5 (Direct $C_{48}$ check and revised odd/even dichotomy).**

At $k=4$ ($C_{48}$), direct enumeration of the $992$ balanced quotient colorings gives $736$ in the equality sector and $256$ in its complement. Their volumes are $6184$ and $1808$, with $464$ crossing edges and maximum cut degree $4$ (Python Group 5). Thus $\phi(S)=464/1808=29/113$ and $\lambda_2(\mathcal L(B_4))\le58/113$. Together with Theorems [4.3](#thm-c12k-odd) and [4.4](#thm-c12k-even), this identifies the odd/even distinction in global connectivity and gives a vanishing spectral gap along each subsequence.

## 5. The Fullerene Census, Numerical Spectra, and Open Problems

### 5.1. Exact Branching and Parity-Tunneling Census ($C_{20}$–$C_{60}$)

We ran our compiled C++17 census engine (`fullerene_kempe_census.cpp`) across all $20$ nonempty House of Graphs fullerene planar-code catalogues through $60$ vertices [\[10\]](#ref-10), [\[6\]](#ref-6) ($5{,}770$ distinct isomers in Atlas spiral order). Every isomer was analyzed exactly for its Kempe class partition, Vigneron parities, $\beta_{\mathrm{conn}}$, $\beta_{\mathrm{same}}$, and tie-quantified opposite-parity star-hub coverage. Table [1](#tab-census) summarizes the per-order statistics.

<a id="tab-census"></a>

**Table 1.** Exact branching and parity-tunneling census across all $5{,}770$ House of Graphs fullerenes $C_{20}$–$C_{60}$. Here $\text{Frag}$ counts single-parity fragmented isomers ($\beta_{\mathrm{same}}>0$), and $\text{Tunn}$ counts strict parity tunneling ($\beta_{\mathrm{same}}>\beta_{\mathrm{conn}}$).

| $\vert V\vert$ | Isomers | Frag | Frag % | Tunn | $\max\beta_{\mathrm{conn}}$ | $\vert V\vert$ | Isomers | Frag | Frag % | Tunn | $\max\beta_{\mathrm{conn}}$ |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 20 | 1 | 1 | 100.0 | 0 | 4 | 42 | 45 | 28 | 62.2 | 1 | 4 |
| 24 | 1 | 0 | 0.0 | 0 | 4 | 44 | 89 | 87 | 97.8 | 7 | 4 |
| 26 | 1 | 1 | 100.0 | 0 | 2 | 46 | 116 | 102 | 87.9 | 3 | 4 |
| 28 | 2 | 0 | 0.0 | 0 | 6 | 48 | 199 | 173 | 86.9 | 4 | 4 |
| 30 | 3 | 1 | 33.3 | 0 | 4 | 50 | 271 | 204 | 75.3 | 11 | 4 |
| 32 | 6 | 5 | 83.3 | 0 | 4 | 52 | 437 | 422 | 96.6 | 14 | 4 |
| 34 | 6 | 3 | 50.0 | 0 | 4 | 54 | 580 | 524 | 90.3 | 7 | 4 |
| 36 | 15 | 12 | 80.0 | 2 | 4 | 56 | 924 | 790 | 85.5 | 14 | 4 |
| 38 | 17 | 13 | 76.5 | 0 | 4 | 58 | 1,205 | 997 | 82.7 | 16 | 4 |
| 40 | 40 | 30 | 75.0 | 5 | 4 | 60 | 1,812 | 1,792 | 98.9 | 26 | 4 |

**Total ($5{,}770$):** Frag $= 5{,}185$ ($89.9\%$), Tunn $= 110$; all $5{,}765$ isomers ($30\le |V|\le 60$) have $\beta_{\mathrm{conn}}\le 4$.

**Global and within-parity distributions.**

Across all $5{,}770$ fullerenes, the exact distributions are:

$$
\begin{aligned}
\beta_{\mathrm{conn}} &\in \{0:\ 7,\quad 2:\ 4,\quad 4:\ 5{,}758,\quad 6:\ 1\}, \\
\beta_{\mathrm{same}} &\in \{0:\ 585,\quad 2:\ 938,\quad 4:\ 4{,}137,\quad 6:\ 77,\quad 8:\ 31,\quad 10:\ 2\}.
\end{aligned}
$$

The tetrahedral fullerene $C_{28}(T_d)$ is the unique isomer with $\beta_{\mathrm{conn}}=6$ in the verified catalogue. All $5{,}765$ isomers of order $30\le |V|\le 60$ satisfy $\beta_{\mathrm{conn}}\le 4$ (the five smaller isomers have orders $20, 24, 26, 28, 28$), extending the empirical verification of Paper I's Conjecture 7.1 sevenfold. Meanwhile, $5{,}185$ isomers ($89.9\%$) exhibit single-parity fragmentation, and $110$ exhibit strict parity tunneling ($\beta_{\mathrm{same}} > \beta_{\mathrm{conn}}$), with $\beta_{\mathrm{same}}$ reaching $10$ on two $C_{46}$ isomers while $\beta_{\mathrm{conn}}=4$.

**Tie-quantified opposite-parity star-hub tunneling.**

Call a two-parity fragmented fullerene an *opposite-parity star-hub* graph if one can select a largest Kempe class $H_{\pi}$ in each parity sector $\pi$ such that every Kempe class in the opposite sector lies at branching distance $4$ from $H_\pi$. Because some isomers have tied largest classes within a parity sector (for example, $`C_{40}\#23`$ has class sizes $(124,2)$ in one sector and $(1,1)$ in the other, where only one of the two singletons covers both opposite classes at distance $4$), the star-hub count depends on how ties are quantified. Across all $5{,}179$ two-parity fragmented isomers in $C_{20}$–$C_{60}$, exactly $9$ isomers are tie-sensitive:

- *Existential* (there exists a choice of largest hubs covering all opposite classes at distance $4$): $\mathbf{5{,}072 / 5{,}179}$ ($\mathbf{97.93\%}$).

- *Universal* (every choice of largest hubs works): $\mathbf{5{,}063 / 5{,}179}$ ($\mathbf{97.76\%}$).

(Under a deterministic tie-break on the $9$ tie-sensitive records, selecting the earliest-discovered largest class in each sector gives $5{,}066/5{,}179 = 97.82\%$, whereas selecting the latest-discovered gives $5{,}067/5{,}179 = 97.84\%$. On the $654$ two-parity fragmented isomers in $C_{20}$–$C_{50}$, $7$ are tie-sensitive, giving $612/654 = 93.6\%$ existential and $605/654 = 92.5\%$ universal, reproduced directly by the C++ census in `--planar-code` mode.)

**Period-8 fragmentation wave.**

Table [1](#tab-census) exhibits a pronounced modulo-8 oscillation in single-parity fragmentation across the sampled orders, peaking at $V\equiv 4\pmod 8$ ($C_{44}$: $97.8\%$, $C_{52}$: $96.6\%$, $C_{60}$: $98.9\%$) and dipping at $V\equiv 2\pmod 8$ ($C_{42}$: $62.2\%$, $C_{50}$: $75.3\%$, $C_{58}$: $82.7\%$). Per-order class-size counts (reproduced by `--planar-code`) across $36\le |V|\le 50$ show that for $V\equiv 4\pmod 8$, $12/15$ ($80.0\%$) of $C_{36}$ isomers and $78/89$ ($87.6\%$) of $C_{44}$ isomers—combined $90/104$ ($86.5\%$)—contain at least one singleton Kempe class ($|K_i|=1$), whereas for $V\equiv 2\pmod 8$, $11/45$ ($24.4\%$) of $C_{42}$ isomers and $94/271$ ($34.7\%$) of $C_{50}$ isomers—combined $105/316$ ($33.2\%$)—contain a size-2 class. Structurally, any all-Hamiltonian Tait coloring (whose three 2-color factors are all Hamilton cycles) is necessarily an isolated singleton in $\mathcal{K}(G)$, because swapping an entire 2-color factor is a global color permutation. This mechanism explains why an all-Hamiltonian coloring forms an isolated singleton; whether it produces single-parity fragmentation also depends on the presence of other classes in its parity sector, and explaining why singleton prevalence oscillates modulo $8$ with $|V|$ remains an open empirical observation.

### 5.2. Numerical Spectral Landscape ($C_{20}$–$C_{54}$ and $C_{60}$ Benchmarks)

Across all $1{,}829$ fullerenes through $C_{54}$, exactly $1{,}828$ isomers have a nontrivial maximum-size Kempe component ($M_{\max}\ge 2$) with a defined normalized Laplacian gap; the sole exception is the dodecahedron $C_{20}$, whose $10$ Tait colorings modulo $S_3$ are isolated singletons ($M_{\max}=1$, excluded from both counts). Because three isomers have tied maximum-size components, these $1{,}828$ isomers contribute exactly $1{,}838$ nontrivial maximum-size components in total. Using our C++ exporter (`--export-kmax`) together with the Python driver (`--catalogue-spectra`), we computed numerical normalized Laplacian gaps (12-digit output, all eigenpair residuals $<10^{-10}$) across all $1{,}838$ maximum-size components through $C_{54}$ and across a targeted $6$-isomer $C_{60}$ benchmark set (Atlas records $598, 937, 1221, 1374, 1477$, and $1812 = C_{60}(I_h)$).

**Tied maximum-size components.**

The three isomers through $C_{54}$ with tied maxima account for the ten additional components:

- $`C_{30}\#3`$: $8$ tied maxima of size $2$, all with $\lambda_2 = 2$;

- $`C_{44}\#73`$: $3$ pairwise isomorphic tied maxima of size $26$, all with $\lambda_2 \approx 0.06063612$;

- $`C_{46}\#59`$ ($|\mathcal{T}/S_3|=279$): $2$ tied maxima of size $136$ with distinct gaps $\lambda_2(\mathcal{L}(K_{\pi=1})) \approx 0.06440843$ ($\mathrm{diam}=9$) and $\lambda_2(\mathcal{L}(K_{\pi=3})) \approx 0.03395509$ ($\mathrm{diam}=10$), giving $\lambda_2^{\min}\approx 0.03395509$ and $\lambda_2^{\max}\approx 0.06440843$.

The order-specific statistics reported below for $C_{50}, C_{52}, C_{54}$ are unaffected by these ties.

<a id="tab-spectra"></a>

**Table 2.** Verified slow-mixing fullerene Kempe benchmarks (Atlas spiral indexing) vs. $C_{60}(I_h)$ (record 1812). Component sizes, diameters, bridge/articulation counts, numerical $\lambda_2$ (residual $<10^{-10}$), and Fiedler sweep cuts are printed directly by `--export-kmax` $+$ `--catalogue-spectra`; articulation separator sizes and edge-pair IDs (0-based exporter numbering) are computed from the exported edge lists.

| Isomer (Atlas) | $\vert \mathcal{T}/S_3\vert$ | $\vert K_{\max}\vert$ | $\lambda_2(\mathcal{L}(K_{\max}))$ | $\mathrm{diam}$ | Bottleneck structure |
| --- | --- | --- | --- | --- | --- |
| $`C_{48}\#58`$ | $437$ | $222$ | $0.00660948$ | $13$ | $4$ articulation vertices; one separates $40$ from $181$ states |
| $`C_{50}\#236`$ | $439$ | $256$ | $0.00748051$ | $13$ | $1$ bridge separates $23$ from $233$ states ($+34$ leaf bridges) |
| $`C_{52}\#177`$ | $676$ | $420$ | $0.00249242$ | $16$ | $32$ leaf bridges; 2-edge sweep cut $(143,225),(283,314)$ isolates $106$ states ($\phi \le 2/466 \approx 0.004292$) |
| $`C_{60}\#598`$ | $2{,}307$ | $1{,}242$ | $0.00552211$ | $22$ | $47$ leaf bridges; 2-edge sweep cut $(1108,1192),(1180,1211)$ isolates $28$ states ($\phi \le 2/72 \approx 0.027778$) |
| $C_{60}(I_h)$ (#1812) | $3{,}190$ | $1{,}680$ | $0.05391490$ | $10$ | $0$ bridges, $0$ articulation vertices ($9.76\times$ larger gap than $`C_{60}\#598`$) |

Within fixed vertex orders, $\lambda_2(\mathcal{L}(K_{\max}))$ (and equivalently the half-lazy relaxation time $t_{\mathrm{rel}} = 2/\lambda_2$) spans more than an order of magnitude—reaching a max/min ratio of $49.0306$ across the $437$ isomers of $C_{52}$ and a $9.76\times$ ratio between $C_{60}(I_h)$ and $`C_{60}\#598`$ (Table [2](#tab-spectra)). Across orders $C_{50}, C_{52}, C_{54}$, the marginal Pearson correlation between $\lambda_2(\mathcal{L}(K_{\max}))$ and pentagon-adjacency count $e_{55}$ is weak ($r\approx +0.054524$, $+0.279049$, and $+0.061398$, respectively). While marginal correlations and cut upper bounds do not determine total-variation mixing times or partition a gap ratio into causal fractions, the explicit witnesses in Table [2](#tab-spectra) show directly that the slowest benchmark components possess macroscopic bottlenecks (articulation vertices, bridges, or a 2-edge sweep cut with $\phi\le 2/466$ on $`C_{52}\#177`$), whereas $C_{60}(I_h)$ has zero bridges and zero articulation vertices.

### 5.3. 3-Legged Punctures and Open Problems on the Planar $\lambda_c=5$ Boundary

Why does Lemma [3.1](#lem-partial-trunc) amplify branching counts by replacing a vertex with a triangle? Define a *3-legged puncture* $G-v$ of a 3-edge-colorable cubic graph $G$ by deleting one vertex $v$ and leaving its three incident half-edges as terminals. When all three terminal colors are permuted simultaneously (corresponding to a branching vertex $v\in V_3(H)$), the minimum number of internal branching vertices forced inside $G-v$ equals $3$ for $G=K_4$ (the triangle gadget, driving Corollary [3.2](#cor-iterated)). By contrast, exact enumeration (Group 6 of the Python verifier) shows that for $Q_3$, $\mathrm{Prism}_5$, $C_{20}$, $C_{24}$, and *every one of the $28$ vertex punctures* of $C_{28}(T_d)$, the minimum internal branching count under a full 3-terminal color change is $1$.

Two important distinctions must be observed. First, dropping planarity breaks this phenomenon immediately: the triangle-free non-planar cubic graph $P(9,2)$ (generalized Petersen graph) has a unique Tait coloring modulo $S_3$ [\[4\]](#ref-4), so every proper 3-coloring of its three puncture terminals extends uniquely across $P(9,2)-v$, forcing all $17$ internal vertices to branch whenever all three terminal colors change. Second, in the planar setting, inserting any nontrivial cyclic 3-pole into a cyclic complement automatically introduces a cyclic 3-edge cut, so local 3-pole amplification is logically distinct from the cyclically 5-edge-connected ($\lambda_c=5$) regime. We therefore state the two overarching planar open problems cleanly:

<a id="conj-lc5"></a>

**Conjecture 5.1 (Planar $\lambda_c=5$ Branching Saturation).**

Every cyclically 5-edge-connected ($\lambda_c=5$) plane cubic graph $G$ satisfies $\beta_{\mathrm{conn}}(G)\le 6$, and every such graph with $|V(G)|\ge 30$ satisfies $\beta_{\mathrm{conn}}(G)\le 4$. In particular, this holds for all fullerenes (Paper I, Conjecture 7.1), now verified across all $5{,}770$ isomers through $C_{60}$.

<a id="prob-bsame"></a>

**Open Problem 5.2 (Within-Parity Thresholds on Fullerenes).**

Does there exist an absolute constant $C$ such that $\beta_{\mathrm{same}}(G)\le C$ for every fullerene $G$, or can $\beta_{\mathrm{same}}(G)$ grow unboundedly along a family of fullerenes (or $\lambda_c=5$ plane cubic graphs) while $\beta_{\mathrm{conn}}(G)$ remains bounded?

## 6. Reproducibility and Claim-to-Check Mapping

The Lean library proves the eight numbered lemmas, corollaries and theorems in Sections 3 and 4. It also proves the protected-family thresholds in Remark [3.4](#rem-slopes) and the finite polar-cut bounds at $C_{50}$ and $C_{48}$. The theorem map in `lean/README.md` gives the declarations, hypotheses and dependency pins. With Lean 4.36.0, run the following commands from the `lean` directory.

```sh
lake build
lake env lean Audit.lean
lake env lean Replay.lean
```

The audit covers $268$ declarations. Of these, $56$ use only standard Lean axioms or none, and $212$ also use native computation certificates for finite calculations. Kernel replay covers all $89$ mathematical modules and the root. The integer census, numerical spectra and puncture examples in Section 5 have separate computational checks. Conjecture 5.1 and Open Problem 5.2 remain open.

The companion files are `verify_parity_tunneling.py` (Python 3.10+, NumPy, SciPy and SymPy) and `fullerene_kempe_census.cpp` (C++17). The default Python run executes the six groups in Table [3](#tab-repro), and the C++ self-test constructs eight graphs. Both run without external input. The catalogue modes take the House of Graphs planar-code files [\[10\]](#ref-10). The optional record indices are one-based. From the manuscript directory, for example,

```sh
python3 verify_parity_tunneling.py
c++ -std=c++17 -O3 fullerene_kempe_census.cpp -o fullerene_kempe_census
./fullerene_kempe_census --self-test
./fullerene_kempe_census --planar-code Fullerenes_46
python3 verify_parity_tunneling.py --catalogue-spectra \
    ./fullerene_kempe_census Fullerenes_46 59
```

<a id="tab-repro"></a>

**Table 3.** Independent finite checks and catalogue computations. The Lean declarations for the general statements are listed in the theorem map.

| Manuscript result | Program | Check |
| --- | --- | --- |
| Lem. [3.1](#lem-partial-trunc), Cor. [3.2](#cor-iterated), Thm. [3.3](#thm-tunneling) | Python 1 | $`C_{40}\#11`$ has class sizes $92,58,1$ and residues $2,0,2$. All $552$ same-parity comparisons give $n_3\ge6$, $\vert V_3\cap U_0\vert \ge4$ with three joint witnesses. The 110-vertex iterate has thresholds $4$ and $14$. |
| Remark [3.4](#rem-slopes) | Python 1 | Both Atlas rotations, their complete class partitions, all relative profiles, the cost-four stars and satellite thresholds $(5,3)$ and $(7,3)$. |
| Theorem [3.5](#thm-le2k4) | Python 2 | Explicit 36-vertex, 54-edge plane isomorphism and all $1200$ relative comparisons, with minimum lifted cost $8$. |
| Lem. [4.1](#lem-belt-cons), Thm. [4.2](#thm-c10k) | Python 3, C++ | $600$ belt transitions, $520$ two-belt fillings, exact transfer spectra, signed cap recurrence, conditioned first moment and $\delta_5=546/1135$. Direct sector volumes, cycle counts and cut boundaries for all four components at $k=5,6$. |
| Theorem [4.3](#thm-c12k-odd) | Python 4, 5 | Boundary-pairing induction for $S_{42}$ and $S_6$, the volumes $(56,96,624)$ at $k=3$, and the factor-$20$ cap-growth certificate. |
| Thm. [4.4](#thm-c12k-even), Rem. [4.5](#rem-c48) | Python 5 | The $90$-state transfer and its marked-window matrix give $\delta_6=1636/2251$. All $24$ cap fillings and the $C_{48}$ cut are enumerated directly. |
| Section 5.1 | C++ census | The $20$ catalogues through $C_{60}$ give the thresholds, fragmentation, singleton and size-two counts, and the two tie conventions for star hubs. |
| Section 5.2 | C++ and Python | Export all tied largest components and compute their gaps, residuals, diameters, bridges and sweep cuts. The edge lists and catalogue records determine the separators, pentagon adjacencies and correlations. |
| Section 5.3 | Python 6 | The minimum internal branching is $3$ for $K_4$ and $1$ for $Q_3$, $\mathrm{Prism}_5$, $C_{20}$, $C_{24}$ and each of the $28$ punctures of $C_{28}(T_d)$. |

## References

<a id="ref-1"></a>

[1] G. 4 Neon, G. 6.2 Astra, and Igniz, *Branching complexity of Tait-coloring reconfiguration on plane cubic graphs and fullerenes*, [Paper I of this series](https://github.com/Rongjun-ANU/AI4MATH/blob/a664f96c603bd03f62a3cc6ed418de9f5300b0f3/Tait_Reconfig/branching_reconfiguration_fullerenes.md) (2026).

<a id="ref-2"></a>

[2] G. 4 Neon, G. 6.2 Astra, and Igniz, *Unbounded branching complexity of Tait-coloring reconfiguration on toroidal fullerenes*, [Paper II of this series](https://github.com/Rongjun-ANU/AI4MATH/blob/a664f96c603bd03f62a3cc6ed418de9f5300b0f3/toroidal_tait_reconfig/toroidal_tait_reconfiguration.md) (2026).

<a id="ref-3"></a>

[3] S.-M. belcastro and R. Haas, *Counting edge-Kempe-equivalence classes for 3-edge-colored cubic graphs*, Discrete Mathematics **325** (2014), 77–84. [arXiv:1209.1730](https://arxiv.org/abs/1209.1730).

<a id="ref-4"></a>

[4] S.-M. belcastro and R. Haas, *Triangle-free uniquely 3-edge colorable cubic graphs*, Contributions to Discrete Mathematics **10** (2015), no. 2, 39–44. [Journal article](https://cdm.ucalgary.ca/article/view/62320).

<a id="ref-5"></a>

[5] S.-M. belcastro and R. Haas, *Edge-Kempe-equivalence graphs of class-1 regular graphs*, Australasian Journal of Combinatorics **69** (2017), no. 2, 197–214. [Journal article (PDF)](https://ajc.maths.uq.edu.au/pdf/69/ajc_v69_p197.pdf).

<a id="ref-6"></a>

[6] G. Brinkmann, J. Goedgebeur, and B. D. McKay, *The generation of fullerenes*, Journal of Chemical Information and Modeling **52** (2012), no. 11, 2910–2918. [arXiv:1207.7010](https://arxiv.org/abs/1207.7010).

<a id="ref-7"></a>

[7] F. R. K. Chung, *Spectral Graph Theory*, CBMS Regional Conference Series in Mathematics, vol. 92, American Mathematical Society, 1997. [doi:10.1090/cbms/092](https://doi.org/10.1090/cbms/092).

<a id="ref-8"></a>

[8] S. Fisk, *Geometric coloring theory*, Advances in Mathematics **24** (1977), no. 2, 298–340. [doi:10.1016/S0001-8708(77)80048-0](https://doi.org/10.1016/S0001-8708(77)80048-0).

<a id="ref-9"></a>

[9] L. Green and S. Li, *Polyhedra with hexagonal and triangular faces and three faces around each vertex*, Annals of Combinatorics **29** (2025), 461–490. [arXiv:2306.15820](https://arxiv.org/abs/2306.15820).

<a id="ref-10"></a>

[10] House of Graphs, *Fullerene catalogues (planar_code format, $C_{20}$–$C_{60}$)*, [houseofgraphs.org/meta-directory/fullerenes](https://houseofgraphs.org/meta-directory/fullerenes).

<a id="ref-11"></a>

[11] D. A. Levin and Y. Peres (with contributions by E. L. Wilmer), *Markov Chains and Mixing Times*, 2nd ed., American Mathematical Society, 2017. [Authors' book site](https://pages.uoregon.edu/dlevin/MARKOV/).

<a id="ref-12"></a>

[12] B. Mohar and J. Salas, *On the non-ergodicity of the Swendsen–Wang–Kotecký algorithm on the Kagomé lattice*, Journal of Statistical Mechanics: Theory and Experiment (2010), P05016. [arXiv:1002.4279](https://arxiv.org/abs/1002.4279).

<a id="ref-13"></a>

[13] K. Ozeki, *Kempe equivalence classes of cubic graphs embedded on the projective plane*, Combinatorica **42** (2022), 1451–1480. [doi:10.1007/s00493-021-4330-2](https://doi.org/10.1007/s00493-021-4330-2).

<a id="ref-14"></a>

[14] I. Pivotto and G. Royle, *Highly-connected planar cubic graphs with few or many Hamilton cycles*, preprint (2019). [arXiv:1901.10683](https://arxiv.org/abs/1901.10683).

<a id="ref-15"></a>

[15] A. Sinclair and M. Jerrum, *Approximate counting, uniform generation and rapidly mixing Markov chains*, Information and Computation **82** (1989), no. 1, 93–133. [doi:10.1016/0890-5401(89)90067-9](https://doi.org/10.1016/0890-5401(89)90067-9).

<a id="ref-16"></a>

[16] J.-S. Wang, R. H. Swendsen, and R. Kotecký, *Antiferromagnetic Potts models*, Physical Review Letters **63** (1989), no. 2, 109–112. [doi:10.1103/PhysRevLett.63.109](https://doi.org/10.1103/PhysRevLett.63.109).
