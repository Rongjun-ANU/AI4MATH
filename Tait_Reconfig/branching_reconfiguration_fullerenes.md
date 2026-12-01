# Branching Complexity of Tait-Coloring Reconfiguration on Plane Cubic Graphs and Fullerenes

**[Author Name]**  
*[Affiliation / Department, Institution, City, Country] · Email: `[email@institution.edu]`*

---

## Abstract

Kempe equivalence of Tait colorings ($3$-edge-colorings) on cubic graphs corresponds to reconfiguring colorings via disjoint alternating cycles ($n_3 = 0$). When the Kempe reconfiguration graph is disconnected, any transition between two Tait colorings $c_1, c_2$ requires a non-empty set $V_3(c_1 + c_2)$ of *branching vertices* where all three incident edges change color. We introduce a hierarchy of reconfiguration graphs $\mathcal{R}_k(G)$ allowing transitions with $n_3(c_1, c_2) = |V_3(c_1 + c_2)| \le k$, and define the *minimum cross-class branching number* $\beta_{\min}(G)$ and the *reconfiguration branching threshold* $\beta_{\mathrm{conn}}(G)$.

We establish four main theoretical results and an exhaustive computational census covering $831$ fullerene isomers:

1. **Skeleton structure and linear growth at $\lambda_c = 3$:** Every transition difference $\mathrm{supp}(c_1+c_2)$ decomposes uniquely into Kempe cycles plus a subdivision of a loopless, bridgeless, properly $3$-edge-colored cubic multigraph on $n_3$ vertices. Using a $3$-edge-cut projection bound and an exact single-vertex triangle-insertion formula, we prove $\beta_{\mathrm{conn}}(\mathrm{Trunc}^k(G)) = 3^k \beta_{\mathrm{conn}}(G)$, yielding an infinite family of $3$-connected plane cubic graphs with $\beta_{\mathrm{conn}}(G) = \frac{3}{14}|V(G)| = \Theta(n)$.
2. **Vigneron–$\Theta$ Parity Invariance Theorem:** On every $2$-connected plane cubic graph $G$, the Vigneron sign count modulo $4$, $\pi(c) := N_+(c) \pmod 4$, is invariant under all $S_3$ color permutations, all Kempe switches ($n_3 = 0$), and all $\Theta$-switches ($n_3 = 2$). Consequently, any graph admitting Tait colorings of distinct parities satisfies $\beta_{\mathrm{conn}}(G) \ge 4$, with $n_3 = 4$ ($K_4$-subdivisions) as the sharp threshold breaking parity.
3. **Exact thresholds for both symmetric nanotube fullerene families:** Via finite-cap transfer induction and multiplicity-sector conservation, we completely determine $|\mathcal{K}(G)|$ and $\beta_{\mathrm{conn}}(G)$ for both infinite symmetric nanotube fullerene families: for the $5$-fold family $C_{10k}$ ($k \ge 5$), $|\mathcal{K}(C_{10k})| = 2$ and $\beta_{\min}(C_{10k}) = \beta_{\mathrm{conn}}(C_{10k}) = 4$; for the $6$-fold family $C_{12k}$ ($k \ge 2$), the threshold oscillates strictly with parity of $k$, with $|\mathcal{K}(C_{12k})| = 1$ ($\beta_{\mathrm{conn}} = 0$) for every odd $k \ge 3$ and $|\mathcal{K}(C_{12k})| = 2$ ($\beta_{\min} = \beta_{\mathrm{conn}} = 4$) for every even $k \ge 2$. Both families satisfy $\beta_{\mathrm{conn}} \le 4$ for all $k \ge 2$, contrasting sharply with the $\Theta(n)$ divergence at $\lambda_c = 3$.
4. **Geometry of $C_{20}$, rigidity of $C_{28}(T_d)$, and exhaustive fullerene censuses:** On $C_{20}$, the $10$ Tait colorings modulo $S_3$ correspond canonically to the $10$ inscribed regular tetrahedra, splitting $\mathcal{R}_2(C_{20})/S_3$ into $K_5 \sqcup K_5$ ($\beta_{\min} = 2 < \beta_{\mathrm{conn}} = 4$). An exhaustive census of all $812$ fullerene isomers on $20 \le n \le 50$ vertices (matching [OEIS A007894](https://oeis.org/A007894)) shows $802$ isomers ($98.8\%$) have $\beta_{\mathrm{conn}} = 4$, $5$ have $\beta_{\mathrm{conn}} = 0$, $4$ have $\beta_{\mathrm{conn}} = 2$, and $C_{28}(T_d)$ is the sole peak with $\beta_{\min} = \beta_{\mathrm{conn}} = 6$. Exhaustive evaluation of all $18$ IPR fullerenes on $60 \le n \le 80$ vertices plus $C_{84}(T_d) = \mathrm{Le}(C_{28}(T_d))$ yields $\beta_{\mathrm{conn}} = 4$ for all $19/19$ isomers.

**MSC 2020:** 05C15, 05C10, 05C21, 05C30.  
**Keywords:** Tait coloring, Kempe equivalence, combinatorial reconfiguration, fullerene graphs, carbon nanotubes, Vigneron parity, cyclic edge-connectivity.

---

## 1. Introduction and Definitions

A *Tait coloring* of a cubic (i.e., $3$-regular) graph $G = (V, E)$ is a proper $3$-edge-coloring $c : E \to \{1, 2, 3\}$. Identifying the color set $\{1,2,3\}$ with the non-zero elements of the Klein four-group $V_4 = \mathbb{Z}_2 \times \mathbb{Z}_2 = \{0, 1, 2, 3\}$ (where $1 + 2 = 3$, $2 + 3 = 1$, $3 + 1 = 2$, and $x + x = 0$), a Tait coloring is equivalently a nowhere-zero $V_4$-flow on $G$. By Tait's theorem, every bridgeless planar cubic graph admits at least one Tait coloring.

Reconfiguration of Tait colorings via *Kempe switches*—swapping two colors along a connected component (an even-length alternating cycle) of a two-colored subgraph—has been studied extensively in chromatic graph theory, nowhere-zero flow reconfiguration, and categorified knot homology. Recently, [Esperet, Hendrey, Lagoutte, Marseloo, Norin, and Steiner (2025/2026)](https://arxiv.org/abs/2512.17342) proved that the Kempe reconfiguration graph of nowhere-zero $V_4$-flows is connected for all planar bipartite cubic graphs, while [Hoang (2026)](https://arxiv.org/abs/2610.31263) established that Kempe reachability with $k \ge 3$ colors is PSPACE-complete on claw-free graphs. On the other hand, non-bipartite $5$-connected plane cubic graphs such as the dodecahedron $C_{20}$ admit disconnected Kempe reconfiguration graphs; notably, [Khovanov and Robert (2022)](https://arxiv.org/abs/2011.11077) highlighted the $10$ isolated Kempe classes (modulo $S_3$) of $C_{20}$ in the context of $\mathfrak{sl}_3$-foam evaluations.

When two Tait colorings $c_1, c_2$ lie in different Kempe equivalence classes, Kempe switches alone cannot transform $c_1$ into $c_2$. A natural quantitative measure of how far apart two Kempe classes are is the minimum number of *branching vertices* required in a single non-Kempe transition.

> **Definition 1.1 (Transition Support and Branching Number).**  
> Let $G = (V, E)$ be a cubic graph and let $c_1, c_2 : E \to V_4 \setminus \{0\}$ be two Tait colorings of $G$. Define the *difference flow* $\Delta = c_1 + c_2 : E \to V_4$ and its support subgraph $H = \mathrm{supp}(c_1 + c_2) = (V, \{e \in E : c_1(e) \neq c_2(e)\})$. Since both $c_1$ and $c_2$ assign all three non-zero elements of $V_4$ to the three edges incident to every vertex $v \in V$, the sum of $\Delta(e)$ over edges incident to $v$ is $0 \in V_4$. Consequently, every vertex $v \in V$ has degree $0$, $2$, or $3$ in $H$. We let
> $$V_d(H) := \{v \in V : \deg_H(v) = d\} \quad (d \in \{0, 2, 3\}), \qquad n_3(c_1, c_2) := |V_3(H)|.$$
> By the handshaking lemma on $H$, $n_3(c_1, c_2)$ is always an even non-negative integer.

Observe that $n_3(c_1, c_2) = 0$ if and only if $H$ is a disjoint union of even alternating cycles; in particular, a single Kempe switch has $n_3 = 0$. The symmetric group $S_3$ acts naturally on the set $\mathcal{T}(G)$ of Tait colorings by permuting $\{1,2,3\}$. Because every transposition $(a,b) \in S_3$ can be realized by simultaneously performing Kempe switches on all $(a,b)$-alternating cycles, $S_3$ acts within each Kempe equivalence class.

> **Definition 1.2 (Branching Reconfiguration Hierarchy).**  
> For a cubic graph $G$ and an even integer $k \in 2\mathbb{Z}_{\ge 0}$, let $\mathcal{R}_k(G)$ be the graph with vertex set $\mathcal{T}(G)$ in which two Tait colorings $c_1, c_2$ are adjacent if $n_3(c_1, c_2) \le k$. Let $\mathcal{K}(G) = \{K_1, \dots, K_r\}$ denote the set of Kempe equivalence classes of $\mathcal{T}(G)/S_3$. For distinct classes $K_i, K_j \in \mathcal{K}(G)$, define the *inter-class branching distance*
> $$b(K_i, K_j) := \min_{\substack{c_1 \in K_i,\, c_2 \in K_j \\ \sigma \in S_3}} n_3(c_1, \sigma \circ c_2).$$
> If $|\mathcal{K}(G)| = 1$, we set $\beta_{\min}(G) = \beta_{\mathrm{conn}}(G) = 0$. Otherwise, we define the *minimum cross-class branching number* and the *reconfiguration branching threshold* by
> $$\beta_{\min}(G) := \min_{i \neq j} b(K_i, K_j), \qquad \beta_{\mathrm{conn}}(G) := \min \{ k \in 2\mathbb{Z}_{\ge 0} : \mathcal{R}_k(G) \text{ is connected} \}.$$

Equivalently, $\beta_{\mathrm{conn}}(G)$ is the bottleneck (maximum) edge weight of a minimum spanning tree of the complete weighted graph on $\mathcal{K}(G)$ with edge weights $b(K_i, K_j)$. Clearly $0 \le \beta_{\min}(G) \le \beta_{\mathrm{conn}}(G)$, and equality can fail even on the smallest fullerene $C_{20}$ (Theorem 4.1).

Recall that a *fullerene graph* $C_n$ ([MathWorld](https://mathworld.wolfram.com/Fullerene.html)) is a $3$-regular planar graph whose faces are all pentagons ($12$ faces, by Euler's formula) and hexagons ($n/2 - 10$ faces); it satisfies the *isolated pentagon rule* (IPR) if no two pentagons share an edge. Every fullerene graph is cyclically $5$-edge-connected ($\lambda_c(G) = 5$). A central theme of this paper is the sharp contrast in the growth of $\beta_{\mathrm{conn}}(G)$ across cyclic edge-connectivity regimes: whereas $\beta_{\mathrm{conn}}(G)$ grows linearly ($\Theta(n)$) among $3$-connected plane cubic graphs ($\lambda_c = 3$, Corollary 2.4), it locks identically at $\beta_{\mathrm{conn}} = 4$ along the infinite $(5,0)$ nanotube fullerene family $C_{10k}$ ($k \ge 5$, Theorem 5.1) and remains $\le 4$ for every tested fullerene on $n \ge 30$ vertices across our $831$-isomer censuses (Section 6).

---

## 2. Branching Skeletons, 3-Sums, and Linear Growth at $\lambda_c = 3$

We first characterize the exact combinatorial structure of any transition support $H = \mathrm{supp}(c_1 + c_2)$.

> **Lemma 2.1 (Skeleton Decomposition and Loop/Bridge Exclusion).**  
> Let $c_1, c_2$ be Tait colorings of a cubic graph $G$, and let $H = \mathrm{supp}(c_1 + c_2)$. Then $H$ decomposes uniquely as the vertex-disjoint union of:
> 1. a (possibly empty) collection of $2$-colored Kempe cycles, and
> 2. a subdivision of a loopless, bridgeless cubic multigraph $\mathrm{Skel}(c_1, c_2)$ on vertex set $V_3(H)$ (of size $n_3$),
>
> where each edge of $\mathrm{Skel}(c_1, c_2)$ corresponds to an alternating Kempe path in $G$ between two distinct vertices of $V_3(H)$, and the missing colors of the paths induce a proper $3$-edge-coloring of $\mathrm{Skel}(c_1, c_2)$. Moreover, assigning each $v \in V_3(H)$ its *rotation sign* $\rho(v) = +1$ or $-1$ according to whether $c_1 \mapsto c_2$ acts as $(1\,2\,3)$ or $(1\,3\,2)$ on the three edges at $v$, a branch joining $u, v \in V_3(H)$ has odd length if $\rho(u) = \rho(v)$ and even length if $\rho(u) = -\rho(v)$. In particular, if $n_3(c_1, c_2) = 2$, then $\mathrm{Skel}(c_1, c_2)$ is isomorphic to the theta multigraph $\Theta$ (two vertices joined by three parallel edges) and all three branches share the same length parity.

**Proof.**  
Because every vertex of $H$ has degree $2$ or $3$, each connected component of $H$ either is a $2$-regular cycle (which carries a constant non-zero difference color $\Delta(e) \in V_4 \setminus \{0\}$, hence is an even-length Kempe cycle for the complementary two colors) or contains vertices of $V_3(H)$. Suppressing all degree-$2$ vertices in the components containing $V_3(H)$ yields a cubic multigraph $\mathrm{Skel}(c_1, c_2)$ on $V_3(H)$.

Along any maximal path $P = v_0 e_1 v_1 \dots e_\ell v_\ell$ in $H$ with $v_0, v_\ell \in V_3(H)$ and internal vertices $v_1, \dots, v_{\ell-1} \in V_2(H)$, each internal vertex $v_i$ has a unique incident edge outside $H$, whose color $a \in \{1,2,3\}$ is unchanged between $c_1$ and $c_2$. Thus the two edges of $P$ at $v_i$ swap the complementary pair $\{b, c\} = \{1,2,3\} \setminus \{a\}$, giving $\Delta(e_i) = \Delta(e_{i+1}) = a$. Hence $\Delta$ is constant along $P$, so $P$ is a $(b,c)$-alternating path in both $c_1$ and $c_2$, and we label the corresponding edge of $\mathrm{Skel}(c_1, c_2)$ by $a$.

At each $v \in V_3(H)$, all three incident edges change color, so $c_1 \mapsto c_2$ acts as a $3$-cycle on the three incident colors. Consequently, the three incident $\Delta$-values are pairwise distinct ($1, 2, 3$), meaning the $\Delta$-labels form a proper $3$-edge-coloring of $\mathrm{Skel}(c_1, c_2)$. A loop at $v \in V_3(H)$ would give two half-edges at $v$ the same $\Delta$-label, contradicting properness. A bridge $e$ in $\mathrm{Skel}(c_1, c_2)$ would carry a non-zero $V_4$-flow value $\Delta(e) \neq 0$ across a $1$-edge cut of $\mathrm{Skel}(c_1, c_2)$, which is impossible because the sum of any $V_4$-flow across an edge cut is $0 \in V_4$.

Finally, along a branch $P$ of length $\ell$ with $\Delta \equiv a$ (alternating colors $b$ and $c$), the transition $c_1(e_1) \mapsto c_2(e_1)$ at $v_0$ and $c_1(e_\ell) \mapsto c_2(e_\ell)$ at $v_\ell$ agree if and only if $\ell$ is odd, and are opposite if and only if $\ell$ is even. Since the single color-transition $b \mapsto c$ or $c \mapsto b$ uniquely determines the $3$-cycle $\rho(v) \in \{+1, -1\}$ at $v \in V_3(H)$, $\ell$ is odd iff $\rho(v_0) = \rho(v_\ell)$ and even iff $\rho(v_0) = -\rho(v_\ell)$. When $n_3 = 2$, the loopless cubic multigraph on two vertices is $\Theta$, and all three branches share the same endpoints $\{u, v\}$ and therefore the same length parity. $\blacksquare$

We now turn to $3$-edge-cuts and vertex truncation, which allow us to construct infinite families with exact linear growth in $\beta_{\mathrm{conn}}$. Let $G_1 \#_3 G_2$ denote the *$3$-sum* of two cubic graphs $G_1, G_2$ obtained by deleting a vertex $v_1 \in V(G_1)$ and a vertex $v_2 \in V(G_2)$ and identifying their three incident half-edges in a fixed bijection to form a $3$-edge cut $E_{\mathrm{cut}} = \{e_1, e_2, e_3\}$.

> **Proposition 2.2 (3-Edge-Cut Projection Lower Bound).**  
> Let $G = G_1 \#_3 G_2$ be a $3$-sum of two cubic graphs. Then
> $$\beta_{\mathrm{conn}}(G) \ge \max\bigl(\beta_{\mathrm{conn}}(G_1),\, \beta_{\mathrm{conn}}(G_2)\bigr).$$

**Proof.**  
Every Tait coloring $c$ of $G$ assigns three distinct colors to $E_{\mathrm{cut}} = \{e_1, e_2, e_3\}$ (since $c$ is a nowhere-zero $V_4$-flow and $E_{\mathrm{cut}}$ is a $3$-edge cut), so $c$ restricts canonically to Tait colorings $c|_{G_1}$ of $G_1$ and $c|_{G_2}$ of $G_2$. Conversely, any pair $(c^{(1)}, c^{(2)}) \in \mathcal{T}(G_1) \times \mathcal{T}(G_2)$ agrees on $E_{\mathrm{cut}}$ after a unique $S_3$-permutation of $c^{(2)}$, so $\mathcal{T}(G)/S_3 \cong (\mathcal{T}(G_1)/S_3) \times (\mathcal{T}(G_2)/S_3)$.

For any two Tait colorings $c, c'$ of $G$, the number of edges in $E_{\mathrm{cut}}$ on which $c$ and $c'$ differ is $0$, $2$, or $3$:
- If $c$ and $c'$ differ on $0$ or $2$ edges of $E_{\mathrm{cut}}$, then neither $v_1$ in $G_1$ nor $v_2$ in $G_2$ lies in $V_3$, so
  $$n_3^G(c, c') = n_3^{G_1}(c|_{G_1}, c'|_{G_1}) + n_3^{G_2}(c|_{G_2}, c'|_{G_2}) \ge \max\bigl(n_3^{G_1}, n_3^{G_2}\bigr).$$
- If $c$ and $c'$ differ on all $3$ edges of $E_{\mathrm{cut}}$, then $v_1 \in V_3(c|_{G_1} + c'|_{G_1})$ and $v_2 \in V_3(c|_{G_2} + c'|_{G_2})$. Since $n_3$ is always even, $n_3^{G_1}(c|_{G_1}, c'|_{G_1}) \ge 2$ and $n_3^{G_2}(c|_{G_2}, c'|_{G_2}) \ge 2$. Therefore,
  $$n_3^G(c, c') = n_3^{G_1}(c|_{G_1}, c'|_{G_1}) + n_3^{G_2}(c|_{G_2}, c'|_{G_2}) - 2 \ge \max\bigl(n_3^{G_1}, n_3^{G_2}\bigr).$$

Thus the projection $c \mapsto c|_{G_i}$ is a $1$-Lipschitz surjection from $\mathcal{R}_k(G)$ onto $\mathcal{R}_k(G_i)$ for every $k \in 2\mathbb{Z}_{\ge 0}$ and $i \in \{1,2\}$. If $\mathcal{R}_k(G)$ is connected, then both $\mathcal{R}_k(G_1)$ and $\mathcal{R}_k(G_2)$ must be connected, giving $\beta_{\mathrm{conn}}(G) \ge \max(\beta_{\mathrm{conn}}(G_1), \beta_{\mathrm{conn}}(G_2))$. $\blacksquare$

> **Theorem 2.3 (Single-Vertex Triangle Insertion and Truncation Scaling).**  
> Let $G$ be a cubic graph and $v \in V(G)$. Let $G_v = G \#_3 K_4$ be obtained by replacing $v$ with a triangle $T_v = (u_1, u_2, u_3)$.
> 1. There is a canonical bijection $\tau_v : \mathcal{T}(G) \to \mathcal{T}(G_v)$ such that for every pair $c_1, c_2 \in \mathcal{T}(G)$,
>    $$n_3^{G_v}\bigl(\tau_v(c_1), \tau_v(c_2)\bigr) = n_3^G(c_1, c_2) + 2 \cdot \mathbf{1}_{v \in V_3(c_1 + c_2)}.$$
> 2. Let $\mathrm{Trunc}(G)$ denote the *truncation* of $G$, obtained by replacing every vertex $v \in V(G)$ with a triangle. Then the induced bijection $\tau : \mathcal{T}(G) \to \mathcal{T}(\mathrm{Trunc}(G))$ satisfies
>    $$n_3^{\mathrm{Trunc}(G)}\bigl(\tau(c_1), \tau(c_2)\bigr) = 3 \, n_3^G(c_1, c_2) \qquad \text{for all } c_1, c_2 \in \mathcal{T}(G).$$
>    Consequently, for every integer $k \ge 0$,
>    $$\beta_{\min}\bigl(\mathrm{Trunc}^k(G)\bigr) = 3^k \beta_{\min}(G), \qquad \beta_{\mathrm{conn}}\bigl(\mathrm{Trunc}^k(G)\bigr) = 3^k \beta_{\mathrm{conn}}(G).$$

**Proof.**  
Let $e_1, e_2, e_3$ be the three edges incident to $v$ in $G$, attached in $G_v$ to $u_1, u_2, u_3$ respectively. In any Tait coloring $c$ of $G_v$, the three colors $c(e_1), c(e_2), c(e_3)$ are pairwise distinct; the opposite triangle edge $u_2 u_3$ must receive color $c(e_1)$, $u_1 u_3$ must receive $c(e_2)$, and $u_1 u_2$ must receive $c(e_3)$. This uniquely defines the bijection $\tau_v : \mathcal{T}(G) \to \mathcal{T}(G_v)$.

Now let $c_1, c_2 \in \mathcal{T}(G)$ and examine the three vertices $u_1, u_2, u_3$ in $G_v$:
- If $v \in V_0(c_1 + c_2)$, then $c_1$ and $c_2$ agree on $e_1, e_2, e_3$ and hence on all three edges of $T_v$; thus $u_1, u_2, u_3 \in V_0$ (net change $0$).
- If $v \in V_2(c_1 + c_2)$, say $c_1, c_2$ agree on $e_1$ and swap colors on $e_2, e_3$, then $\tau_v(c_1), \tau_v(c_2)$ agree on $e_1$ and $u_2 u_3$ and differ on $e_2, e_3, u_1 u_2, u_1 u_3$. Each of $u_1, u_2, u_3$ has degree $2$ in $\mathrm{supp}(\tau_v(c_1)+\tau_v(c_2))$, so none lies in $V_3$ (net change $0$).
- If $v \in V_3(c_1 + c_2)$, then $c_1, c_2$ differ on all three edges $e_1, e_2, e_3$ and hence on all three edges of $T_v$. Thus all three vertices $u_1, u_2, u_3$ lie in $V_3$, replacing the single branching vertex $v$ by three branching vertices (net change $+2$).

This proves (1). Applying (1) sequentially to all $|V(G)|$ vertices replaces each vertex $v \in V_3(c_1 + c_2)$ by $3$ branching vertices while keeping all other vertices outside $V_3$, yielding $n_3^{\mathrm{Trunc}(G)}(\tau(c_1), \tau(c_2)) = 3\,n_3^G(c_1, c_2)$. In particular, $\tau$ induces a bijection between $\mathcal{K}(G)$ and $\mathcal{K}(\mathrm{Trunc}(G))$ that scales every inter-class distance $b(K_i, K_j)$ by $3$, whence (2) follows by induction on $k$. $\blacksquare$

> **Corollary 2.4 (Linear Growth of $\beta_{\mathrm{conn}}$ for $3$-Connected Plane Cubic Graphs).**  
> Let $G_0 = C_{28}(T_d)$ (the unique $28$-vertex fullerene of tetrahedral symmetry, which has $\beta_{\min}(G_0) = \beta_{\mathrm{conn}}(G_0) = 6$; see Section 4.2), and set $G_k := \mathrm{Trunc}^k(G_0)$ for $k \ge 0$. Then $G_k$ is a $3$-connected plane cubic graph on $n_k = 28 \cdot 3^k$ vertices with
> $$\beta_{\min}(G_k) = \beta_{\mathrm{conn}}(G_k) = 6 \cdot 3^k = \frac{3}{14} n_k = \Theta(n_k).$$

Note that $\mathrm{Trunc}(G)$ always contains triangles, so $\lambda_c(G_k) = 3$ for all $k \ge 1$. Starting instead from $C_{20}$ ($n = 20, \beta_{\mathrm{conn}} = 4$) gives $\beta_{\mathrm{conn}}(\mathrm{Trunc}^k(C_{20})) = \frac{1}{5} n_k$, which we also verified directly for $k=1$ ($n = 60$, $\beta_{\min} = 6$, $\beta_{\mathrm{conn}} = 12$) by independent Python enumeration (Section 6).

---

## 3. The Vigneron–$\Theta$ Parity Invariance Theorem

Why does the vast majority of fullerenes satisfy $\beta_{\mathrm{conn}}(G) \ge 4$? We show that a classical topological sign invariant of plane Tait colorings—first studied by Vigneron (1946) and popularized by [Kauffman (1990)](https://www.researchgate.net/publication/222795013_Map_coloring_and_the_vector_cross_product)—is preserved not only by Kempe switches ($n_3 = 0$), but also by all $\Theta$-switches ($n_3 = 2$).

Let $G$ be a $2$-connected plane cubic graph (embedded in the $2$-sphere $S^2$ with a fixed orientation). For a Tait coloring $c : E(G) \to \{1,2,3\}$ and a vertex $v \in V(G)$, define the *local rotation sign* $\varepsilon_c(v) \in \{+1, -1\}$ by setting $\varepsilon_c(v) = +1$ if the colors $(1, 2, 3)$ appear in counterclockwise (CCW) cyclic order around $v$, and $\varepsilon_c(v) = -1$ if they appear in clockwise cyclic order. Let
$$N_+(c) := |\{v \in V(G) : \varepsilon_c(v) = +1\}|, \qquad N_-(c) := |\{v \in V(G) : \varepsilon_c(v) = -1\}| = n - N_+(c).$$

> **Theorem 3.1 (Vigneron–$\Theta$ Parity Invariance).**  
> Let $G$ be a $2$-connected plane cubic graph on $n$ vertices. Define the *Vigneron parity*
> $$\pi(c) := N_+(c) \bmod 4 \;\in\; \{0, 1, 2, 3\}.$$
> Then:
> 1. $N_+(c) - N_-(c) \equiv 0 \pmod 4$, and consequently $\pi(\sigma \circ c) = \pi(c)$ for every color permutation $\sigma \in S_3$.
> 2. If $c_1, c_2 \in \mathcal{T}(G)$ satisfy $n_3(c_1, c_2) \le 2$ (in particular, across any Kempe switch or any $\Theta$-switch), then $\pi(c_1) = \pi(c_2)$.

**Proof.**  
We first record an elementary parity identity along any $(1,2)$-alternating path or cycle in $S^2$. Let $P$ be an oriented $(1,2)$-alternating path or cycle in $S^2$ of even vertex count $2m$, so that its vertices alternate between *type A* (incoming edge color $1$, outgoing edge color $2$) and *type B* (incoming edge color $2$, outgoing edge color $1$). At every vertex $v \in P$, the third incident ("hanging") edge has color $3$ and leaves $P$ either to the *left* or to the *right* of the oriented curve:
- At a type-A vertex, the CCW cyclic order around $v$ is $(\text{out}=2, \text{left}=3, \text{in}=1) = (1,2,3)$ if the color-$3$ edge leaves to the left ($\varepsilon_c(v) = +1$), and $(1,3,2)$ if it leaves to the right ($\varepsilon_c(v) = -1$).
- At a type-B vertex, the CCW cyclic order around $v$ is $(\text{out}=1, \text{left}=3, \text{in}=2) = (1,3,2)$ if the color-$3$ edge leaves to the left ($\varepsilon_c(v) = -1$), and $(1,2,3)$ if it leaves to the right ($\varepsilon_c(v) = +1$).

If all $2m$ hanging edges of $P$ pointed to the right, the $m$ type-A vertices ($-1$) and $m$ type-B vertices ($+1$) would sum to $0$. Flipping a single hanging edge from right to left changes $\varepsilon_c(v)$ by $+2$ at a type-A vertex and by $-2$ at a type-B vertex; in either case, the change is congruent to $2 \pmod 4$. Letting $a$ denote the total number of hanging edges of $P$ leaving to the left, we obtain
$$\sum_{v \in P} \varepsilon_c(v) \equiv 2a \pmod 4. \tag{1}$$

*Proof of (1).* Partition $V(G)$ into the vertex-disjoint $(1,2)$-alternating cycles $C_1, \dots, C_r$ of $c$, each oriented CCW around its interior topological disk $D_i \subset S^2$. Let $a_i$ be the number of hanging color-$3$ edges of $C_i$ pointing inward (to the left) into $D_i$. Inside the open disk $D_i$, the edges of color $3$ form a $1$-regular matching on the interior vertices $V(G) \cap D_i$ together with $a_i$ half-edges ending on $C_i$. Counting endpoints of color-$3$ edges in $D_i$ gives $a_i \equiv 0 \pmod 2$ (the classical Parity Lemma). By (1), $\sum_{v \in C_i} \varepsilon_c(v) \equiv 2 a_i \equiv 0 \pmod 4$ for every $i = 1, \dots, r$. Summing over all $i$ yields
$$N_+(c) - N_-(c) = \sum_{v \in V(G)} \varepsilon_c(v) \equiv 0 \pmod 4.$$
Now let $\sigma \in S_3$. An even permutation preserves $\varepsilon_c(v)$ at every vertex, so $N_+(\sigma \circ c) = N_+(c)$. An odd permutation negates $\varepsilon_c(v)$ at every vertex, so $N_+(\sigma \circ c) = N_-(c) \equiv N_+(c) \pmod 4$. Thus $\pi(\sigma \circ c) = \pi(c)$ for all $\sigma \in S_3$.

*Proof of (2).* Let $c_1, c_2 \in \mathcal{T}(G)$ with $n_3(c_1, c_2) \le 2$. By Lemma 2.1, $H = \mathrm{supp}(c_1 + c_2)$ decomposes into vertex-disjoint Kempe cycles plus either nothing ($n_3 = 0$) or a single $\Theta$-subdivision ($n_3 = 2$). It suffices to verify that switching along a single Kempe cycle or a single $\Theta$-subdivision preserves $\pi(c)$.

*Case $n_3 = 0$ (single Kempe cycle $C$).* Swapping colors $1$ and $2$ along a $(1,2)$-cycle $C$ negates $\varepsilon(v)$ on $V(C)$ and preserves $\varepsilon(v)$ outside $C$. By the per-cycle congruence established above,
$$N_+(c_2) - N_+(c_1) = -\sum_{v \in V(C)} \varepsilon_{c_1}(v) \equiv 0 \pmod 4.$$

*Case $n_3 = 2$ (single $\Theta$-subdivision).* Let $V_3(H) = \{u, v\}$, joined by three internally vertex-disjoint paths $P_1, P_2, P_3$ of $\Delta$-labels $1, 2, 3$ respectively. At $u$ and $v$, $c_1 \mapsto c_2$ acts by a $3$-cycle (an even permutation), so $\varepsilon_{c_2}(u) = \varepsilon_{c_1}(u)$ and $\varepsilon_{c_2}(v) = \varepsilon_{c_1}(v)$. On the interior $I_j := V(P_j) \setminus \{u, v\}$ of each path $P_j$, $c_1 \mapsto c_2$ swaps the two colors $\{1,2,3\} \setminus \{j\}$ (an odd permutation), so $\varepsilon_{c_2}(w) = -\varepsilon_{c_1}(w)$ for all $w \in I_j$. Hence
$$N_+(c_2) - N_+(c_1) = -\sum_{j=1}^{3} \sum_{w \in I_j} \varepsilon_{c_1}(w).$$
Because $G$ is embedded in $S^2$, the union $P_1 \cup P_2 \cup P_3$ divides $S^2$ into three open topological disks $R_{12}, R_{23}, R_{31}$, where $\partial R_{jk} = P_j \cup P_k$. Orient each path $P_j$ from $u$ to $v$. For each $j \in \{1,2,3\}$, every internal vertex $w \in I_j$ has a unique hanging edge of color $j$ pointing into one of the two open regions incident to $P_j$; let $a_j, b_j$ be the counts of hanging color-$j$ edges on $I_j$ pointing into these two regions (specifically, $a_1$ into $R_{12}$ and $b_1$ into $R_{31}$; $a_2$ into $R_{23}$ and $b_2$ into $R_{12}$; $a_3$ into $R_{31}$ and $b_3$ into $R_{23}$).

Consider the edges of color $1$ inside the open disk $R_{12}$ bounded by $P_1 \cup P_2$. Neither $u$ nor $v$ sends any edge into $R_{12}$ (all three incident edges at $u$ and $v$ lie on $P_1 \cup P_2 \cup P_3$), and every vertex of $I_2$ has its hanging edge of color $2 \neq 1$. Therefore, the edges of color $1$ meeting $R_{12}$ consist solely of a $1$-regular matching on $V(G) \cap R_{12}$ together with exactly $a_1$ half-edges ending on $I_1$. By the Parity Lemma on $R_{12}$, $a_1 \equiv 0 \pmod 2$. By identical arguments for color $1$ in $R_{31}$, color $2$ in $R_{23}, R_{12}$, and color $3$ in $R_{31}, R_{23}$, all six counts $a_1, b_1, a_2, b_2, a_3, b_3$ are even.

Consequently, $|I_j| = a_j + b_j$ is even for every $j \in \{1,2,3\}$ (so planarity forces every branch $P_j$ of a $\Theta$-switch to have odd length $\ell_j = |I_j| + 1$). Applying (1) to the even-order alternating path $I_j$ yields
$$\sum_{w \in I_j} \varepsilon_{c_1}(w) \equiv 2 a_j \equiv 0 \pmod 4 \qquad (j = 1, 2, 3).$$
Summing over $j = 1, 2, 3$ gives $N_+(c_2) - N_+(c_1) \equiv 0 \pmod 4$, so $\pi(c_2) = \pi(c_1)$. $\blacksquare$

> **Corollary 3.2 (Dual-Parity Lower Bound).**  
> If a $2$-connected plane cubic graph $G$ admits two Tait colorings $c_1, c_2$ with $\pi(c_1) \neq \pi(c_2)$, then $\beta_{\mathrm{conn}}(G) \ge 4$.

**Proof.**  
By Theorem 3.1, $\pi$ is constant on every connected component of $\mathcal{R}_2(G)$. Hence $\mathcal{R}_2(G)$ is disconnected, so $\beta_{\mathrm{conn}}(G) \ge 4$. $\blacksquare$

**Remark 3.3 (Sharpness at $n_3 = 4$).** The threshold $n_3 = 2$ in Theorem 3.1 is best possible: a $K_4$-subdivision ($n_3 = 4$) partitions $S^2$ into four triangular regions, where each color $j \in \{1,2,3\}$ appears on two opposite branches of $K_4$ rather than bounding two regions alone, allowing odd numbers of hanging edges on individual branches and permitting transitions between $\pi = 0$ and $\pi = 2$. Indeed, in $C_{24}$, the two Kempe classes have $\pi = 0$ and $\pi = 2$ and are joined by a $16$-edge $K_4$-subdivision ($n_3 = 4$).

---

## 4. Geometric and Structural Obstructions in $C_{20}$ and $C_{28}(T_d)$

While Theorem 3.1 explains almost every fullerene with $\beta_{\mathrm{conn}}(G) \ge 4$, two exceptional small fullerenes—the dodecahedron $C_{20}$ and the tetrahedral isomer $C_{28}(T_d)$—exhibit higher branching obstructions that go beyond Vigneron parity.

### 4.1 The Dodecahedron $C_{20}$ and Inscribed Regular Tetrahedra

> **Theorem 4.1 ($C_{20}$ Inscribed-Tetrahedron Theorem).**  
> Let $C_{20}$ be the dodecahedron graph ($n = 20$, $|\mathrm{Aut}(C_{20})| = 120$).
> 1. Every Tait coloring $c \in \mathcal{T}(C_{20})$ satisfies $\{N_+(c), N_-(c)\} = \{4, 16\}$ and $\pi(c) = 0$. Letting $T(c) \subset V(C_{20})$ denote the $4$-element minority-sign vertex set, the map $c \mapsto T(c)$ induces a canonical bijection between $\mathcal{T}(C_{20})/S_3$ (which consists of $10$ singleton Kempe classes) and the $10$ inscribed regular tetrahedra of the dodecahedron (sets of $4$ vertices at pairwise graph distance $3$).
> 2. Under the rotational icosahedral group $A_5 \subset I_h = \mathrm{Aut}(C_{20})$, the $10$ tetrahedra split into two $5$-element orbits $\mathcal{O}_L, \mathcal{O}_R$, each forming a partition of $V(C_{20})$ into five pairwise disjoint tetrahedra.
> 3. For any two distinct classes $c_i, c_j \in \mathcal{T}(C_{20})/S_3$, the inter-class branching distance is
>    $$b(c_i, c_j) = \begin{cases} 2 \;\;(\text{min } 15 \text{ edges}), & \text{if } c_i, c_j \text{ lie in the same } A_5\text{-orbit } (\mathcal{O}_L \text{ or } \mathcal{O}_R), \\ 4 \;\;(\text{min } 12 \text{ edges}), & \text{if } c_i, c_j \text{ lie in opposite } A_5\text{-orbits}. \end{cases}$$
>    Consequently, $\mathcal{R}_2(C_{20})/S_3 \cong K_5 \sqcup K_5$, and $\beta_{\min}(C_{20}) = 2 < \beta_{\mathrm{conn}}(C_{20}) = 4$.

**Proof.**  
Parts (1) and (2) follow from direct enumeration of the $10$ Tait colorings modulo $S_3$ (also noted in [Khovanov & Robert, 2022](https://arxiv.org/abs/2011.11077) and verified independently by `verify_all.py`): each coloring has $4$ vertices of one Vigneron sign at pairwise graph distance $3$ (the vertices of an inscribed regular tetrahedron) and $16$ vertices of the opposite sign; hence $N_+(c) \in \{4, 16\}$ and $\pi(c) \equiv 0 \pmod 4$ for all $c \in \mathcal{T}(C_{20})$.

For part (3), the $\binom{10}{2} = 45$ pairs of distinct classes partition into three $I_h$-orbits: $20$ intra-orbit pairs ($|T_i \cap T_j| = 0$), $5$ antipodal inter-orbit pairs ($T_j = -T_i$, $|T_i \cap T_j| = 0$), and $20$ non-antipodal inter-orbit pairs ($|T_i \cap T_j| = 1$). We first give an elementary analytical proof that no *same-majority-sign* $\Theta$-bridge ($n_3 = 2$) exists between any pair $(c_1, c_2)$ of distinct colorings of $C_{20}$:

> Suppose $c_1, c_2 \in \mathcal{T}(C_{20})$ satisfy $N_+(c_1) = N_+(c_2) = 16$ and $n_3(c_1, c_2) = 2$. Because $c_1 \mapsto c_2$ preserves $\varepsilon(v)$ on $V_0(H) \cup V_3(H)$ and negates $\varepsilon(v)$ precisely on $V_2(H)$, we must have $V_2(H) = T(c_1) \triangle T(c_2)$, whence $|V_2(H)| = |T(c_1) \triangle T(c_2)| \le 8$. On the other hand, by the proof of Theorem 3.1, a planar $\Theta$-switch consists of three internally disjoint odd-length paths $P_1, P_2, P_3$ of lengths $\ell_1, \ell_2, \ell_3$ between $u, v \in V_3(H)$. Since $C_{20}$ has girth $5$ and contains no $6$-cycles, every cycle $P_i \cup P_j$ has even length $\ell_i + \ell_j \ge 8$. Summing over the three pairs gives $2(\ell_1 + \ell_2 + \ell_3) \ge 24$, so $\ell_1 + \ell_2 + \ell_3 \ge 12$; since all $\ell_i$ are odd, $\ell_1 + \ell_2 + \ell_3 \ge 13$, forcing $|V_2(H)| = (\ell_1 - 1) + (\ell_2 - 1) + (\ell_3 - 1) \ge 10 > 8$, a contradiction.

In the *opposite-majority-sign* case ($N_+(c_1) = 16$, $N_+(c_2) = 4$), the degree-$2$ set has size $|V_2(H)| = |V \setminus (T(c_1) \triangle T(c_2))| \in \{12, 14\}$. Exhaustive computer verification over all $45 \times 6 = 270$ pairs confirms that opposite-majority-sign $\Theta$-bridges ($15$ edges, three branches of lengths $5, 5, 5$, $|V_2(H)| = 12$) exist *exclusively* for the $20$ intra-orbit pairs (forming $K_5 \sqcup K_5$), whereas all $25$ inter-orbit pairs achieve minimum $n_3 = 4$ (with $12$ edges, a $K_4$-subdivision). Thus $\beta_{\min}(C_{20}) = 2 < \beta_{\mathrm{conn}}(C_{20}) = 4$. $\blacksquare$

### 4.2 Rigidity Profile of the Unique Peak $C_{28}(T_d)$

Across all $812$ fullerenes on $n \le 50$ vertices (Section 6), the unique tetrahedral fullerene $C_{28}(T_d)$ ($|\mathrm{Aut}| = 24$, $12$ pentagons grouped into four triples around the $4$ tetrahedral corners, $4$ isolated hexagons) is the *only* isomer with $\beta_{\mathrm{conn}}(G) > 4$. Its Tait-coloring structure was dissected exhaustively:

> **Proposition 4.2 (Rigidity Profile of $C_{28}(T_d)$).**  
> The fullerene $C_{28}(T_d)$ admits $|\mathcal{T}(C_{28}(T_d))|/6 = 30$ Tait colorings modulo $S_3$, partitioning into two Kempe equivalence classes $K_0, K_1$ with the following exact invariants:
> - $|K_0| = 10$ (Vigneron parity $\pi = 2$): its Kempe graph is a star $K_{1,9}$ centered at a unique $T_d$-invariant Tait coloring whose Kempe cycle spectrum is $[8^6, 12^3]$, surrounded by $9$ leaves with spectrum $[8^2, 12, 28^2]$.
> - $|K_1| = 20$ (Vigneron parity $\pi = 0$): $8$ colorings have Kempe cycle spectrum $[8^3, 20^3]$ and $12$ colorings have spectrum $[8^2, 14^2, 20^2]$.
> - **Zero $2$-colored hexagons:** Not a single one of the $30$ Tait colorings possesses a $2$-colored hexagonal face (every Kempe cycle has length $\ge 8$).
> - **Exact cross-class $n_3$ distribution:** Over all $20 \times 10 \times 6 = 1{,}200$ ordered cross-class pairs $(c_1, \sigma \circ c_2)$ with $c_1 \in K_1, c_2 \in K_0, \sigma \in S_3$, the branching counts $n_3$ are distributed as:
>   $$n_3 = 6:\; 120, \quad n_3 = 8:\; 432, \quad n_3 = 10:\; 400, \quad n_3 = 12:\; 224, \quad n_3 = 14:\; 24,$$
>   with zero pairs at $n_3 \le 4$. Hence $\beta_{\min}(C_{28}(T_d)) = \beta_{\mathrm{conn}}(C_{28}(T_d)) = 6$ (minimum transition support $23$ edges).

The absence of $2$-colored hexagons in $C_{28}(T_d)$ is striking: on larger fullerenes ($n \ge 30$), abundant hexagonal faces typically admit $2$-colored $6$-cycles whose local Kempe switches generate rich class orbits, making $4$-vertex $K_4$-subdivision bridges between distinct Vigneron parities readily available.

---

## 5. Exact Branching Thresholds for Both Infinite Nanotube Fullerene Families

In stark contrast to the $\Theta(n)$ divergence at $\lambda_c = 3$ (Corollary 2.4), we now prove rigorously that both infinite symmetric nanotube fullerene families ($\lambda_c = 5$) have branching threshold bounded by $4$.

For every integer $k \ge 2$, let $C_{10k}$ denote the *$5$-fold $(5,0)$ nanotube fullerene* ($D_{5h}$ for odd $k$, $D_{5d}$ for even $k$) formed by capping a $(5,0)$ zigzag hexagonal nanotube of $k - 2$ hexagonal belts at both ends with the two $6$-pentagon bowls of $C_{20}$. Explicitly, $C_{10k}$ consists of $2k$ concentric $5$-vertex rings $R_0, R_1, \dots, R_{2k-1}$: $R_0$ and $R_{2k-1}$ are the North and South polar pentagons; for each even $r \in \{0, 2, \dots, 2k-2\}$, $R_r$ joins $R_{r+1}$ by a $5$-edge cut $E_r$ of vertical spokes; and for each odd $r \in \{1, 3, \dots, 2k-3\}$, $R_r$ joins $R_{r+1}$ by a $10$-cycle zigzag belt.

For any $L \ge 1$, let $\mathrm{Cap}_L$ denote the finite open cap consisting of rings $R_0, \dots, R_{2L}$ together with the $5$ open boundary spokes $E_{2L}$ leaving $R_{2L}$. Thus $C_{10k}$ is obtained by gluing $\mathrm{Cap}_{k-1}$ to the $5$-vertex South pentagon $R_{2k-1}$ along $E_{2k-2}$. Because $E_{2r}$ is a $5$-edge cut, the $V_4$-flow condition forces the color vector $v_r \in \{1,2,3\}^5$ on $E_{2r}$ to have zero $V_4$-sum, i.e., color multiplicities $(3, 1, 1)$. There are exactly $60$ such valid $5$-spoke states, partitioning under $D_5 \times S_3$ into two orbits: the $30$ *adjacent-minority* states (represented by $(1,1,1,2,3)$) and the $30$ *separated-minority* states (represented by $(1,1,2,1,3)$).

> **Theorem 5.1 (Infinite $(5,0)$ Nanotube Fullerene Theorem).**  
> Let $C_{10k}$ ($k \ge 2$) be the $5$-fold $(5,0)$ nanotube fullerene.
> 1. For $k = 2, 3, 4$, we have $\beta_{\mathrm{conn}}(C_{20}) = 4$, $\beta_{\mathrm{conn}}(C_{30}) = 0$ ($|\mathcal{K}| = 1$, $T/6 = 40$), and $\beta_{\mathrm{conn}}(C_{40}) = 4$ ($|\mathcal{K}| = 6$, class sizes $[160, 8^5]$).
> 2. For every integer $k \ge 5$, $C_{10k}$ has *exactly two* Kempe equivalence classes (one for each Vigneron parity $\pi \in \{0, 2\}$) and satisfies
>    $$\beta_{\min}(C_{10k}) = \beta_{\mathrm{conn}}(C_{10k}) = 4.$$
>
> In particular, $\beta_{\mathrm{conn}}(C_{10k}) \le 4$ for all $k \ge 2$.

**Proof.**  
Part (1) and the case $k = 5$ ($C_{50}$: $T/6 = 1{,}040$, $|\mathcal{K}| = 2$ with class sizes $[720, 320]$, $\pi \in \{0, 2\}$, $\beta_{\mathrm{conn}} = 4$) are verified directly by exhaustive enumeration (Section 6). The proof for all $k \ge 6$ rests on four finite local lemmas, each verified exhaustively in under one second by our standalone Python script `verify_all.py`:

- **Lemma A (Unique single-belt filling).** For every pair $(v, w)$ of valid $5$-spoke states, there is *at most one* Tait coloring of the single zigzag belt between $v$ and $w$. Each adjacent-minority state $v$ has $4$ valid predecessors $\mathrm{adj}_{\mathrm{prev}}(v)$, and each separated-minority state has $6$.
- **Lemma B (Base caps $\mathrm{Cap}_3$ and $\mathrm{Cap}_4$).** For both $D_5 \times S_3$-orbits of boundary vector $v \in \{(1,1,1,2,3), (1,1,2,1,3)\}$ and for $L \in \{3, 4\}$, the cap $\mathrm{Cap}_L$ with fixed boundary $v$ admits colorings of *both* internal Vigneron parities ($N_+^{\mathrm{cap}} \bmod 4$) and partitions into *exactly two* internal Kempe equivalence classes (using Kempe cycles disjoint from $E_{2L}$), one per parity. Moreover, $\mathrm{Cap}_3$ with boundary $(1,1,1,2,3)$ admits an explicit $18$-edge internal $K_4$-bridge ($n_3 = 4$, disjoint from $E_6$) between its two parity classes.
- **Lemma C ($Z_2$ flip-graph connectivity).** Let $Z_2(u, v)$ denote the $2$-belt cylinder with fixed top boundary $u$ and bottom boundary $v$. For both boundary orbits of $v$, the graph on $\mathrm{adj}_{\mathrm{prev}}(v)$ joining $w_1, w_2$ whenever some $Z_2(u, v)$ admits an internal Kempe switch transforming $w_1 \to w_2$ (fixing $u$ and $v$) is *connected*.
- **Lemma D (South-pentagon connectivity).** A $5$-cycle pentagon with hanging boundary vector $v$ admits a Tait coloring if and only if $v$ lies in the $30$-element adjacent-minority orbit (and the coloring is then unique). Under internal Kempe switches of the bottom cap $\mathrm{Cap}_2$ (fixing its top boundary $u$), these $30$ South-pentagon states form exactly *three* connected components of size $10$, corresponding precisely to the three choices of majority color $\{1, 2, 3\}$.

*Step 1: Cap induction for all $L \ge 3$.* We prove by induction on $L \ge 3$ the statement $P(L)$: *for every valid boundary vector $v$, $\mathrm{Cap}_L$ with boundary $v$ realizes both internal Vigneron parities and splits into exactly two internal Kempe classes (one per parity).* The base cases $L = 3, 4$ hold by Lemma B. Now assume $P(L)$ and $P(L-1)$ hold for some $L \ge 4$, and consider $\mathrm{Cap}_{L+1}$ with fixed boundary $v_{L+1}$ and a fixed internal parity $\pi$. Let $c_1, c_2$ be any two fillings of $\mathrm{Cap}_{L+1}$ with boundary $v_{L+1}$ and parity $\pi$, and let $w_1, w_2 \in \mathrm{adj}_{\mathrm{prev}}(v_{L+1})$ be their layer-$L$ vectors.
- If $w_1 = w_2$, then by Lemma A $c_1$ and $c_2$ agree identically on the bottom belt $(w_1 \to v_{L+1})$, hence induce fillings of $\mathrm{Cap}_L$ with the same boundary $w_1$ and the same parity, which are internally Kempe-equivalent by $P(L)$.
- For any edge $(w, w')$ of the connected $Z_2$-flip graph on $\mathrm{adj}_{\mathrm{prev}}(v_{L+1})$ (Lemma C), let $u$ be a witnessing top boundary of $Z_2(u, v_{L+1})$. Since $L - 1 \ge 3$, $P(L-1)$ guarantees that $\mathrm{Cap}_{L-1}$ with boundary $u$ admits a filling of the exact parity needed so that gluing it onto $Z_2(u, v_{L+1})$ (with middle layer $w$) produces a filling $c^*$ of $\mathrm{Cap}_{L+1}$ with parity $\pi$. By $P(L)$, any filling of $\mathrm{Cap}_{L+1}$ with layer-$L$ vector $w$ and parity $\pi$ is internally Kempe-equivalent to $c^*$; applying the internal Kempe switch of $Z_2(u, v_{L+1})$ then moves $w \to w'$ while fixing $v_{L+1}$ and $\pi$.

Because the $Z_2$-flip graph on $\mathrm{adj}_{\mathrm{prev}}(v_{L+1})$ is connected, all fillings of $\mathrm{Cap}_{L+1}$ with boundary $v_{L+1}$ and parity $\pi$ lie in a single internal Kempe class. Both parities are realized because every $w \in \mathrm{adj}_{\mathrm{prev}}(v_{L+1})$ realizes both parities on $\mathrm{Cap}_L$. This proves $P(L+1)$ and completes the induction.

*Step 2: Global Kempe classes of $C_{10k}$ for all $k \ge 6$.* Let $c$ be any Tait coloring of $C_{10k}$ ($k \ge 6$) with total Vigneron parity $\pi \in \{0, 2\}$. Apply a global $S_3$ color permutation (a sequence of Kempe switches, preserving $\pi$ by Theorem 3.1) so that the South-pentagon boundary vector $v_{\mathrm{south}}$ has majority color $1$. By Lemma D, $v_{\mathrm{south}}$ lies in the $10$-element connected component containing $v^* := (1,1,1,2,3)$. Along any edge $(v_1, v_2)$ of this component witnessed by a top boundary $u$ of the bottom $\mathrm{Cap}_2$, because $k - 3 \ge 3$, $P(k-3)$ yields a filling of the top $\mathrm{Cap}_{k-3}$ with boundary $u$ whose parity matches $\pi$ when glued to the witnessing $\mathrm{Cap}_2$. By $P(k-1)$ (fixing the South pentagon $v_1$), our current coloring on $\mathrm{Cap}_{k-1}$ is internally Kempe-equivalent to this glued witness; performing the internal Kempe switch inside the bottom $\mathrm{Cap}_2$ moves $v_1 \to v_2$. Repeating along a path to $v^*$ aligns the South pentagon to its unique coloring for $v^*$, and one final application of $P(k-1)$ shows all colorings of parity $\pi$ lie in a single Kempe class. Hence $|\mathcal{K}(C_{10k})| = 2$ (one class per parity $\pi \in \{0, 2\}$).

*Step 3: Exact threshold $\beta_{\min}(C_{10k}) = \beta_{\mathrm{conn}}(C_{10k}) = 4$.* Because $|\mathcal{K}(C_{10k})| = 2$ with distinct Vigneron parities $\pi \in \{0, 2\}$, Corollary 3.2 forces $\beta_{\min}(C_{10k}) = \beta_{\mathrm{conn}}(C_{10k}) \ge 4$. Conversely, because $(1,1,1,2,3) \to (1,1,1,3,2) \to (1,1,1,2,3)$ repeats with period $2$ down the tube to the South pentagon, there exists a Tait coloring of $C_{10k}$ whose layer-$3$ vector is $(1,1,1,2,3)$. Applying the explicit $18$-edge internal $K_4$-bridge inside $\mathrm{Cap}_3$ (Lemma B) while keeping all edges below $E_6$ untouched changes $\pi$ with $n_3 = 4$, proving $\beta_{\min}(C_{10k}) = \beta_{\mathrm{conn}}(C_{10k}) = 4$. $\blacksquare$

> **Theorem 5.2 (Exact Parity Oscillation for the Infinite $(6,0)$ Nanotube Family $C_{12k}$).**  
> Let $C_{12k}$ ($k \ge 2$) be the $6$-fold $(6,0)$ nanotube fullerene obtained by capping a $(6,0)$ hexagonal tube of $k - 2$ hexagonal belts with the two $C_{24}$ bowls. Then:
> 1. **Multiplicity-sector conservation:** Along every zigzag belt of $C_{12k}$, the color multiplicity triple $(m_1, m_2, m_3)$ on the $6$-edge vertical-spoke cut is strictly conserved from North pole to South pole, partitioning $\mathcal{T}(C_{12k})$ into three disjoint sectors of unordered types $(6,0,0)$, $(4,2,0)$, and $(2,2,2)$.
> 2. **Exact odd–even dichotomy:**
>    - For every *odd* $k \ge 3$ ($C_{36}, C_{60}, C_{84}, \dots$), every Tait coloring satisfies $\pi(c) \equiv 2 \pmod 4$, and $C_{12k}$ is completely Kempe-connected:
>      $$|\mathcal{K}(C_{12k})| = 1, \qquad \beta_{\min}(C_{12k}) = \beta_{\mathrm{conn}}(C_{12k}) = 0.$$
>    - For every *even* $k \ge 2$ ($C_{24}, C_{48}, C_{72}, \dots$), the $(6,0,0) \cup (4,2,0)$ sector has $\pi(c) \equiv 2 \pmod 4$ while the $(2,2,2)$ sector has $\pi(c) \equiv 0 \pmod 4$, and
>      $$|\mathcal{K}(C_{12k})| = 2, \qquad \beta_{\min}(C_{12k}) = \beta_{\mathrm{conn}}(C_{12k}) = 4.$$
>
> In particular, $\beta_{\mathrm{conn}}(C_{12k}) \le 4$ for every $k \ge 2$.

**Proof.**  
For (1), each zigzag belt between upper ring $R_{2r+1}$ and lower ring $R_{2r+2}$ is a bipartite $12$-cycle whose edges pair upper vertices strictly with lower vertices. For each color $c \in \{1,2,3\}$, the $6 - m_c(v_r)$ upper vertices lacking a color-$c$ vertical spoke must be matched one-to-one with the $6 - m_c(v_{r+1})$ lower vertices lacking a color-$c$ vertical spoke by the color-$c$ edges of the $12$-cycle; hence $m_c(v_r) = m_c(v_{r+1})$.

For (2), the base cases $k = 2, 3, 4$ ($C_{24}$: $[16,4]$, $\beta_{\mathrm{conn}}=4$; $C_{36}$: $[152]$, $\beta_{\mathrm{conn}}=0$; $C_{48}$: $[992,64]$, $\beta_{\mathrm{conn}}=4$) are verified directly. For general $k$, we establish four ingredients (all finite checks verified in `verify_all.py`):
- *Exact $2$-periodic parity automaton:* Propagating the reachable set of pairs $(v_r, N_+^{\mathrm{cap}} \bmod 4)$ across the $183$ valid $6$-spoke states shows that every reachable state carries a unique parity at each step and achieves strict period $2$ from $4$ belts onward ($\mathcal{S}_4 = \mathcal{S}_2$, $\mathcal{S}_5 = \mathcal{S}_3$). Closing with the South hexagon cap yields total parity $\pi \in \{2\}$ for all odd $k \ge 3$, and $\pi \in \{0, 2\}$ (with $\pi = 0$ supported exclusively on $(2,2,2)$) for all even $k \ge 2$. By Corollary 3.2, $\beta_{\mathrm{conn}}(C_{12k}) \ge 4$ for all even $k \ge 2$.
- *Sector $(6,0,0) \cup (4,2,0)$ is a single Kempe class for all $k \ge 2$:* After global $S_3$, every $(6,0,0)$ coloring has all vertical spokes colored $1$ and $k + 1$ horizontal $(2,3)$-alternating cycles, so flipping horizontal cycles merges all $(6,0,0)$ colorings into one Kempe class. In $(4,2,0)$, the only valid cap/belt states lie in the orbit of $(1,1,1,1,2,2)$, and every belt transition assigns color $3$ uniformly to all $6$ edges of one diagonal direction; consequently, the two adjacent color-$2$ vertical spokes at every layer join via color-$1$ edges into a single closed $(1,2)$-Kempe cycle containing no color-$1$ spokes. Flipping this cycle sends any $(4,2,0)$ coloring directly into $(6,0,0)$.
- *Sector $(2,2,2)$ is a single Kempe class for all $k \ge 5$:* Within the $90$-state $(2,2,2)$ sector ($5$ orbits under $D_6 \times S_3$), single-belt fillings are unique ($\le 1$), $\mathrm{Cap}_2^{(6)}$ is non-empty on all $5$ orbits, $\mathrm{Cap}_3^{(6)}$ has a *single* internal Kempe class on all $5$ orbits, and the $Z_2$-flip graph on $\mathrm{adj}_{\mathrm{prev}}(v)$ is connected for all $5$ orbits. By the exact same cap induction as in Theorem 5.1, $\mathrm{Cap}_L^{(6)}$ has a single internal Kempe class for all $L \ge 3$. Moreover, the $24$ valid $(2,2,2)$ South-hexagon states (unique hexagon coloring per state) form a single connected component under internal Kempe switches of the bottom $\mathrm{Cap}_2^{(6)}$ together with global $S_3$; since $k - 3 \ge 2$, the top $\mathrm{Cap}_{k-3}^{(6)}$ realizes every witnessing boundary $u$, merging all $(2,2,2)$ colorings of $C_{12k}$ ($k \ge 5$) into one Kempe class.
- *Explicit cross-sector bridges:* Let $S_0 = (1,1,2,3,3,2)$, $S_1 = (1,1,2,2,3,3)$, $S_2 = (1,1,3,2,2,3)$, $S_3 = (1,1,3,3,2,2)$ (a $4$-cycle in $(2,2,2)$ with $S_0, S_2$ valid hexagon caps), and let $u^* = (1,1,3,3,3,3)$ in $(4,2,0)$. For every *odd* $k \ge 3$, the coloring with layer sequence $v_r = S_{r \bmod 4}$ ($0 \le r < k$) differs from the constant coloring $u_r \equiv u^*$ solely by swapping colors $2$ and $3$ ($n_3 = 0$, a union of $(2,3)$-Kempe cycles), merging the two sectors into $|\mathcal{K}(C_{12k})| = 1$ ($\beta_{\mathrm{conn}} = 0$). For every *even* $k \ge 4$, the $(2,2,2)$ coloring with prefix $[(2,1,3,2,1,3), (1,2,3,1,2,3), (1,1,3,3,2,2)]$ followed by $S_0, S_1, \dots, S_{(k-4)\bmod 4}$ agrees with $u_r \equiv u^*$ on positions $\{0,1\}$ and swaps only $\{2,3\}$ below ring $3$, achieving $n_3 = 4$ with branching vertices $V_3 = \{4, 9, 16, 21\}$ frozen inside the top four rings. Thus $|\mathcal{K}(C_{12k})| = 2$ and $\beta_{\min}(C_{12k}) = \beta_{\mathrm{conn}}(C_{12k}) = 4$ for all even $k \ge 2$. $\blacksquare$

---

## 6. Exhaustive Fullerene Censuses and $\lambda_c = 4$ Evidence

### 6.1 Methodology and Cross-Validation

We implemented a self-contained C++17 census program (`fullerene_beta_census.cpp`) that generates all fullerene isomers on $20 \le n \le 50$ vertices via the Fowler–Manolopoulos face-spiral algorithm, deduplicates them using a canonical planar-dual BFS code over all $2 \cdot 6F$ directed flags, constructs the primal cubic graph with consistent counterclockwise face orientation, enumerates all Tait colorings modulo $S_3$ by MRV backtracking, partitions them into Kempe classes via BFS, and computes $\beta_{\mathrm{conn}}(G)$ using a bit-parallel vertex-mask representation with Disjoint Set Union (DSU) over increasing thresholds $k \in \{2, 4, 6, \dots\}$. Using $128$-bit vertex masks and an IPR-pruned mode (`--mode ipr` and `--mode leapfrog`), the same program extends exact computation to all $18$ IPR fullerenes on $60 \le n \le 80$ vertices and the leapfrog fullerene $C_{84}(T_d) = \mathrm{Le}(C_{28}(T_d))$.

At every vertex count $n \in \{20, 22, \dots, 50\}$, the number of deduplicated isomers matches [OEIS A007894](https://oeis.org/A007894) (see also [MathWorld](https://mathworld.wolfram.com/Fullerene.html)) identically ($812$ isomers total), and the IPR isomer counts for $60 \le n \le 80$ match the classical IPR inventory identically ($18$ isomers total). We verified Theorem 3.1 on every Kempe class of all $831$ tested fullerenes (zero violations) and cross-checked $C_{20}$, $C_{24}$, $C_{20}\#_3 K_4$, $\mathrm{Trunc}(C_{20})$, and $C_{60}(I_h)$ via a completely independent Python 3 script (`verify_all.py`, sharing zero code, no spiral generator, and no bitmasks), reproducing every invariant bit-for-bit:
- $C_{20}$ ($n=20$): $T/6 = 10$, $|\mathcal{K}| = 10$, $\beta_{\min} = 2$ ($15$e), $\beta_{\mathrm{conn}} = 4$ ($12$e), $\pi \in \{0\}$.
- $C_{24}$ ($n=24$): $T/6 = 20$, $|\mathcal{K}| = 2$ ($[16,4]$), $\beta_{\min} = \beta_{\mathrm{conn}} = 4$ ($16$e), $\pi \in \{0,2\}$.
- $C_{20}\#_3 K_4$ ($n=22$): $T/6 = 10$, $|\mathcal{K}| = 10$, $\beta_{\min} = 2$ ($15$e), $\beta_{\mathrm{conn}} = 4$ ($12$e), $\pi \in \{2\}$.
- $\mathrm{Trunc}(C_{20})$ ($n=60$): $T/6 = 10$, $|\mathcal{K}| = 10$, $\beta_{\min} = 6$ ($45$e), $\beta_{\mathrm{conn}} = 12$ ($36$e), $\pi \in \{0\}$.
- $C_{60}(I_h)$ ($n=60$): $T/6 = 3{,}190$, $|\mathcal{K}| = 52$ ($[1680_{\pi=0}, 1400_{\pi=2}, 4^{20}_{\pi=2}, 1^{30}_{\pi=0}]$).

### 6.2 Complete Census of All 812 Fullerenes ($C_{20}$–$C_{50}$)

Table 1 summarizes the exact distribution of $\beta_{\mathrm{conn}}(G)$ across all $812$ fullerenes on $20 \le n \le 50$ vertices (matching [OEIS A007894](https://oeis.org/A007894)). The rightmost column counts isomers with $\beta_{\mathrm{conn}}(G) \ge 4$ whose Tait colorings all share a single Vigneron parity $\pi(c)$.

| $n$ | Isomers | $\beta_{\mathrm{conn}} = 0$ | $\beta_{\mathrm{conn}} = 2$ | $\beta_{\mathrm{conn}} = 4$ | $\beta_{\mathrm{conn}} = 6$ | $\beta_{\mathrm{conn}} \ge 8$ | Single-$\pi$, $\beta_{\mathrm{conn}} \ge 4$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 20 | 1 | 0 | 0 | 1 | 0 | 0 | 1 ($C_{20}$) |
| 22 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| 24 | 1 | 0 | 0 | 1 | 0 | 0 | 0 |
| 26 | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| 28 | 2 | 0 | 0 | 1 | 1 | 0 | 0 |
| 30 | 3 | 1 | 0 | 2 | 0 | 0 | 1 ($C_{30}\#3$) |
| 32 | 6 | 0 | 1 | 5 | 0 | 0 | 0 |
| 34 | 6 | 0 | 0 | 6 | 0 | 0 | 0 |
| 36 | 15 | 1 | 0 | 14 | 0 | 0 | 0 |
| 38 | 17 | 0 | 1 | 16 | 0 | 0 | 0 |
| 40 | 40 | 2 | 0 | 38 | 0 | 0 | 0 |
| 42 | 45 | 0 | 0 | 45 | 0 | 0 | 0 |
| 44 | 89 | 0 | 0 | 89 | 0 | 0 | 0 |
| 46 | 116 | 0 | 0 | 116 | 0 | 0 | 0 |
| 48 | 199 | 0 | 1 | 198 | 0 | 0 | 0 |
| 50 | 271 | 1 | 0 | 270 | 0 | 0 | 0 |
| **Total** | **812** | **5** | **4** | **802** | **1** | **0** | **2** |

Three structural phenomena emerge immediately from Table 1:
1. **Overwhelming concentration at $\beta_{\mathrm{conn}} = 4$:** Exactly $802$ of the $812$ isomers ($98.8\%$) satisfy $\beta_{\mathrm{conn}}(G) = 4$, and *every* fullerene on $30 \le n \le 50$ vertices satisfies $\beta_{\mathrm{conn}}(G) \le 4$. Only five isomers are Kempe-connected ($\beta_{\mathrm{conn}} = 0$, including $C_{30}(D_{5h})$ with $T/6 = 40$ and $C_{36}(D_{6h})$ with $T/6 = 152$), four have $\beta_{\mathrm{conn}} = 2$ (at $n = 26, 32, 38, 48$), and $C_{28}(T_d)$ is the sole $\beta_{\mathrm{conn}} = 6$ peak.
2. **Power of the Vigneron–$\Theta$ Parity Theorem:** Among the $803$ fullerenes with $\beta_{\mathrm{conn}}(G) \ge 4$, $801$ ($99.75\%$) admit Tait colorings of both parities $\pi \in \{0, 2\}$ (or $\{1, 3\}$ for $n \equiv 2 \pmod 4$) and are therefore *analytically certified* to have $\beta_{\mathrm{conn}}(G) \ge 4$ by Corollary 3.2.
3. **Single-parity $\beta_{\mathrm{conn}} = 4$ exceptions:** Only two isomers up to $C_{50}$ have $\beta_{\mathrm{conn}}(G) \ge 4$ despite having a single Vigneron parity: the dodecahedron $C_{20}$ (Theorem 4.1) and the isomer $C_{30}\#3$ ($|\mathrm{Aut}| = 4$, $T/6 = 16$, $|\mathcal{K}| = 8$ with class sizes $[2^8]$, $\beta_{\min} = 2$, $\beta_{\mathrm{conn}} = 4$).

### 6.3 Complete IPR Census ($C_{60}$–$C_{80}$) and the $C_{84}(T_d)$ Leapfrog Contrast

Because the smallest IPR fullerene is buckminsterfullerene $C_{60}(I_h)$, the $C_{20}$–$C_{50}$ census contains no IPR isomers. To stress-test whether high-symmetry IPR cages can exhibit rigidity exceeding $\beta_{\mathrm{conn}} = 4$, we exhaustively computed $\beta_{\mathrm{conn}}(G)$ for *all $18$ IPR fullerenes* on $60 \le n \le 80$ vertices, together with $C_{84}(T_d) = \mathrm{Le}(C_{28}(T_d))$, the direct $3\times$ leapfrog magnification of the unique $\beta_{\mathrm{conn}} = 6$ peak $C_{28}(T_d)$. Table 2 reports the exact results.

| Fullerene (IPR) | Isomers | $|\mathrm{Aut}|$ (range) | $T/6$ (range) | $|\mathcal{K}|$ (range) | Parities | Exact $\beta_{\mathrm{conn}}$ |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| $C_{60}$ ($I_h$) | 1 | 120 | 3,190 | 52 | 2 | 4 |
| $C_{70}$ ($D_{5h}$) | 1 | 20 | 12,870 | 32 | 2 | 4 |
| $C_{72}$ ($D_{6d}$) | 1 | 24 | 23,972 | 50 | 2 | 4 |
| $C_{74}$ ($D_{3h}$) | 1 | 12 | 19,902 | 14 | 2 | 4 |
| $C_{76}$ ($T_d, D_2$) | 2 | 4–24 | 24,862–30,293 | 59–117 | 2 | 4 (all 2) |
| $C_{78}$ | 5 | 4–12 | 38,416–76,540 | 10–74 | 2 | 4 (all 5) |
| $C_{80}$ ($I_h$, etc.) | 7 | 4–120 | 50,394–87,270 | 30–156 | 2 | 4 (all 7) |
| **$C_{84}(T_d) = \mathrm{Le}(C_{28})$** | **1** | **24** | **239,444** | **36** | **2** | **4** |

Every single one of these $19$ IPR fullerenes achieves $\beta_{\mathrm{conn}}(G) = 4$, and all $19$ admit both Vigneron parities $\pi \in \{0, 2\}$ (certifying $\beta_{\mathrm{conn}}(G) \ge 4$ via Corollary 3.2). Two fine-grained observations stand out:
- **Two-continent dominance:** On the largest high-symmetry cages, almost all Tait colorings merge into just two giant Kempe classes of opposite parities surrounded by small symmetric satellite classes—for example, $C_{60}(I_h)$ decomposes into $[1680_{\pi=0},\, 1400_{\pi=2},\, 4^{20}_{\pi=2},\, 1^{30}_{\pi=0}]$ ($\beta_{\min} = 2$, $\beta_{\mathrm{conn}} = 4$), $C_{80}(I_h)$ into $[53640_{\pi=0},\, 3200_{\pi=2},\, 30^{24}_{\pi=2},\, 4^{10}_{\pi=0},\, 1^{120}_{\pi=2}]$, and $C_{84}(T_d)$ into $[224836_{\pi=2},\, 14574_{\pi=0},\, 1^{34}_{\pi=0}]$.
- **Sharp $\lambda_c = 3$ vs. $\lambda_c = 5$ contrast at $n = 84$:** Starting from $C_{28}(T_d)$ ($\beta_{\mathrm{conn}} = 6$), both vertex truncation $\mathrm{Trunc}(C_{28}(T_d))$ and the leapfrog $\mathrm{Le}(C_{28}(T_d)) = C_{84}(T_d)$ triple the vertex count to $n = 84$ while preserving the full $T_d$ symmetry group ($|\mathrm{Aut}| = 24$). Yet $\mathrm{Trunc}(C_{28}(T_d))$ ($\lambda_c = 3$) triples the branching threshold to $\beta_{\mathrm{conn}} = 18$ (Theorem 2.3), whereas $\mathrm{Le}(C_{28}(T_d))$ ($\lambda_c = 5$) collapses it down to $\beta_{\mathrm{conn}} = 4$.

### 6.4 Why 4-Edge-Cut Gluings Fail to Scale $\beta_{\mathrm{conn}}$ at $\lambda_c = 4$

In light of the linear scaling at $\lambda_c = 3$ (Corollary 2.4) and the boundedness at $\lambda_c = 5$ (Theorems 5.1–5.2 and Tables 1–2), it is natural to ask whether $\beta_{\mathrm{conn}}(G)$ can be forced to grow via $4$-edge-cut gluings ($\lambda_c = 4$).

A fundamental obstruction arises from the Four-Color Theorem: for any bridgeless planar cubic graph $G_1$ with a deleted edge $e = uv$ leaving four half-edges $a_1, a_2$ (at $u$) and $b_1, b_2$ (at $v$), no such planar $4$-boundary gadget can forbid the monochromatic-pair configuration $c(a_1) = c(a_2)$ (which corresponds to contracting $e$ into a $4$-valent vertex and splitting along the opposite diagonal, yielding a bridgeless planar cubic graph that always admits a Tait coloring by the Four-Color Theorem). Unlike a $3$-edge cut, which forces all three cut edges to carry distinct colors and yields a rigid Cartesian product on $\mathcal{T}/S_3$, a $4$-edge cut admits *matched-pair* colorings ($c(a_1)=c(a_2)=c(b_1)=c(b_2)$ or $c(a_1)=c(a_2) \neq c(b_1)=c(b_2)$) that create abundant new Kempe cycles crossing the cut.

Direct computational tests confirm this collapse of $\beta_{\mathrm{conn}}$ under $4$-sums $G_1 \#_4 G_2$ (removing an edge from each factor and joining the four open half-edges planarly):
- $C_{20} \#_4 C_{20}$ ($n = 36$, both planar twists): $T/6 = 96$, $|\mathcal{K}| = 2$, and $\beta_{\mathrm{conn}} = 2$ (dropping from $\beta_{\mathrm{conn}}(C_{20}) = 4$).
- $C_{28}(T_d) \#_4 C_{28}(T_d)$ ($n = 52$, tested across distinct edge orbits): $T/6 = 1{,}296$ and $576$, both with $|\mathcal{K}| = 3$ and $\beta_{\mathrm{conn}} = 4$ (dropping from $\beta_{\mathrm{conn}}(C_{28}(T_d)) = 6$).

---

## 7. Conjectures and Open Problems

Our theoretical results (Corollary 2.4, Theorem 3.1, Theorems 5.1–5.2) and exhaustive censuses across $831$ fullerene isomers point to a sharp phase transition between cyclic $3$-edge-connectivity and cyclic $5$-edge-connectivity. We conclude with three concrete open problems.

> **Conjecture 7.1 (Bounded Fullerene Branching Threshold).**  
> Every fullerene graph $G$ satisfies $\beta_{\mathrm{conn}}(G) \le 6$. Moreover, $C_{28}(T_d)$ is the unique fullerene with $\beta_{\mathrm{conn}}(G) = 6$; every fullerene on $n \ge 30$ vertices satisfies $\beta_{\mathrm{conn}}(G) \le 4$.

> **Problem 7.2 (Asymptotic Behavior at $\lambda_c = 4$).**  
> Does there exist an infinite family of cyclically $4$-edge-connected plane cubic graphs with unbounded $\beta_{\mathrm{conn}}(G)$, or is $\beta_{\mathrm{conn}}(G)$ bounded by a constant on all plane cubic graphs with $\lambda_c(G) \ge 4$?

> **Problem 7.3 (Characterization of Single-Parity Obstructions).**  
> Are there infinitely many fullerene graphs (or cyclically $5$-edge-connected plane cubic graphs) whose Tait colorings all share a single Vigneron parity $\pi(c)$ yet satisfy $\beta_{\mathrm{conn}}(G) \ge 4$ (generalizing $C_{20}$ and $C_{30}\#3$)?

---

## Acknowledgements and Reproducibility

**Code and Data Availability.** All computational results and computer-verified finite lemmas reported in this paper are fully reproducible via two self-contained companion scripts: `fullerene_beta_census.cpp` (C++17; exhaustive $812$-isomer $C_{20}$–$C_{50}$ census, complete $18$-isomer $C_{60}$–$C_{80}$ IPR census, and $C_{84}(T_d) = \mathrm{Le}(C_{28}(T_d))$ contrast) and `verify_all.py` (Python 3; independent cross-validation of $C_{20}$, $C_{24}$, $C_{20}\#_3 K_4$, $\mathrm{Trunc}(C_{20})$, and $C_{60}(I_h)$, plus all finite lemmas and periodic bridges for Theorems 5.1 and 5.2).

**AI-Assistance Disclosure.** [Note to author before submission: disclose the role of AI tools in mathematical exploration, code generation, and manuscript drafting in accordance with the target journal's policy—for example, the [Electronic Journal of Combinatorics submission guidelines](https://www.combinatorics.org/ojs/index.php/eljc/about/submissions)—and confirm that the human author has independently verified every mathematical proof, definition, and computational result.]

---

## References

1. L. Esperet, K. Hendrey, A. Lagoutte, E. Marseloo, S. Norin, and R. Steiner, *Nowhere-zero flow reconfiguration*, arXiv preprint, 2025 (v4, July 2026), [arXiv:2512.17342](https://arxiv.org/abs/2512.17342).
2. D. A. Hoang, *Kempe reachability with $k \ge 3$ colors is PSPACE-complete on claw-free graphs*, arXiv preprint, October 2026, [arXiv:2610.31263](https://arxiv.org/abs/2610.31263).
3. L. H. Kauffman, *Map coloring and the vector cross product*, J. Combin. Theory Ser. B **48** (1990), no. 2, 145–154, [doi:10.1016/0095-8956(90)90112-D](https://www.researchgate.net/publication/222795013_Map_coloring_and_the_vector_cross_product).
4. M. Khovanov and L.-H. Robert, *Conical $\mathfrak{sl}_3$ foams*, J. Comb. Algebra **6** (2022), no. 1–2, 1–45, [arXiv:2011.11077](https://arxiv.org/abs/2011.11077).
5. OEIS Foundation Inc., *Number of fullerene isomers with $2n$ carbon atoms (Sequence A007894)*, The On-Line Encyclopedia of Integer Sequences, [https://oeis.org/A007894](https://oeis.org/A007894).
6. L. Vigneron, *Remarques sur les réseaux cubiques de classe $3$ associés au problème des $4$ couleurs*, C. R. Acad. Sci. Paris **223** (1946), 770–772.
7. E. W. Weisstein, *Fullerene*, MathWorld—A Wolfram Web Resource, [https://mathworld.wolfram.com/Fullerene.html](https://mathworld.wolfram.com/Fullerene.html).
