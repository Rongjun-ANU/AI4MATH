# Branching Complexity of Tait-Coloring Reconfiguration on Plane Cubic Graphs and Fullerenes

**Gemini 4 Neon, GPT 6.2 Astra and Igniz**

December 2, 2026

## Abstract

Kempe equivalence of Tait colorings ($3$-edge-colorings) on cubic graphs corresponds to reconfiguring colorings along vertex-disjoint alternating cycles (zero branching vertices, $n_3 = 0$). When the Kempe reconfiguration graph is disconnected, any reconfiguration sequence between two Tait colorings $c_1, c_2$ in different Kempe classes must contain a move with a nonempty set $V_3$ of branching vertices at which all three incident edges change color. We introduce the graded reconfiguration graph $\mathcal{R}_k(G)$ permitting moves with $n_3 \le k$, together with the minimum inter-class branching number $\beta_{\min}(G)$ and the reconfiguration branching threshold $\beta_{\mathrm{conn}}(G)$.

We establish four main results. First, any transition support decomposes uniquely into Kempe cycles and a subdivision of a loopless, bridgeless, properly $3$-edge-colored cubic multigraph on $n_3$ vertices; full vertex truncation satisfies $\beta_{\mathrm{conn}}(\mathrm{Trunc}(G)) = 3\beta_{\mathrm{conn}}(G)$, producing an infinite family of $3$-connected plane cubic graphs ($\lambda_c = 3$) with $\beta_{\mathrm{conn}}(G) = \frac{3}{14}|V(G)| = \Theta(|V(G)|)$. Second, we prove the **Vigneron–$\Theta$ Parity Invariance Theorem**: on every $2$-connected plane cubic graph, $\pi(c) := N_+(c) \bmod 4$ satisfies $N_+(c) \equiv |V(G)|/2 \pmod 2$ and is invariant under $S_3$ permutations, Kempe moves ($n_3 = 0$), and $\Theta$-moves ($n_3 = 2$), forcing $\beta_{\mathrm{conn}}(G) \ge 4$ whenever both admissible parities occur. Third, we prove exact thresholds for two infinite nanotube fullerene families: the $5$-fold family $C_{10k}$ ($k \ge 5$) has two Kempe classes at the admissible parities $\{k \bmod 2, (k \bmod 2)+2\}$ with $\beta_{\min} = \beta_{\mathrm{conn}} = 4$, while the $6$-fold family $C_{12k}$ ($k \ge 2$) oscillates between $\beta_{\mathrm{conn}} = 0$ (odd $k \ge 3$) and $\beta_{\min} = \beta_{\mathrm{conn}} = 4$ (even $k \ge 2$). Fourth, we give exact structural profiles for $C_{20}$ and $C_{28}(T_d)$ (the unique peak $\beta_{\min} = \beta_{\mathrm{conn}} = 6$ among all $812$ fullerenes with $20 \le n \le 50$), and analyze $4$-edge-cut gluings of $3$-edge-connected factors, showing both why compatible self-gluings break the $3$-edge-cut product mechanism and how heterogeneous $\lambda_c = 4$ gluings (or self-gluings along non-equivalent edges) can exhibit boundary-type incompatibility.

---

## 1. Introduction and Basic Definitions

Let $G = (V, E)$ be a finite, simple, $2$-connected plane cubic graph on $n = |V|$ vertices (so $n$ is even and $|E| = 3n/2$). A **Tait coloring** of $G$ is a proper $3$-edge-coloring $c : E \to \{1, 2, 3\}$. Identifying $\{1, 2, 3\}$ with the nonzero elements of the Klein four-group $\mathbb{Z}_2^2 = \{0, 1, 2, 3\}$, a map $c : E \to \mathbb{Z}_2^2 \setminus \{0\}$ is a Tait coloring if and only if the three incident edge colors at every vertex sum to $0$ in $\mathbb{Z}_2^2$. Let $\mathcal{T}(G)$ denote the set of all Tait colorings of $G$.

For two Tait colorings $c_1, c_2 \in \mathcal{T}(G)$, define their difference $\Delta(c_1, c_2) := c_1 + c_2 : E \to \mathbb{Z}_2^2$ and its **transition support**

$$H = \mathrm{supp}(c_1 + c_2) := \{ e \in E : c_1(e) \neq c_2(e) \}.$$

Because $c_1$ and $c_2$ both satisfy the $\mathbb{Z}_2^2$-flow condition at every vertex, $\Delta(c_1, c_2)$ is a nowhere-zero $\mathbb{Z}_2^2$-flow on $H$, which forbids degree-$1$ vertices in $H$. Thus every vertex $v \in V$ has degree $0$, $2$, or $3$ in $H$, partitioning $V$ into $V_0(H) \sqcup V_2(H) \sqcup V_3(H)$.

**Definition 1.1 (Branching complexity and graded reconfiguration).** For $c_1, c_2 \in \mathcal{T}(G)$, the *branching count* is $n_3(c_1, c_2) := |V_3(\mathrm{supp}(c_1 + c_2))|$. For any even integer $k \ge 0$, the *graded reconfiguration graph* $\mathcal{R}_k(G)$ has vertex set $\mathcal{T}(G)$ and edges joining $c_1, c_2$ whenever $n_3(c_1, c_2) \le k$.
- At $k = 0$, $H$ is a vertex-disjoint union of bicolored (Kempe) alternating cycles; the connected components of $\mathcal{R}_0(G)$ (modulo global color permutations $S_3$) form the set $\mathcal{K}(G)$ of *Kempe equivalence classes*.
- For two classes $K_i, K_j \in \mathcal{K}(G)$, their *inter-class branching distance* is $b(K_i, K_j) := \min \{ n_3(c_1, \sigma \circ c_2) : c_1 \in K_i,\; c_2 \in K_j,\; \sigma \in S_3 \}$.
- When $|\mathcal{K}(G)| \le 1$, set $\beta_{\min}(G) = \beta_{\mathrm{conn}}(G) = 0$. When $|\mathcal{K}(G)| \ge 2$, define $\beta_{\min}(G) := \min_{i \neq j} b(K_i, K_j)$ and the *reconfiguration branching threshold* $\beta_{\mathrm{conn}}(G) := \min \{ k \ge 0 : \mathcal{R}_k(G) \text{ is connected} \}$, which equals the minimax spanning tree weight on $\mathcal{K}(G)$ with edge weights $b(K_i, K_j)$.

For $2$-connected planar bipartite cubic graphs, belcastro and Haas [4] proved that all Tait colorings belong to one Kempe class, so $\beta_{\mathrm{conn}}=0$. The companion paper [6] treats all-hexagonal graphs on the torus and gives a family on which the minimum branching cost of leaving the directional coloring's Kempe class grows without bound.

---

## 2. Branching Skeletons, Triangle Insertion, and Linear Growth at $\lambda_c = 3$

**Lemma 2.1 (Branching skeleton decomposition).** For any $c_1, c_2 \in \mathcal{T}(G)$, the support $H = \mathrm{supp}(c_1 + c_2)$ decomposes uniquely into a vertex-disjoint union of Kempe cycles ($2$-regular components) together with a subdivision of a loopless, bridgeless, properly $3$-edge-colored cubic multigraph $M$ on $n_3 = |V_3(H)|$ vertices. In particular, $n_3$ is always even, and $n_3 = 2$ occurs if and only if the branching component is a $\Theta$-subdivision.

*Proof.* Every vertex of $H$ has degree $2$ or $3$, so $2|E(H)| = 2|V_2(H)| + 3|V_3(H)|$ forces $n_3 = |V_3(H)|$ to be even. Each $2$-regular component is an alternating bicolored cycle. Suppressing all degree-$2$ vertices in the remaining components yields a cubic multigraph $M$ on $V_3(H)$ whose edges inherit constant nonzero $\Delta$-labels in $\{1,2,3\}$. At every $v \in V_3(H)$, all three incident edges change color, so $c_1 \mapsto c_2$ acts as a $3$-cycle on $\{1,2,3\}$; hence the three incident $\Delta$-labels at $v$ are pairwise distinct, giving a proper $3$-edge-coloring of $M$. A loop would repeat a color at its endpoint, and a bridge would violate $\mathbb{Z}_2^2$-flow conservation across a $1$-edge cut. Thus $M$ is loopless and bridgeless. For $n_3 = 2$, the unique loopless bridgeless cubic multigraph is the $\Theta$-graph. $\square$

**Theorem 2.2 (Triangle-insertion and truncation scaling).** Let $G_v$ be obtained from a $2$-connected plane cubic graph $G$ by replacing a single vertex $v$ with a triangle $T_v = \{t_1, t_2, t_3\}$ attached to the three neighbors of $v$. Every Tait coloring $c \in \mathcal{T}(G)$ lifts uniquely to a Tait coloring $\tilde{c} \in \mathcal{T}(G_v)$, and for all $c_1, c_2 \in \mathcal{T}(G)$,

$$n_3(\tilde{c}_1, \tilde{c}_2) = n_3(c_1, c_2) + 2 \cdot \mathbf{1}\bigl[v \in V_3(\mathrm{supp}(c_1 + c_2))\bigr].$$

Consequently, full truncation $\mathrm{Trunc}(G)$ ($|V(\mathrm{Trunc}(G))| = 3|V(G)|$) satisfies $n_3(\tilde{c}_1, \tilde{c}_2) = 3 n_3(c_1, c_2)$ for all pairs, induces a canonical bijection $\mathcal{K}(\mathrm{Trunc}(G)) \cong \mathcal{K}(G)$, and yields

$$\beta_{\min}(\mathrm{Trunc}(G)) = 3\beta_{\min}(G), \qquad \beta_{\mathrm{conn}}(\mathrm{Trunc}(G)) = 3\beta_{\mathrm{conn}}(G).$$

*Proof.* Let $e_1, e_2, e_3$ be the three edges incident to $v$ in $G$, attached to $t_1, t_2, t_3$ in $G_v$. By $\mathbb{Z}_2^2$-flow conservation, $\{e_1, e_2, e_3\}$ carry three distinct colors and each triangle edge $t_i t_j$ opposite $e_k$ is uniquely forced to receive color $c(e_k)$. Comparing two lifts locally on $T_v$: (1) if $v \in V_0(H)$, no edge of $T_v$ changes ($0$ branching vertices); (2) if $v \in V_2(H)$, exactly two cut edges and two triangle edges change, giving degrees $(2,2,2)$ on $T_v$ ($0$ branching vertices); (3) if $v \in V_3(H)$, all three cut edges and all three triangle edges change, turning $t_1, t_2, t_3$ into $3$ branching vertices (net increase $+2$). Applying this rule at every vertex multiplies $n_3$ by exactly $3$ on all pairs. $\square$

**Corollary 2.3 (Linear growth at cyclic edge-connectivity $\lambda_c = 3$).** Let $G_0 = C_{28}(T_d)$ ($|V(G_0)| = 28$, $\beta_{\min}(G_0) = \beta_{\mathrm{conn}}(G_0) = 6$ by Proposition 4.2) and $G_r := \mathrm{Trunc}^r(G_0)$ for $r \ge 0$. Then $\{G_r\}_{r \ge 0}$ is an infinite family of $3$-connected plane cubic graphs (with $\lambda_c(G_r) = 3$ for $r \ge 1$) satisfying $|V(G_r)| = 28 \cdot 3^r$ and

$$\beta_{\min}(G_r) = \beta_{\mathrm{conn}}(G_r) = 6 \cdot 3^r = \frac{3}{14}|V(G_r)| = \Theta(|V(G_r)|).$$

---

## 3. The Vigneron–$\Theta$ Parity Invariance Theorem

For a $2$-connected plane cubic graph $G$ with a fixed spherical embedding and a Tait coloring $c \in \mathcal{T}(G)$, define the **Vigneron vertex sign** [Vigneron 1946] $\varepsilon_c(v) = +1$ if colors $(1,2,3)$ appear in counter-clockwise (CCW) cyclic order around $v$, and $\varepsilon_c(v) = -1$ if clockwise (CW). Set $N_+(c) := |\{v \in V(G) : \varepsilon_c(v) = +1\}|$, $N_-(c) := n - N_+(c)$, and define the **Vigneron parity**

$$\pi(c) := N_+(c) \bmod 4 \in \{0, 1, 2, 3\}.$$

**Theorem 3.1 (Vigneron–$\Theta$ Parity Invariance).** Let $G$ be a $2$-connected plane cubic graph on $n$ vertices.
1. For every $c \in \mathcal{T}(G)$, $N_+(c) - N_-(c) \equiv 0 \pmod 4$, or equivalently $N_+(c) \equiv n/2 \pmod 2$. In particular, $\pi(\sigma \circ c) = \pi(c)$ for every $\sigma \in S_3$, and only two residues modulo $4$ are admissible: $\{0, 2\}$ when $n \equiv 0 \pmod 4$ and $\{1, 3\}$ when $n \equiv 2 \pmod 4$.
2. If $c_1, c_2 \in \mathcal{T}(G)$ satisfy $n_3(c_1, c_2) \le 2$ (in particular, across any Kempe move or $\Theta$-move), then $\pi(c_1) = \pi(c_2)$.

*Proof.* Along an oriented $(1,2)$-alternating path or cycle $P$ of even order $|V(P)| = 2m$ with $a$ color-$3$ hanging edges leaving $P$ to its left, pairing consecutive vertices yields the elementary identity $\sum_{v \in P} \varepsilon_c(v) \equiv 2a \pmod 4$.

*(1)* Partition $V(G)$ into $(1,2)$-alternating cycles $C_1, \dots, C_r$, each oriented CCW around its interior open disk $D_i$. Every vertex on $C_i$ already uses its color-$1$ and color-$2$ incident edges along $C_i$, so no color-$1$ edge enters $D_i$ from $C_i$. Hence the color-$1$ edges inside $D_i$ form a perfect matching on the strictly interior vertices $V(G) \cap D_i$, forcing $|V(G) \cap D_i|$ to be even. Counting color-$3$ incidences in $D_i$ (noting that each color-$3$ chord between two vertices of $C_i$ contributes $2$ to $a_i$) gives $a_i \equiv |V(G) \cap D_i| \equiv 0 \pmod 2$. Thus $\sum_{v \in C_i} \varepsilon_c(v) \equiv 2a_i \equiv 0 \pmod 4$, and summing over $i$ yields $N_+(c) - N_-(c) \equiv 0 \pmod 4$, i.e., $N_+(c) \equiv n/2 \pmod 2$. Even permutations in $S_3$ preserve $\varepsilon_c$, while odd permutations negate $\varepsilon_c$, giving $N_+(\sigma \circ c) = N_-(c) \equiv N_+(c) \pmod 4$.

*(2)* By Lemma 2.1, $H = \mathrm{supp}(c_1 + c_2)$ decomposes into Kempe cycles plus either the empty graph ($n_3 = 0$) or a single $\Theta$-subdivision ($n_3 = 2$). Swapping a Kempe cycle $C$ changes $N_+$ by $-\sum_{v \in C} \varepsilon_{c_1}(v) \equiv 0 \pmod 4$. Flip the cycle components one at a time. They are vertex-disjoint from one another and from the branching component, so each flip preserves $\pi$ and leaves the colors on the remaining components unchanged. When $n_3=0$ this reaches $c_2$. When $n_3=2$, use the resulting coloring as $c_1$ for the remaining $\Theta$-move. For a $\Theta$-subdivision with $V_3(H) = \{u, v\}$ joined by internally disjoint paths $P_1, P_2, P_3$ of $\Delta$-labels $1,2,3$, $c_1 \mapsto c_2$ preserves $\varepsilon$ at $u, v$ and negates $\varepsilon$ on each interior set $I_j := V(P_j) \setminus \{u, v\}$, so $N_+(c_2) - N_+(c_1) = -\sum_{j=1}^3 \sum_{w \in I_j} \varepsilon_{c_1}(w)$. Planarity splits $S^2 \setminus (P_1 \cup P_2 \cup P_3)$ into three open disks $R_{12}, R_{23}, R_{31}$. On $\partial R_{12} = P_1 \cup P_2$, vertices of $I_1$ send only color-$1$ hanging edges into $R_{12}$, vertices of $I_2$ send only color-$2$ hanging edges into $R_{12}$, and $u, v$ send none; hence no color-$3$ edge hangs into $R_{12}$ from its boundary. Color-$3$ edges therefore match all strictly interior vertices $V(G) \cap R_{12}$ in pairs, so $|V(G) \cap R_{12}|$ is even. Counting color-$1$ and color-$2$ incidences in $R_{12}$ (with chords contributing $2$) shows $a_1 \equiv b_2 \equiv |V(G) \cap R_{12}| \equiv 0 \pmod 2$, and symmetrically all six hanging-edge counts $a_j, b_j$ are even. Thus $|I_j| = a_j + b_j$ is even (forcing all three branch lengths $\ell_j = |I_j|+1$ to be odd), and $\sum_{w \in I_j} \varepsilon_{c_1}(w) \equiv 2a_j \equiv 0 \pmod 4$, giving $\pi(c_2) = \pi(c_1)$. $\square$

**Corollary 3.2 (Dual-parity obstruction).** If a $2$-connected plane cubic graph $G$ admits Tait colorings of both admissible Vigneron parities, then $\beta_{\mathrm{conn}}(G) \ge 4$.

---

## 4. Geometric and Structural Obstructions in $C_{20}$ and $C_{28}(T_d)$

**Theorem 4.1 ($C_{20}$ Inscribed-Tetrahedron Theorem).** Let $C_{20}$ be the dodecahedron graph ($n = 20$, $|\mathrm{Aut}(C_{20})| = 120$).
1. Every $c \in \mathcal{T}(C_{20})$ satisfies $\{N_+(c), N_-(c)\} = \{4, 16\}$ and $\pi(c) = 0$. Mapping $c$ to its $4$-element minority-sign vertex set $T(c) \subset V(C_{20})$ induces a canonical bijection between $\mathcal{T}(C_{20})/S_3$ ($10$ singleton Kempe classes) and the $10$ inscribed regular tetrahedra of $C_{20}$ (vertex $4$-sets of pairwise graph distance $3$).
2. Under the rotational icosahedral group $A_5 \subset I_h = \mathrm{Aut}(C_{20})$, these $10$ tetrahedra split into two $5$-element orbits $\mathcal{O}_L, \mathcal{O}_R$, each partitioning $V(C_{20})$ into five disjoint tetrahedra.
3. For any two distinct classes $c_i, c_j \in \mathcal{T}(C_{20})/S_3$, the inter-class branching distance and minimum number of changed edges are:
   - **$b = 2$ (min. $15$ changed edges, branch lengths $5,5,5$):** $20$ pairs in the same $A_5$-orbit ($\mathcal{O}_L$ or $\mathcal{O}_R$);
   - **$b = 4$ (min. $12$ changed edges):** $20$ non-antipodal opposite-orbit pairs ($|T_i \cap T_j| = 1$);
   - **$b = 4$ (min. $18$ changed edges, six paths of length $3$):** $5$ antipodal opposite-orbit pairs ($T_j = -T_i$).

Consequently, $\mathcal{R}_2(C_{20})/S_3 \cong K_5 \sqcup K_5$, and $\beta_{\min}(C_{20}) = 2 < \beta_{\mathrm{conn}}(C_{20}) = 4$.

*Proof.* Parts (1) and (2) follow from direct enumeration of the $10$ colorings in $\mathcal{T}(C_{20})/S_3$, the $10$ distance-$3$ inscribed tetrahedra, and the $60$ orientation-preserving automorphisms of $C_{20}$ in `verify_all.py` (with coloring count, class count, and branching thresholds independently cross-checked by `fullerene_beta_census.cpp`; cf. Khovanov–Robert [2021]). Same-majority $\Theta$-bridges are ruled out analytically: $V_2(H) = T(c_1) \triangle T(c_2)$ would force $|V_2(H)| \le 8$, whereas odd branch lengths in a girth-$5$ graph with no $6$-cycles require $\ell_i + \ell_j \ge 8$, hence $\ell_1 + \ell_2 + \ell_3 \ge 13$ and $|V_2(H)| \ge 10 > 8$. Exhaustive enumeration over all $45 \times 6 = 270$ relative colorings confirms the $20/20/5$ orbit split: for the $5$ antipodal pairs ($T_i \cap T_j = \emptyset$), the sign partition forces $n_2 \in \{8, 12\}$ and hence $|E(H)| = n_2 + 6 \in \{14, 18\}$ at $n_3 = 4$, immediately ruling out $12$ edges; the exact minimum is $18$ changed edges (six paths of length $3$). $\square$

**Proposition 4.2 (Rigidity profile of $C_{28}(T_d)$).** The tetrahedral fullerene $C_{28}(T_d)$ ($|\mathrm{Aut}| = 24$, four tetrahedral pentagon triples and four isolated hexagons) has $|\mathcal{T}(C_{28}(T_d))|/6 = 30$ Tait colorings modulo $S_3$, partitioning into two Kempe equivalence classes $K_0, K_1$:
- **$|K_0| = 10$ (Vigneron parity $\pi = 0$):** the single-swap Kempe graph on $K_0$ has degree sequence $(9, 3, 3, 3, 3, 3, 3, 3, 3, 3)$ and is isomorphic to $K_1 \vee 3K_3$ (three copies of $K_4$ sharing one central vertex). The central vertex is the unique $T_d$-invariant Tait coloring (Kempe cycle spectrum $[8^6, 12^3]$); removing it leaves three disjoint triangles among the $9$ outer colorings (each with spectrum $[8^2, 12, 28^2]$).
- **$|K_1| = 20$ (Vigneron parity $\pi = 2$):** $8$ colorings have Kempe cycle spectrum $[8^3, 20^3]$ and $12$ have $[8^2, 14^2, 20^2]$.
- **Zero $2$-colored hexagons:** every Kempe cycle across all $30$ colorings has length $\ge 8$.
- **Exact cross-class $n_3$ distribution:** across all $20 \times 10 \times 6 = 1{,}200$ ordered cross-class pairs, counts are $n_3 = 6$: $120$; $n_3 = 8$: $432$; $n_3 = 10$: $400$; $n_3 = 12$: $224$; $n_3 = 14$: $24$; and $0$ pairs with $n_3 \le 4$. Thus $\beta_{\min}(C_{28}(T_d)) = \beta_{\mathrm{conn}}(C_{28}(T_d)) = 6$, attained at $23$ changed edges.

*Verification.* Verified in `verify_all.py` (Euler characteristic $28 - 42 + 16 = 2$, exact single-cycle Kempe adjacency, all four Kempe cycle spectra, all $24$ automorphisms confirming uniqueness of the $T_d$-invariant center, and the full $1{,}200$-pair histogram), with coloring count, class sizes, Vigneron parities, $\beta_{\min} = \beta_{\mathrm{conn}} = 6$, and the $23$-edge minimum independently cross-checked by `fullerene_beta_census.cpp`.

---

## 5. Exact Branching Thresholds for Two Infinite Nanotube Families

### 5.1 The $5$-fold $(5,0)$ Nanotube Family $C_{10k}$

**Theorem 5.1 (Infinite $5$-fold $(5,0)$ nanotube family $C_{10k}$).** Let $C_{10k}$ ($k \ge 2$) be the $5$-fold $(5,0)$ zigzag nanotube fullerene consisting of $k - 2$ zigzag hexagonal belts capped at both ends by $6$-pentagon $C_{20}$ bowls.
1. For $k = 2, 3, 4$: $\beta_{\mathrm{conn}}(C_{20}) = 4$; $\beta_{\mathrm{conn}}(C_{30}) = 0$ ($|\mathcal{T}|/6 = 40$, $|\mathcal{K}| = 1$, $\pi = 3$); and $\beta_{\min}(C_{40}) = \beta_{\mathrm{conn}}(C_{40}) = 4$ ($|\mathcal{T}|/6 = 200$, $|\mathcal{K}| = 6$: one class of size $160$ at $\pi = 2$ and five classes of size $8$ at $\pi = 0$).
2. For every integer $k \ge 5$, $C_{10k}$ has **exactly two** Kempe equivalence classes, one for each admissible Vigneron parity $\pi \in \{k \bmod 2,\; (k \bmod 2) + 2\}$ (i.e., $\{0, 2\}$ for even $k$ and $\{1, 3\}$ for odd $k$), and satisfies $\beta_{\min}(C_{10k}) = \beta_{\mathrm{conn}}(C_{10k}) = 4$.

In particular, $\beta_{\mathrm{conn}}(C_{10k}) \le 4$ for all $k \ge 2$.

*Proof.* Part (1) and the base case $k = 5$ ($C_{50}$: $|\mathcal{T}|/6 = 1{,}040$, $|\mathcal{K}| = 2$, $720$ colorings at $\pi = 1$ and $320$ at $\pi = 3$, matching $N_+ \equiv 50/2 = 25 \equiv 1 \pmod 2$, $\beta_{\min} = \beta_{\mathrm{conn}} = 4$) are verified directly by exhaustive enumeration.

For $k \ge 6$, let $\mathrm{Cap}_L$ denote the north cap with $2L + 1$ five-vertex rings ($5(2L+1)$ internal vertices, $5$ open boundary edges $E_{2L}$). By $\mathbb{Z}_2^2$-flow conservation, there are $60$ admissible boundary $5$-vectors (multiplicities $(3,1,1)$ up to $S_3$) forming two $D_5 \times S_3$-orbits represented by $(1,1,1,2,3)$ and $(1,1,2,1,3)$. Four finite local lemmas (all verified in `verify_all.py`) drive the induction:
- **Lemma A (Single-belt uniqueness):** Across all $60^2 = 3{,}600$ pairs $(u, v)$, $Z_1(u, v)$ admits at most one filling ($300$ unique, $3{,}300$ none).
- **Lemma B (Base caps $\mathrm{Cap}_3$ and $\mathrm{Cap}_4$):** For both boundary orbits and $L \in \{3, 4\}$, $\mathrm{Cap}_L$ partitions under internal Kempe moves into exactly two internal Kempe classes, one per admissible internal parity:
  - $\mathrm{Cap}_3$ ($35$ vertices): $(1,1,1,2,3)$ has $40$ fillings $[32(\pi_{\mathrm{cap}}=2),\, 8(\pi_{\mathrm{cap}}=0)]$; $(1,1,2,1,3)$ has $64$ fillings $[40(\pi_{\mathrm{cap}}=1),\, 24(\pi_{\mathrm{cap}}=3)]$.
  - $\mathrm{Cap}_4$ ($45$ vertices): $(1,1,1,2,3)$ has $208$ fillings $[144(\pi_{\mathrm{cap}}=1),\, 64(\pi_{\mathrm{cap}}=3)]$; $(1,1,2,1,3)$ has $336$ fillings $[192(\pi_{\mathrm{cap}}=0),\, 144(\pi_{\mathrm{cap}}=2)]$.
  On $\mathrm{Cap}_3$ with boundary $(1,1,1,2,3)$, among the $8 \times 32 = 256$ cross-parity pairs, exactly $4$ attain $n_3 = 4$ with $18$ changed edges; suppressing degree-$2$ vertices yields the $4$-vertex cubic multigraph with two pairs of parallel edges (multiplicities $\{1,1,2,2\}$). The shortest actual $K_4$-subdivision bridge on this cap has $20$ changed edges ($4$ pairs).
- **Lemma C ($Z_2$-flip graph connectivity):** For both boundary orbits, the $Z_2$-flip graph on $\mathrm{adj}_{\mathrm{prev}}(v)$ is connected (component sizes $[4]$ and $[6]$).
- **Lemma D (South-pentagon reduction):** Exactly $30$ of the $60$ admissible $5$-vectors admit a (unique) filling of the south pentagon. Restricting to the $10$ admissible south-pentagon vectors with majority color $1$ (represented by $v^* = (1,1,1,2,3)$), join two such south vectors if there exists a top boundary $u$ and an internal Kempe move inside the $2$-belt south cap ($25$ vertices), preserving that $u$, between fillings inducing the two vectors; the resulting graph on the $10$ south states is connected.

*Step 1 (Cap induction for $L \ge 3$).* Gluing any filling $c_{\mathrm{cap}}$ of $\mathrm{Cap}_L$ with boundary $u$ to a fixed compatible exterior $c_{\mathrm{ext}}$ yields a closed $n$-vertex graph, so Theorem 3.1(1) forces $N_+^{\mathrm{cap}}(c_{\mathrm{cap}}) + N_+^{\mathrm{ext}}(c_{\mathrm{ext}}) \equiv n/2 \pmod 2$. Thus $N_+^{\mathrm{cap}} \bmod 2$ is fixed by $(L, u)$, leaving at most two residues mod $4$ (differing by $2$); realizing two distinct residues exhausts all admissible internal parities. Induction on $L \ge 3$ (base $L = 3, 4$ by Lemma B; step $L \to L+1$ using Lemma A for fixed middle layer $w$ and Lemma C + $P(L-1)$ for changing $w \to w'$) establishes that $\mathrm{Cap}_L$ has exactly two internal Kempe classes (one per parity) for every $L \ge 3$ and every boundary $v$.

*Step 2 (Global Kempe classes for $k \ge 6$).* Using global $S_3$ to set the south-pentagon majority color to $1$, each edge of the $10$-state connected graph of Lemma D lifts to a global Kempe move by aligning $\mathrm{Cap}_{k-3}$ ($k - 3 \ge 3$) to the witness top boundary $u$ at the required parity and applying $P(k-1)$. Reducing to $v^*$ (unique south-pentagon filling) and applying $P(k-1)$ proves $|\mathcal{K}(C_{10k})| = 2$.

*Step 3 (Exact threshold).* Corollary 3.2 gives $\beta_{\min} = \beta_{\mathrm{conn}} \ge 4$. Extending $(1,1,1,2,3) \to (1,1,1,3,2) \to (1,1,1,2,3)$ to the south pentagon and applying the $18$-edge internal $n_3 = 4$ move of Lemma B inside $\mathrm{Cap}_3$ yields $\beta_{\min}(C_{10k}) = \beta_{\mathrm{conn}}(C_{10k}) = 4$. $\square$

### 5.2 The $6$-fold $(6,0)$ Nanotube Family $C_{12k}$

**Theorem 5.2 (Infinite $6$-fold $(6,0)$ nanotube family $C_{12k}$).** Let $C_{12k}$ ($k \ge 2$) be the $6$-fold $(6,0)$ zigzag nanotube fullerene capped at both ends by polar hexagons surrounded by six pentagons.
1. For every odd $k \ge 3$, $|\mathcal{K}(C_{12k})| = 1$ (unique parity $\pi = 2$) and $\beta_{\min}(C_{12k}) = \beta_{\mathrm{conn}}(C_{12k}) = 0$.
2. For every even $k \ge 2$, $|\mathcal{K}(C_{12k})| = 2$ (one class at each parity $\pi \in \{0, 2\}$) and $\beta_{\min}(C_{12k}) = \beta_{\mathrm{conn}}(C_{12k}) = 4$.

*Proof.* Base cases $k = 2, 3, 4$: $C_{24}$ ($|\mathcal{T}|/6 = 20$, $[16(\pi=2), 4(\pi=0)]$, $\beta_{\mathrm{conn}} = 4$), $C_{36}$ ($152$, $[152(\pi=2)]$, $\beta_{\mathrm{conn}} = 0$), and $C_{48}$ ($1{,}056$, $[992(\pi=0), 64(\pi=2)]$, $\beta_{\mathrm{conn}} = 4$).

*Step 1 (Sector conservation & local signs).* Flow conservation across $6$-edge cuts yields $183$ admissible $6$-vectors in three sectors: $(6,0,0)$ ($3$), $(4,2,0)$ ($90$), and $(2,2,2)$ ($90$). Every single belt $Z_1^{(6)}$ strictly preserves sector ($2$ fillings for each of $3$ pairs in $(6,0,0)$; unique filling for $180$ pairs in $(4,2,0)$ and $804$ pairs in $(2,2,2)$). All $186$ non-balanced belt fillings per orientation have $N_+^{\mathrm{belt}} \equiv 0 \pmod 4$, and all $84$ non-balanced fillings of $\mathrm{Cap}_1^{(6)}$ ($18$ vertices) have $N_+^{\mathrm{cap}} \equiv 3 \pmod 4$, fixing global parity $\pi \equiv 3 + 3 \equiv 2 \pmod 4$ throughout $(6,0,0) \cup (4,2,0)$.

*Step 2 (Connectivity of $(6,0,0) \cup (4,2,0)$).* In Sector $(6,0,0)$, the two polar $6$-cycles and $k - 1$ alternating $12$-cycles between consecutive vertical cuts are independent $(2,3)$-cycles ($2^{k+1}$ colorings for a fixed spoke color, hence $2^k$ modulo $S_3$), so all colorings in Sector $(6,0,0)$ lie in a single Kempe equivalence class. In Sector $(4,2,0)$, $\mathrm{Cap}_1^{(6)}$ and $Z_1^{(6)}$ restrict to the $36$ adjacent-pair vectors; in every such coloring, the two minority-color edges per cut close into a single longitudinal alternating cycle whose swap converts it directly into Sector $(6,0,0)$. Hence all colorings in $(6,0,0) \cup (4,2,0)$ lie in a single Kempe equivalence class of parity $\pi = 2$ for all $k \ge 2$.

*Step 3 (Connectivity of Sector $(2,2,2)$).* Across all five $D_6 \times S_3$-orbits of Sector $(2,2,2)$, `verify_all.py` verifies: single-belt uniqueness; non-emptiness of $\mathrm{Cap}_2^{(6)}$ ($4, 20, 20, 40, 60$ fillings, unique internal parity each); unique internal Kempe class on $\mathrm{Cap}_3^{(6)}$ ($120, 240, 128, 480, 608$ fillings); and $Z_2^{(6)}$-flip connectivity (components $[4], [8], [6], [14], [18]$). Cap induction gives a unique internal Kempe class on $\mathrm{Cap}_L^{(6)}$ for all $L \ge 3$. For $k \ge 5$, joining two of the $36$ south $\mathrm{Cap}_1^{(6)}$ states (modulo $S_3$) whenever there exists a top boundary $u$ and an internal Kempe move inside south $\mathrm{Cap}_2^{(6)}$ preserving $u$ produces a single connected component of size $36$; since $\mathrm{Cap}_{k-3}^{(6)}$ ($k - 3 \ge 2$) is nonempty for every $u$, all colorings in Sector $(2,2,2)$ lie in a single Kempe equivalence class for every $k \ge 2$.

*Step 4 (Period-$2$ inter-sector transitions).*
- **Odd $k \ge 3$:** Repeating the $2$-belt unit $(1,1,2,2,3,3) \to (1,2,2,1,3,3) \to (1,1,2,2,3,3)$ versus constant $(1,1,1,1,3,3)$ ($n_3 = 0$ on all $24$ belt vertices, verified with closed caps for $k = 3, 5, 7$) merges Sector $(2,2,2)$ with $(6,0,0) \cup (4,2,0)$ by a single Kempe move, giving $|\mathcal{K}(C_{12k})| = 1$ and $\beta_{\min} = \beta_{\mathrm{conn}} = 0$.
- **Even $k \ge 2$:** Repeating the $2$-belt unit $(3,1,2,3,1,2) \to (1,3,2,1,3,2) \to (3,1,2,3,1,2)$ versus constant $(3,3,3,3,3,3)$ contributes $4 + 8 = 12 \equiv 0 \pmod 4$ positive vertex signs and $n_3 = 0$ inside the belts, with all $4$ branching vertices on the two polar hexagons (verified with closed caps for $k = 4, 6, 8$). Thus Sector $(2,2,2)$ stays at $\pi = 0 \neq 2$, forcing $|\mathcal{K}(C_{12k})| = 2$ and $\beta_{\min}(C_{12k}) = \beta_{\mathrm{conn}}(C_{12k}) = 4$. $\square$

---

## 6. Fullerene Census and $4$-Edge-Cut Gluings at $\lambda_c = 4$

### 6.1 Summary of the $20 \le n \le 50$ and IPR Fullerene Censuses

Across all $812$ fullerene isomers with $20 \le n \le 50$ (OEIS A007894, House of Graphs catalogue [Coolsaet–D'hondt–Goedgebeur 2023]), exact brute-force enumeration in `fullerene_beta_census.cpp` over $198{,}869{,}382$ relative cross-class comparisons confirms zero opposite-parity transitions with $n_3 \le 2$ and gives:

| $\beta_{\mathrm{conn}}$ | Isomer Count ($20 \le n \le 50$) | Share / Notes |
|---:|---:|---|
| $0$ | $5$ | $0.6\%$ |
| $2$ | $4$ | $0.5\%$ |
| $4$ | $802$ | $98.8\%$ |
| $6$ | $1$ | Unique peak: $C_{28}(T_d)$ |

For all $18$ IPR fullerenes with $60 \le n \le 80$ plus $C_{84}(T_d) = \mathrm{Le}(C_{28}(T_d))$, all $19/19$ isomers exhibit both admissible Vigneron parities—$\{0, 2\}$ when $n \equiv 0 \pmod 4$ and $\{1, 3\}$ when $n \equiv 2 \pmod 4$ (specifically $C_{70}, C_{74}, C_{78}$)—and satisfy $\beta_{\mathrm{conn}} = 4$.

### 6.2 $4$-Edge-Cut Gluings at $\lambda_c = 4$: Compatibility, Counterexamples, and Self-Gluings

**Proposition 6.1 (Admissibility of equal-pair boundary colorings on a single factor).** Let $G_1$ be a simple $3$-edge-connected planar cubic graph and $e = uv \in E(G_1)$. Deleting $u$ and $v$ leaves a planar $4$-boundary gadget with open half-edges $a_1, a_2$ (at $u$) and $b_1, b_2$ (at $v$). Then this gadget always admits a Tait coloring satisfying $c(a_1) = c(a_2)$ and $c(b_1) = c(b_2)$.

*Proof.* Delete $e=uv$. Every nontrivial cut of $G_1$ loses at most one edge and therefore still has size at least two. Suppress the two degree-two vertices $u$ and $v$ of $G_1-e$ in the given plane embedding to obtain the cubic multigraph $G_1^{\parallel}$. Simplicity gives each suppressed vertex two distinct remaining neighbors, so neither new edge is a loop. Every edge of $G_1-e$ lies on a cycle, and these cycles survive suppression, possibly as cycles of length two. Thus $G_1^{\parallel}$ is bridgeless. The Four Color Theorem [5] in Tait's form gives a proper $3$-edge-coloring. Reopening the two new edges gives $c(a_1)=c(a_2)$ and $c(b_1)=c(b_2)$. $\square$

- **Sharpness of $3$-edge-connectivity ($2K_4$ counterexample):** Joining two copies of $K_4 - e$ by $x_1 x_2$ and $y_1 y_2$ gives a simple bridgeless planar cubic graph in which deleting the endpoints of $x_1 x_2$ forces $c(a_1) + c(a_2) + c(y_1 y_2) = 0$, hence $c(a_1) \neq c(a_2)$ in every filling.
- **Type I vs. Type II compatibility:** Equal-pair colorings split into **Type I** ($c(a_1) = c(a_2) = c(b_1) = c(b_2)$) and **Type II** ($c(a_1) = c(a_2) \neq c(b_1) = c(b_2)$). An endpoint-pair-preserving gluing $`(G_1, e_1) \#_4 (G_2, e_2)`$ admits matched-pair colorings whenever the two marked cut edges share a common admissible type—in particular, **for every endpoint-pair-preserving self-gluing $`(G, e) \#_4 (G, e)`$ along corresponding marked edges**.
- **Heterogeneous and different-edge $\lambda_c = 4$ counterexamples:**
  - $`Q_3 \#_4 P_5`$ (pair-preserving along rim edges, $\lambda_c = 4$): the cube $Q_3$ admits only Type I (bipartition balance), while the pentagonal prism $P_5$ admits only Type II (remaining $4$ vertices induce $K_{1,3}$, no perfect matching); the glued $14$-vertex graph has $9$ colorings mod $S_3$ and **zero** matched-pair colorings.
  - $H_{14}$ different-edge self-gluing: in the pair-splitting gluing $H_{14}$ of $Q_3$ and $P_5$, edge $(0,6)$ admits only Type I while $(1,10)$ admits only Type II; pair-preserving gluing of two copies of $H_{14}$ along these different edges has $\lambda_c = 4$, $14$ colorings mod $S_3$, and **zero** matched-pair colorings.

For self-gluings $`(G, e) \#_4 (G, e)`$, reversing $(a_1, a_2, b_1, b_2)$ yields four cyclic planar shifts (two endpoint-pair-preserving and two endpoint-pair-splitting). Table 1 reports the exact values verified in `verify_all.py` using the representative direct-reversal preserving bijection $(b'_2, b'_1, a'_2, a'_1)$ and its one-step left cyclic rotation $(b'_1, a'_2, a'_1, b'_2)$ across $C_{20}$ and all three edge orbits of $C_{28}(T_d)$:

| Self-gluing | Edge orbit & representative boundary bijection | $n$ | $|\mathcal{T}|/6$ | $|\mathcal{K}|$ | $\beta_{\mathrm{conn}}$ |
|---|---|---:|---:|---:|---:|
| $`C_{20} \#_4 C_{20}`$ | Any edge, endpoint-pair-preserving ($\lambda_c = 4$) | $36$ | $96$ | $2$ | $2$ |
| $`C_{20} \#_4 C_{20}`$ | Any edge, endpoint-pair-splitting ($\lambda_c = 4$) | $36$ | $92$ | $45$ | $4$ |
| $`C_{28}(T_d) \#_4 C_{28}(T_d)`$ | Apex-incident $(5,5)$, pair-preserving | $52$ | $1{,}296$ | $3$ | $4$ |
| $`C_{28}(T_d) \#_4 C_{28}(T_d)`$ | Apex-incident $(5,5)$, pair-splitting | $52$ | $972$ | $3$ | $4$ |
| $`C_{28}(T_d) \#_4 C_{28}(T_d)`$ | Hexagon-boundary $(5,6)$, pair-preserving | $52$ | $576$ | $3$ | $4$ |
| $`C_{28}(T_d) \#_4 C_{28}(T_d)`$ | Hexagon-boundary $(5,6)$, pair-splitting | $52$ | $572$ | $3$ | $4$ |
| $`C_{28}(T_d) \#_4 C_{28}(T_d)`$ | Inter-hexagon $(5,5)$, pair-preserving | $52$ | $1{,}216$ | $1$ | $0$ |
| $`C_{28}(T_d) \#_4 C_{28}(T_d)`$ | Inter-hexagon $(5,5)$, pair-splitting | $52$ | $1{,}212$ | $6$ | $4$ |

---

## 7. Conjectures and Reproducibility

**Conjecture 7.1 (Universal fullerene branching bound).** Every fullerene $G$ satisfies $\beta_{\mathrm{conn}}(G) \le 6$. Equality requires tetrahedral pentagon triples in $G$ (as in $C_{28}(T_d)$). Every IPR fullerene satisfies $\beta_{\mathrm{conn}}(G) \le 4$.

**Reproducibility.** The companion script `verify_all.py` (Python 3 standard library only, runtime $\approx 10\text{ s}$, with always-active runtime checks) verifies the finite base graphs ($C_{20}$, $C_{28}(T_d)$, single-triangle insertion on $C_{20}$, $C_{30}$–$C_{50}$, and $C_{24}$–$C_{48}$), all cap/belt counts and exact internal parity-class pairings for Lemmas A–D, the sixfold local sign counts, sector/cap connectivity, and closed periodic witnesses, the $2K_4$, $`Q_3 \#_4 P_5`$, and $H_{14}$ counterexamples, and all representative self-gluings in Table 1. The C++17 census engine `fullerene_beta_census.cpp` independently verifies the self-test suite and processes `planar_code` and plain-text `--adj` catalogues in exact brute-force mode (default) or parity-lower-bound mode (`--use-parity-lower-bound`).

---

## References

1. M. Khovanov and L.-H. Robert, *Foam evaluation and Kronheimer–Mrowka theories*, Adv. Math. **376** (2021), 107433.
2. L. Vigneron, *Remarques sur les réseaux cubiques de classe 3 associés au problème des 4 couleurs*, C. R. Acad. Sci. Paris **223** (1946), 770–772.
3. K. Coolsaet, S. D'hondt, and J. Goedgebeur, *House of Graphs 2.0: A database of interesting graphs and more*, Discrete Appl. Math. **325** (2023), 97–107.
4. s.-m. belcastro and R. Haas, *Counting edge-Kempe-equivalence classes for $3$-edge-colored cubic graphs*, Discrete Math. **325** (2014), 77–84. [DOI](https://doi.org/10.1016/j.disc.2014.02.014).
5. N. Robertson, D. Sanders, P. Seymour, and R. Thomas, *The four-colour theorem*, J. Combin. Theory Ser. B **70** (1997), 2–44. [DOI](https://doi.org/10.1006/jctb.1997.1750).
6. Gemini 4 Neon, GPT 6.2 Astra and Igniz, *Unbounded Branching Complexity of Tait-Coloring Reconfiguration on Toroidal Fullerenes*, AI4MATH companion preprint (2026).
