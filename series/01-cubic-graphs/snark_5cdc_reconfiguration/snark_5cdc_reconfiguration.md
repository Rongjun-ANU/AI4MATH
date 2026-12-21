# Kempe Reconfiguration of 5-Cycle Double Covers on Snarks: Petersen Subdivisions, Exact Truncation Doubling, and Frozen Embeddings

**Gemini 4 Neon, GPT 6.3 Astra and Igniz**

December 12, 2026

## Abstract

A $`5`$-cycle double cover ($`5`$-CDC) of a finite connected simple bridgeless cubic graph $`G`$ is a multiset $`\mathcal{C} = \{E_1,\dots,E_5\}_{\mathrm{multi}}`$ of five even edge sets (padded with empty slots if fewer than five are nonempty) covering every edge of $`G`$ exactly twice. For any color pair $`\{i,j\} \subset \{1,\dots,5\}`$, the symmetric difference $`H_{ij} = E_i \triangle E_j`$ is a $`2`$-regular subgraph, and exchanging $`i \leftrightarrow j`$ on any connected component of $`H_{ij}`$ produces another $`5`$-CDC. Let $`\mathcal{K}_5(G)`$ be the resulting simple Kempe reconfiguration graph on unordered $`5`$-CDCs $`\mathrm{CDC}_5(G)/S_5^{\mathrm{col}}`$ (modulo color permutations only), with component count $`\kappa(G)`$.

We establish three structural theorems and give a computational census of $`15`$ graphs.

1. **Frozen-state characterization.** $`[\mathcal{C}]`$ is an isolated vertex of $`\mathcal{K}_5(G)`$ if and only if $`H_{ij}`$ has at most one connected component for all ten color pairs $`\{i,j\}`$ (realized by all $`8`$ unordered $`5`$-CDCs of $`K_{3,3}`$).

2. **Petersen subdivision theorem.** On the Petersen graph $`P_{10}`$, $`\mathcal{K}_5(P_{10}) \cong S(P_{10}) \sqcup S(P_{10})`$, where $`S(P_{10})`$ is the edge-subdivision of $`P_{10}`$. The two $`25`$-vertex components correspond to the two disjoint six-pentagon $`\mathbb{R}P^2`$ face systems $`\mathcal{P}_A`$ and $`\mathcal{P}_B`$ (swapped by odd automorphisms in $`\mathrm{Aut}(P_{10}) \cong S_5^{\mathrm{aut}}`$), and inside each component the $`10`$ orientable torus states $`(5,5,5,6,9)`$ correspond to vertices of $`P_{10}`$ (degree $`3`$), the $`15`$ non-orientable Klein-bottle states $`(5,5,6,6,8)`$ correspond to edges of $`P_{10}`$ (degree $`2`$), and every nontrivial Kempe switch reverses orientability.

3. **Exact vertex-truncation doubling.** Replacing any vertex $`v`$ of a bridgeless cubic graph $`G`$ with no $`4`$-CDC by a triangle yields $`|\mathrm{CDC}_5(G_v)/S_5^{\mathrm{col}}| = 3\,|\mathrm{CDC}_5(G)/S_5^{\mathrm{col}}|`$ and $`\kappa(G_v) = 2\,\kappa(G)`$, splitting every base component of size $`s`$ into exactly two components of sizes $`s`$ (Type I) and $`2s`$ (Type II). Iterating $`t`$ times from $`P_{10}`$ gives bridgeless cubic graphs of chromatic index $`4`$ with $`\kappa(G_t) = 2^{t+1}`$ and exact component-size multiplicity $`2\binom{t}{r}`$ for size $`25\cdot 2^r`$.

Finally, exact census across Blanuša $`1`$ and $`2`$ and all six non-trivial order-$`20`$ snarks (girth $`5`$, $`\lambda_c \ge 4`$) shows that all four $`25`$-state satellite components of Blanuša $`1`$ are isomorphic to $`S(P_{10})`$, that Flower Snark $`J_5`$ has four Kempe-frozen $`5`$-face embeddings with five faces of length $`12`$ ($`\chi = -5`$), and that $`\kappa`$ can be odd ($`\kappa = 3`$ on one order-$`20`$ snark).

## 1. Introduction

The cycle double cover theorem, formerly the Szekeres–Seymour conjecture, gives a family of circuits covering every edge of a bridgeless graph twice. For the historical formulation see Jaeger [9]. The stronger question of Celmins [3] and Preissmann [11] asks whether these circuits can always be chosen and grouped into five even subgraphs. Oum [10, Section 9.2, Theorems 18–19 and Conjecture 20] distinguishes the eight-cover bound from this open problem. For a loopless bridgeless cubic graph the existence of a $`3`$-CDC, the existence of a $`4`$-CDC and proper $`3`$-edge-colorability are equivalent. We use **snark** for a connected simple cubic graph of girth at least five, cyclic edge-connectivity at least four and chromatic index four [2]. If a snark admits a $`5`$-CDC, five is therefore the minimum number of even subgraphs.

Symmetric differences of two color classes in a $`5`$-CDC were used by Hoffmann-Ostenhof [7] to study prescribed cycle supports, while reconfiguration of nowhere-zero flows via single-circuit shifts has been studied by Esperet et al. [6] and Cranston et al. [4]. Encoding each edge label $`\{i,j\} \subset \{1,\dots,5\}`$ as $`e_i + e_j`$ in the even-weight subspace of $`\mathbb{F}_2^5`$ places $`5`$-CDCs inside nowhere-zero $`\mathbb{F}_2^5`$-flows, with our Kempe move restricting both edge values and circuit increments to Hamming weight $`2`$ and quotienting by coordinate permutations $`S_5^{\mathrm{col}}`$. Adding $`e_i + e_j`$ preserves weight $`2`$ precisely on edges carrying exactly one of $`i,j`$, and cubicity forces any eligible circuit to be a full connected component of $`H_{ij}`$. Consequently, unrestricted flow-reconfiguration connectivity does not settle $`5`$-CDC Kempe connectivity.

For the Petersen graph $`P_{10}`$, Deza and Dutour Sikirić [5] listed the three surface face-length signatures (projective plane, torus, Klein bottle). Hušek and Šámal [8] reported the ratio $`3.25`$, giving $`3.25\cdot 2^4=52`$ uncolored circuit double covers of $`P_{10}`$. They also showed that triangle expansion doubles uncolored circuit double covers. In the setting of proper edge-colorings, belcastro and Haas [1] showed that triangle contraction preserves Kempe graphs of $`3`$-edge-colorings. Here we study the $`S_5^{\mathrm{col}}`$-quotient Kempe graph $`\mathcal{K}_5(G)`$, uncovering the exact Petersen subdivision structure $`\mathcal{K}_5(P_{10}) \cong S(P_{10}) \sqcup S(P_{10})`$, proving an exact component-doubling theorem under vertex truncation, and computing the component sizes for all six non-trivial snarks of order $`20`$ (complementing the order-$`36`$ orientable existence census of Brinkmann et al. [2]).

## 2. The 5-CDC Kempe Reconfiguration Graph

Let $`G=(V,E)`$ be a finite connected simple bridgeless cubic graph. An **ordered $`5`$-CDC** $`\mathcal{C} = (E_1,\dots,E_5)`$ assigns each edge $`e \in E`$ an unordered color pair $`\ell(e) \in \binom{\{1,2,3,4,5\}}{2}`$ such that each $`E_i := \{e \in E : i \in \ell(e)\}`$ is an even edge set (possibly empty). At every vertex $`v`$ of degree $`3`$, the sum of degrees across the five colors is $`6`$ and each color has even degree ($`0`$ or $`2`$). Hence exactly three distinct colors $`\{a,b,c\}`$ appear at $`v`$, and the three incident edges carry the local triangle $`\{a,b\}, \{b,c\}, \{c,a\}`$. An **unordered $`5`$-CDC** $`[\mathcal{C}] \in \mathrm{CDC}_5(G)/S_5^{\mathrm{col}}`$ is the multiset $`\{E_1,\dots,E_5\}_{\mathrm{multi}}`$ (padded with empty sets to size $`5`$), quotienting by color permutations $`S_5^{\mathrm{col}}`$ only. Graph automorphisms $`\mathrm{Aut}(G)`$ still act on $`\mathrm{CDC}_5(G)/S_5^{\mathrm{col}}`$. Throughout, connected components of an even edge set are taken on its edge support (omitting isolated vertices).

Attaching a $`2`$-cell disk along each connected circuit of every nonempty $`E_i`$ produces a cellular embedding of $`G`$ in a closed $`2`$-manifold $`\Sigma(\mathcal{C})`$. At each vertex $`v`$, the three incident faces $`a,b,c`$ glue cyclically $`a{-}b{-}c{-}a`$ into a single $`S^1`$ vertex link, giving Euler characteristic $`\chi(\mathcal{C}) = |V| - |E| + F(\mathcal{C}) = F(\mathcal{C}) - |V|/2`$, where $`F(\mathcal{C})`$ is the total number of circuits across $`E_1,\dots,E_5`$. The surface is connected because $`G`$ is connected. It is orientable exactly when we can direct the facial circuits so that the two faces at each edge traverse it in opposite directions. By the classification of closed surfaces [12, Theorem 4.4.1 and Table 4.1], the orientable genus $`g`$ satisfies $`\chi=2-2g`$ and the non-orientable genus $`k`$ satisfies $`\chi=2-k`$.

### Theorem 2.1 (Well-Definedness and Frozen-State Characterization)

Let $`\mathcal{C} = (E_1,\dots,E_5)`$ be an ordered $`5`$-CDC of a cubic graph $`G`$.

**(a)** For every pair $`\{i,j\} \subset \{1,\dots,5\}`$, the symmetric difference $`H_{ij} := E_i \triangle E_j`$ is a $`2`$-regular edge subgraph (a disjoint union of circuits). Replacing $`i \leftrightarrow j`$ on all edges of any connected component $`C`$ of $`H_{ij}`$ produces a valid $`5`$-CDC $`\mathcal{C}'`$, and this operation is equivariant under $`S_5^{\mathrm{col}}`$.

**(b)** Let $`\mathcal{K}_5(G)`$ be the simple graph on $`\mathrm{CDC}_5(G)/S_5^{\mathrm{col}}`$ in which two distinct classes are adjacent if they differ by a single Kempe swap as in (a). A class $`[\mathcal{C}]`$ is **Kempe-frozen** (an isolated vertex of $`\mathcal{K}_5(G)`$) if and only if $`H_{ij}`$ has at most one connected component for all ten pairs $`\{i,j\} \in \binom{\{1,\dots,5\}}{2}`$.

**Proof.**

**(a)** Take a vertex $`v`$ with local color triple $`\{a,b,c\}`$. If $`\{i,j\}\cap\{a,b,c\}=\emptyset`$, then $`\deg_{H_{ij}}(v)=0`$. If $`|\{i,j\}\cap\{a,b,c\}|=1`$ (say $`i=a`$), then $`\{i,b\},\{i,c\} \in H_{ij}`$ so $`\deg_{H_{ij}}(v)=2`$. If $`\{i,j\}\subset\{a,b,c\}`$ (say $`i=a,j=b`$), then $`\{i,c\},\{j,c\} \in H_{ij}`$ while $`\{i,j\} \notin H_{ij}`$, so again $`\deg_{H_{ij}}(v)=2`$. Swapping $`i \leftrightarrow j`$ on a single circuit $`C`$ of $`H_{ij}`$ maps $`\{i,b\},\{i,c\},\{b,c\} \mapsto \{j,b\},\{j,c\},\{b,c\}`$ at $`1`$-color vertices and $`\{i,c\},\{j,c\},\{i,j\} \mapsto \{j,c\},\{i,c\},\{i,j\}`$ at $`2`$-color vertices, preserving the local triangle condition everywhere. Relabeling the colors carries this swap to the swap on the same circuit for the relabeled pair.

**(b)** Let $`C`$ be a nonempty connected component of $`H_{ij}`$. The swap leaves $`[\mathcal{C}]`$ unchanged if and only if $`\{E_i \triangle C, E_j \triangle C, E_k, E_\ell, E_m\}_{\mathrm{multi}} = \{E_i, E_j, E_k, E_\ell, E_m\}_{\mathrm{multi}}`$. Canceling the three unchanged entries with multiplicities yields

$$
\{E_i \triangle C, E_j \triangle C\}_{\mathrm{multi}} = \{E_i, E_j\}_{\mathrm{multi}}.
$$

Because $`C \ne \emptyset`$, we have $`E_i \triangle C \ne E_i`$ and $`E_j \triangle C \ne E_j`$, so this equality holds if and only if $`E_i \triangle C = E_j`$, i.e. $`C = E_i \triangle E_j = H_{ij}`$ (a global color transposition $`(i \leftrightarrow j) \in S_5^{\mathrm{col}}`$). Thus $`[\mathcal{C}]`$ has no distinct Kempe neighbor if and only if every $`H_{ij}`$ has at most one connected component. ∎

### Remark 2.2 (Empty Color Slots)

Allowing empty slots is natural for $`3`$-edge-colorable baselines. For example, on $`K_{3,3}`$ two of the eight frozen states have two empty slots, and on the cube $`Q_3`$ taking $`E_1, E_2`$ to be opposite $`4`$-cycles, $`E_3, E_4`$ to combine all four vertical edges with alternate $`4`$-cycle edges, and $`E_5 = \emptyset`$ gives $`E_1 \triangle C = E_5`$ for $`C = E_1 \subset H_{12}`$ while still changing $`[\mathcal{C}]`$ (verified as a regression test in `verify_snark_5cdc.py`, Group 1). Multiset cancellation in Theorem 2.1(b) handles empty slots uniformly.

## 3. The Petersen Subdivision Theorem

The Petersen graph $`P_{10} = \mathrm{KG}(5,2)`$ has $`\mathrm{Aut}(P_{10}) \cong S_5^{\mathrm{aut}}`$ and $`12`$ pentagons ($`5`$-cycles), which partition into two disjoint sets $`\mathcal{P}_A`$ and $`\mathcal{P}_B`$ of six pentagonal faces on the fixed graph $`P_{10}`$, each forming a cellular embedding of $`P_{10}`$ in $`\mathbb{R}P^2`$ ($`\chi = 10 - 15 + 6 = 1`$). Every pair of distinct pentagons in $`\mathcal{P}_A`$ (resp. $`\mathcal{P}_B`$) shares exactly one edge, and every odd automorphism in $`S_5^{\mathrm{aut}} \setminus A_5^{\mathrm{aut}}`$ exchanges $`\mathcal{P}_A \leftrightarrow \mathcal{P}_B`$. Note that $`P_{10}`$ has $`52`$ uncolored circuit double covers [8]. These comprise the two six-pentagon $`\mathbb{R}P^2`$ systems (whose six faces intersect pairwise and therefore cannot be grouped into five colors) plus $`50`$ five-face systems, each uniquely yielding an unordered $`5`$-CDC with five nonempty distinct color supports (hence $`50 \cdot 5! = 6{,}000`$ ordered $`5`$-CDCs by freeness of $`S_5^{\mathrm{col}}`$).

Let $`S(P_{10})`$ denote the $`25`$-vertex, $`30`$-edge bipartite graph obtained by subdividing every edge of $`P_{10}`$ once.

### Theorem 3.1 (Petersen Subdivision Theorem)

On the fixed Petersen graph $`P_{10}`$, the Kempe reconfiguration graph $`\mathcal{K}_5(P_{10})`$ has $`50`$ vertices and $`60`$ simple edges and decomposes as

$$
\mathcal{K}_5(P_{10}) \cong S(P_{10}) \sqcup S(P_{10}).
$$

Specifically, its two isomorphic $`25`$-vertex components correspond to $`\mathcal{P}_A`$ and $`\mathcal{P}_B`$ (preserved by $`A_5^{\mathrm{aut}}`$ and exchanged by $`S_5^{\mathrm{aut}} \setminus A_5^{\mathrm{aut}}`$). Each component has the following structure.

- The $`10`$ orientable torus states (signature $`(5,5,5,6,9)`$, $`\chi=0`$, all three pentagons in $`\mathcal{P}_A`$ resp. $`\mathcal{P}_B`$) map bijectively to the $`10`$ vertices of $`P_{10}`$ via the unique vertex missed by the $`9`$-cycle, each having Kempe degree $`3`$.

- The $`15`$ non-orientable Klein-bottle states (signature $`(5,5,6,6,8)`$, $`\chi=0`$, both pentagons in $`\mathcal{P}_A`$ resp. $`\mathcal{P}_B`$) map bijectively to the $`15`$ edges of $`P_{10}`$ via the unique edge shared by the two pentagons, each having Kempe degree $`2`$.

- Every edge of $`\mathcal{K}_5(P_{10})`$ joins a torus state $`v`$ to a Klein-bottle state $`e`$ with $`v \in e`$. In particular, every nontrivial Kempe switch on $`P_{10}`$ reverses orientability.

**Proof.**

Exhaustive state-by-state enumeration (computer-assisted, independently certified via circuit exact cover in `verify_snark_5cdc.py`, Group 2) establishes that every one of the $`50`$ unordered $`5`$-CDCs of $`P_{10}`$ has five nonempty single-circuit colors ($`F=5, \chi=0`$) with joint face-signature, orientability, and face-system distribution

$$
\begin{aligned}
((5,5,5,6,9), \text{orientable}, 3 \text{ in } \mathcal{P}_A) \times 10 \\
((5,5,6,6,8), \text{non-orientable}, 2 \text{ in } \mathcal{P}_A) \times 15
\end{aligned}
$$

and the identical $`10 + 15`$ distribution for $`\mathcal{P}_B`$ (never mixing $`\mathcal{P}_A`$ and $`\mathcal{P}_B`$).

To see analytically why no Kempe swap can cross between $`\mathcal{P}_A`$ and $`\mathcal{P}_B`$, consider a swap on a component $`C`$ of $`H_{ij}`$ applied to a state in the $`\mathcal{P}_A`$ basin.

- **Case 1.** Some pentagon color $`k`$ satisfies $`k \notin \{i,j\}`$. Then $`E_k \in \mathcal{P}_A`$ is unchanged, so the new state retains $`E_k \in \mathcal{P}_A`$ and remains in the $`\mathcal{P}_A`$ basin.

- **Case 2.** All pentagon colors lie in $`\{i,j\}`$. Since every $`5`$-CDC of $`P_{10}`$ has at least two pentagons, the state has signature $`(5,5,6,6,8)`$ with $`E_i, E_j \in \mathcal{P}_A`$. Any two distinct pentagons in $`\mathcal{P}_A`$ share one edge, so $`|E_i \triangle E_j| = 5 + 5 - 2 = 8`$. Because $`P_{10}`$ has girth $`5`$, an $`8`$-edge $`2`$-regular subgraph cannot split into two cycles, so $`H_{ij}`$ is a single $`8`$-cycle and the swap is a global transposition leaving $`[\mathcal{C}]`$ unchanged.

Group 2 of `verify_snark_5cdc.py` checks all $`50`$ adjacency lists, $`25`$ in each component. The missed vertex and the shared edge give bijections onto $`V(P_{10})`$ and $`E(P_{10})`$ under which adjacency is precisely incidence. This gives $`30`$ edges per component and proves the orientation claim. The four-element independent sets of $`\mathrm{KG}(5,2)`$ are exactly the five stars of pairs containing a common element. Indeed, three pairwise intersecting pairs without a common element form a triangle and admit no fourth pair. Permuting the stars determines the action on their pairwise intersections, hence on every vertex. Conversely every permutation of the five elements acts. Each of the ten transpositions exchanges the two pentagon systems and their components, as checked on the face lists. Composition gives the claimed parity action. ∎

## 4. Exact Vertex-Truncation Doubling Theorem

For a cubic graph $`G`$ and vertex $`v \in V(G)`$ with incident edges $`e_1,e_2,e_3`$, let $`G_v := \mathrm{Trunc}_v(G)`$ be the cubic graph obtained by replacing $`v`$ by a triangle $`T = (v_1,v_2,v_3)`$ with internal edges $`v_1v_2, v_2v_3, v_3v_1`$.

```text
                I                                  II
              {a,b}                              {a,b}
                |                                  |
                v1                                 v1
               /  \                               /  \
        {c,a} /    \ {b,c}                 {d,b} /    \ {d,a}
             /      \                           /      \
{b,c} ---- v2 ------- v3 ---- {c,a}   {b,c} -- v2 ------- v3 -- {c,a}
              {a,b}                              {d,c}
```

- **Type I** (non-facial, 3 colors) gives 1 lift per unordered 5-CDC of $`G`$.
- **Type II** (facial 3-cycle, 4 colors) gives 2 adjacent lifts with $`d \in \{1,\dots,5\}\setminus\{a,b,c\}`$.

**Figure 1.** The three labeled lifts of the boundary pairs $`\{a,b\},\{b,c\},\{c,a\}`$ across $`T=(v_1,v_2,v_3)`$ form two types that no Kempe path connects. The two Type II lifts (for the two choices of $`d \notin \{a,b,c\}`$) are adjacent via the triangle switch in $`H_{de}`$.

### Theorem 4.1 (Exact Vertex-Truncation Doubling)

Let $`G`$ be a finite connected simple bridgeless cubic graph with no $`4`$-CDC (equivalently, chromatic index $`4`$), and let $`G_v = \mathrm{Trunc}_v(G)`$. Write $`N(G) := |\mathrm{CDC}_5(G)/S_5^{\mathrm{col}}|`$. The following statements hold.

**(a)** $`N(G_v) = 3\,N(G)`$, partitioning into Type I ($`T`$ uses only the $`3`$ boundary colors, size $`N(G)`$) and Type II ($`T`$ is a facial $`3`$-cycle of a $`4`$-th color $`d`$, size $`2\,N(G)`$).

**(b)** Type I and Type II are strictly Kempe-disconnected in $`\mathcal{K}_5(G_v)`$.

**(c)** Every connected component of $`\mathcal{K}_5(G)`$ of size $`s`$ lifts to **exactly two** connected components of $`\mathcal{K}_5(G_v)`$. There is one Type I component isomorphic to the base component (size $`s`$) and one Type II component (size $`2s`$). In particular,

$$
\kappa(G_v) = 2\,\kappa(G).
$$

**Proof.**

First contract $`T`$ in any ordered cover of $`G_v`$. Each color meets the three external edges an even number of times, since its degree sum on $`T`$ is even and each internal edge contributes twice. Each color therefore occurs zero or twice on the cut. The six incidences give the local triangle of three pairs at $`v`$, so the contraction is a cover of $`G`$. In particular, if $`G`$ has no $`5`$-CDC, both state spaces are empty. Otherwise fix a labeled cover of $`G`$ with boundary pairs $`ab,bc,ca`$ on $`e_1,e_2,e_3`$ and remaining colors $`d,e`$.

1. **Local exhaustion.** By even cut parity across $`\{e_1,e_2,e_3\}`$, every lift retains the boundary triple $`ab,bc,ca`$. Writing $`x,y,z`$ for the weight-$`2`$ color masks on $`v_1v_2, v_2v_3, v_3v_1`$, vertex parity gives $`x \oplus z = ab`$, $`x \oplus y = bc`$, $`y \oplus z = ca`$. Because $`|x|=|y|=|z|=2`$, the mask $`x`$ must meet each of $`ab`$ and $`bc`$ in exactly one color. If $`b \notin x`$, then $`x = ac`$, forcing $`(x,y,z) = (ac, ab, bc)`$ (Type I). If $`b \in x`$, then $`x = bd'`$ for $`d' \in \{d,e\}`$, forcing $`(x,y,z) = (bd', cd', ad')`$ (the two Type II lifts, where $`T`$ is a face of color $`d'`$).

2. **Free $`S_5^{\mathrm{col}}`$-action.** Because $`G`$ has no $`4`$-CDC, every color support $`E_i`$ is nonempty. Two nonempty supports cannot coincide. On any edge $`e \in E_i \cap E_j`$ incident to a vertex $`w`$, the local triangle $`\{i,j\},\{j,c\},\{c,i\}`$ puts the other two edges at $`w`$ in $`E_i \triangle E_j \ne \emptyset`$. Thus $`S_5^{\mathrm{col}}`$ acts freely on ordered $`5`$-CDCs of $`G`$, and by equivariance of contraction $`T \mapsto v`$, also on $`G_v`$. Each unordered base state therefore has exactly $`1`$ Type I lift and $`2`$ distinct Type II lifts, giving $`N(G_v) = 3N(G)`$.

3. **Lifting and projection of boundary-crossing switches.** Any $`H_{ij}`$-circuit avoiding $`v`$ lifts unchanged. If a base $`H_{ij}`$-circuit passes through $`v`$, it uses two boundary edges. Inside $`T`$, the active internal edges have odd degree at the two active triangle vertices and even degree at the third, so they necessarily form a single path (either the direct edge or the complementary $`2`$-edge path). Thus every base circuit through $`v`$ lifts to a single circuit in either type, every upstairs circuit meeting the boundary projects to a single base circuit, and such switches commute with contraction. In Type I, switching any boundary-crossing component applies the same transposition to both boundary and internal edges, preserving Type I. By reversibility, Type I and Type II are Kempe-disconnected.

4. **Triangle switch in $`H_{de}`$.** When no boundary edge lies in $`H_{ij}`$, we have $`\{i,j\} = \{d,e\}`$. Type I has no internal edges in $`H_{de}`$. In Type II, the triangle $`T`$ itself is an isolated $`3`$-cycle component of $`H_{de}`$, and switching $`d \leftrightarrow e`$ on $`T`$ exchanges the two Type II lifts in the same fibre over the base state. Any other component of $`H_{de}`$ avoids $`T`$ and projects unchanged.

5. **Exact component doubling.** By steps 3–4, $`\mathcal{K}_5^{\mathrm{I}}(G_v) \cong \mathcal{K}_5(G)`$. In $`\mathcal{K}_5^{\mathrm{II}}(G_v)`$, contraction prevents edges between distinct base components, every base edge lifts from both points of its $`2`$-element fibre, and each fibre is internally connected by the triangle switch. Hence lifting any base path and applying at most one triangle switch at the endpoint connects every pair of Type II lifts over the same base component. Thus each base component of size $`s`$ yields exactly one Type I component of size $`s`$ and one Type II component of size $`2s`$, giving $`\kappa(G_v) = 2\kappa(G)`$. ∎

### Corollary 4.2 (Exponential Fragmentation Among Chromatic-Index-4 Cubic Graphs)

Performing $`t \ge 0`$ successive vertex truncations starting from $`P_{10}`$ produces a $`(10+2t)`$-vertex connected simple bridgeless cubic graph $`G_t`$ of chromatic index $`4`$ (with no $`4`$-CDC, and with cyclic edge-connectivity $`\lambda_c(G_t) = 3`$ for all $`t \ge 1`$) satisfying

$$
N(G_t) = 50 \cdot 3^t, \qquad \kappa(G_t) = 2^{t+1},
$$

whose component sizes are $`25 \cdot 2^r`$ with exact multiplicity $`2\binom{t}{r}`$ for $`0 \le r \le t`$.

**Proof.**

Every truncation preserves simplicity and cubicity and adds two vertices. The Petersen enumeration excludes a cover with an empty slot, and contraction would take a $`4`$-CDC upstairs to a $`4`$-CDC downstairs. A proper $`3`$-edge-coloring would give such a cover by taking the three unions of two color classes and one empty slot. For the upper bound, order the two-subsets of $`\{0,\ldots,4\}`$ lexicographically, then order the edges of $`\mathrm{KG}(5,2)`$ by their increasing endpoint pairs. The colors $`(0,1,2,0,1,3,0,2,3,2,3,1,1,2,3)`$ are distinct at every vertex. Give each new triangle edge the color of the external edge opposite it. This extends a proper four-coloring at every step.

Every $`G_t`$ is $`3`$-edge-connected. Checking the $`2^{10}`$ binary vertex assignments of $`P_{10}`$ gives at least three crossing edges for every nonconstant assignment. Assume the bound for $`G`$. A cut of size at most two in $`G_v`$ leaving the triangle intact contracts to such a cut of $`G`$. A cut splitting it already uses two triangle edges, so no other edge crosses. Place $`v`$ on the side of the first triangle vertex and retain the exterior assignment. Only the other two edges at $`v`$ can now cross in $`G`$, so the assignment is constant. Since the three external edges were uncut, the whole triangle was on that same side, a contradiction.

For $`t\ge1`$, take any cover just before the last truncation. Such covers exist by Theorems 3.1 and 4.1. A color absent at the chosen vertex has nonempty support because there is no $`4`$-CDC. A circuit of this support survives outside the triangle. The three external edges thus separate two cycles, so $`\lambda_c(G_t)=3`$. These graphs fall outside our snark class. Starting with two components of size $`25`$, each step replaces a component of size $`s`$ by components of sizes $`s`$ and $`2s`$. Choosing the $`r`$ steps that double the size gives the multiplicities. The two totals follow by multiplication. ∎

**Formal verification.** The Lean development proves Theorems 2.1, 3.1, 4.1 and Corollary 4.2 using incidence and circuit data. Two even supports on the Petersen graph coincide if they agree on edges $`0,1,3,4,6,7`$ in the order above. Normalizing the first vertex fixes the first two bits. Four colors therefore give $`16^4`$ trials, and parity determines the fifth. The kernel checks completeness, adjacency in both directions and all $`32`$ choices of face reversals. Two balanced directions of a circuit differ on an even subset, hence on none or all of its edges. This proves that the reversal test is exhaustive. We use the classification of closed surfaces to name the surfaces from Euler characteristic and coherent orientability.

Lean also verifies every row of Table 1, the frozen $`J_5`$ orbit and the four Blanuša $`1`$ isomorphisms. For each graph, normalizing one star leaves at most six choices at each free step. The search gives an upper bound on the number of states. A list of that many valid, pairwise inequivalent representatives attains the bound.

To recover adjacency, group states by the multiset of three supports left unchanged by a switch. Each triple occurs in at most four states in this census. This bound suffices for the converse. After aligning the triple, two distinct states differ by exchanging the remaining two colors on an even subset $`X`$ of their symmetric difference. Exchanging on the complementary subset $`Y`$ gives the same class. Both subsets are nonempty since an empty exchange fixes the state. If neither subset were a single circuit, choose proper nonempty circuits $`P\subsetneq X`$ and $`Q\subsetneq Y`$. Exchanges on $`\emptyset`$, $`X`$, $`P`$, $`Q`$ and $`P\cup Q`$ give five distinct classes by multiset cancellation, since no two choices are complementary. Thus each pair of distinct states sharing a triple is adjacent. Lean checks that each group lies in one reported component and that each state except one root per component has a neighbor of smaller rank in that component.

## 5. Exact 15-Graph Census Including All Six Order-20 Snarks

We computed the full table twice, using different search spaces. The C++17 program `snark_5cdc_reconfig.cpp` labels edges by color pairs. A breadth-first ordering starts with the three edges at vertex zero. Their local triangle is unique up to a color permutation. We fix these three labels, extend subject to vertex parity, and sort the five support masks at each leaf. The masks allow up to $`64`$ edges. The program guards its signed state indices, and memory limits the feasible order.

The Python program `verify_snark_5cdc.py` lists simple circuits. A corner is a pair of incident edges at a vertex. In a cover, each corner occurs once by the local triangle rule. Conversely, covering each corner once covers every edge twice since each incident edge belongs to two corners at each endpoint. We partition each such circuit family into at most five groups of vertex-disjoint circuits. Ordering groups by first appearance counts every unordered grouping once. The components of each support recover its circuits. Both programs construct all neighbors, discard loops, merge repeated edges and compare full component lists on all $`15`$ graphs.

Python also checks all cuts, the two truncation projections, the Petersen incidence and parity actions, the four Blanuša subdivision isomorphisms and the orbit of the frozen flower states. For each of the eight larger graphs it enumerates perfect matchings. A proper $`3`$-edge-coloring supplies a matching with an even-cycle complement, and alternating the other two colors on such a complement gives the converse. In the order B1, B2, $`J_5`$, $`S_{20,1},\ldots,S_{20,5}`$ the matching counts are $`(20,19,32,27,26,26,28,27)`$. None leaves only even cycles. We also check girth and pairwise non-isomorphism at each order.

In our standard labeling, Blanuša $`1`$ ($`|\mathrm{Aut}|=8`$) and Blanuša $`2`$ ($`|\mathrm{Aut}|=4`$) are the two Petersen dot products, and the five order-$`20`$ snarks $`S_{20,1}`$–$`S_{20,5}`$ are obtained by subdividing two edges of Blanuša $`1`$ or $`2`$ and joining the two new vertices. We obtain $`S_{20,1}`$ from B1 on $`(1,2),(0,12)`$, $`S_{20,2}`$ from B1 on $`(0,12),(1,13)`$, $`S_{20,3}`$ from B2 on $`(1,2),(0,12)`$, $`S_{20,4}`$ from B2 on $`(0,5),(1,13)`$, and $`S_{20,5}`$ from B2 on $`(1,6),(0,12)`$. Lean verifies that these five graphs and the flower snark $`J_5`$ are pairwise non-isomorphic snarks of girth $`5`$ with $`\lambda_c \ge 4`$. Brinkmann et al. [2, Table 2] count exactly $`6`$ isomorphism classes of non-trivial order-$`20`$ snarks of girth at least five. Thus our examples exhaust the list.

**Table 1.** Exact unordered $`5`$-CDC Kempe reconfiguration census across cubic baselines, two truncations of $`P_{10}`$ (vertices $`0`$ then $`5`$), Blanuša $`1`$ and $`2`$, and all six non-trivial order-$`20`$ snarks. Exponents denote multiplicities. A dash indicates the absence of a cut separating two cycles.

| Graph $`G`$ | $`\lvert V \rvert`$ | $`\lambda_c`$ | $`N(G)`$ | $`\lvert E(\mathcal{K}_5) \rvert`$ | $`\kappa(G)`$ | Frozen | Component sizes in $`\mathcal{K}_5(G)`$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| $`K_4`$ | $`4`$ | — | $`2`$ | $`0`$ | $`2`$ | $`2`$ | $`[1, 1]`$ |
| $`\mathrm{Prism}_3`$ | $`6`$ | $`3`$ | $`5`$ | $`1`$ | $`4`$ | $`3`$ | $`[2, 1, 1, 1]`$ |
| $`K_{3,3}`$ | $`6`$ | — | $`8`$ | $`0`$ | $`8`$ | $`8`$ | $`[1^8]`$ |
| Cube $`Q_3`$ | $`8`$ | $`4`$ | $`35`$ | $`54`$ | $`1`$ | $`0`$ | $`[35]`$ |
| Petersen $`P_{10}`$ | $`10`$ | $`5`$ | $`50`$ | $`60`$ | $`2`$ | $`0`$ | $`[25, 25]`$ |
| $`\mathrm{Trunc}_0(P_{10}) \cong J_3`$ | $`12`$ | $`3`$ | $`150`$ | $`230`$ | $`4`$ | $`0`$ | $`[50, 50, 25, 25]`$ |
| $`\mathrm{Trunc}_5(\mathrm{Trunc}_0(P_{10}))`$ | $`14`$ | $`3`$ | $`450`$ | $`856`$ | $`8`$ | $`0`$ | $`[100, 100, 50^4, 25, 25]`$ |
| Blanuša $`1`$ ($`\lvert \mathrm{Aut} \rvert=8`$) | $`18`$ | $`4`$ | $`9{,}476`$ | $`18{,}654`$ | $`6`$ | $`0`$ | $`[4688, 4688, 25^4]`$ |
| Blanuša $`2`$ ($`\lvert \mathrm{Aut} \rvert=4`$) | $`18`$ | $`4`$ | $`9{,}314`$ | $`21{,}689`$ | $`4`$ | $`0`$ | $`[5346, 3964, 2, 2]`$ |
| Flower $`J_5`$ ($`\lvert \mathrm{Aut} \rvert=20`$) | $`20`$ | $`5`$ | $`44{,}184`$ | $`112{,}920`$ | $`6`$ | $`4`$ | $`[22090, 22090, 1^4]`$ |
| $`S_{20,1}`$ (B1: $`1{-}2,\,0{-}12`$) | $`20`$ | $`4`$ | $`35{,}478`$ | $`89{,}765`$ | $`10`$ | $`0`$ | $`[17651, 17625, 34, 29^4, 25, 25, 2]`$ |
| $`S_{20,2}`$ (B1: $`0{-}12,\,1{-}13`$) | $`20`$ | $`4`$ | $`36{,}308`$ | $`103{,}492`$ | $`10`$ | $`0`$ | $`[18004, 18004, 50^4, 25^4]`$ |
| $`S_{20,3}`$ (B2: $`1{-}2,\,0{-}12`$) | $`20`$ | $`4`$ | $`33{,}432`$ | $`83{,}124`$ | $`52`$ | $`0`$ | $`[15950, 15950, 50^8, 29^{32}, 25^8, 2^2]`$ |
| $`S_{20,4}`$ (B2: $`0{-}5,\,1{-}13`$) | $`20`$ | $`4`$ | $`35{,}500`$ | $`94{,}326`$ | $`4`$ | $`0`$ | $`[19657, 15839, 2, 2]`$ |
| $`S_{20,5}`$ (B2: $`1{-}6,\,0{-}12`$) | $`20`$ | $`4`$ | $`36{,}778`$ | $`115{,}589`$ | $`3`$ | $`0`$ | $`[20300, 16476, 2]`$ |

Table 1 highlights three phenomena.

1. **Petersen subdivision satellites on Blanuša $`1`$.** Both $`18`$-vertex Blanuša snarks have girth $`5`$ and $`\lambda_c=4`$, yet Blanuša $`1`$ ($`|\mathrm{Aut}|=8`$) splits into $`[4688,4688,25,25,25,25]`$ whereas Blanuša $`2`$ ($`|\mathrm{Aut}|=4`$) breaks giant-basin symmetry ($`[5346,3964,2,2]`$). Remarkably, suppressing the $`15`$ degree-$`2`$ vertices in each of the four $`25`$-state components of Blanuša $`1`$ yields a simple graph isomorphic to $`P_{10}`$ (`verify_snark_5cdc.py`, Group 4). Hence all four satellites are exact copies of $`S(P_{10})`$.

2. **Four frozen $`12`$-cycle embeddings on Flower Snark $`J_5`$.** On the fixed graph $`J_5`$ ($`\lambda_c = 5`$), $`\mathcal{K}_5(J_5)`$ splits into two giant components $`[22090, 22090]`$ plus four Kempe-frozen states forming a single $`\mathrm{Aut}(J_5)`$-orbit. Each frozen state is a $`5`$-face embedding with five faces of edge-length $`12`$, Euler characteristic $`\chi = 20 - 30 + 5 = -5`$ (non-orientable genus $`7`$), and ten connected symmetric differences $`H_{ij}`$.

3. **Order-$`20`$ snarks and odd $`\kappa`$.** All six order-$`20`$ snarks are Kempe-disconnected with sorted component counts $`(3,4,6,10,10,52)`$. In particular, $`S_{20,5}`$ has $`\kappa = 3`$ with sizes $`[20300, 16476, 2]`$, showing that $`\kappa(G)`$ need not be even on snarks.

## 6. Open Problems

To isolate reconfiguration connectivity from $`5`$-CDC existence (and noting that planar Tait-colorable graphs such as $`K_4`$ and $`\mathrm{Prism}_3`$ can also be Kempe-disconnected), we state our main conjecture conditionally.

### Conjecture 6.1 (Snark Disconnectedness)

Every snark $`G`$ (cyclically $`4`$-edge-connected, girth $`\ge 5`$, chromatic index $`4`$) that admits a $`5`$-CDC satisfies $`\kappa(G) \ge 2`$.

Three open problems follow from these results.

1. **Frozen Flower Snark embeddings.** For odd $`m \ge 5`$, the Flower Snark $`J_m`$ has $`4m`$ vertices and $`6m`$ edges, so the face lengths of any $`5`$-CDC sum to $`12m`$. Five faces of equal edge-length therefore require $`5 \mid m`$ and length $`12m/5`$. The next candidate after $`J_5`$ (length $`12`$) is $`J_{15}`$ (length $`36`$). Does $`J_{15}`$ admit frozen equal-length $`5`$-face embeddings, or do $`J_7, J_9, \dots`$ admit frozen $`5`$-face embeddings of unequal lengths?

2. **Exhaustive order-$`\le 26`$ snark census.** Extend Table 1 across all $`347`$ non-trivial snarks of order $`\le 26`$ with girth $`\ge 5`$ and $`\lambda_c \ge 4`$ [2, Table 2] (or the $`1{,}492`$ weak snarks of girth $`\ge 4`$), and determine whether $`\kappa(G)`$ is unbounded within the cyclically $`4`$-edge-connected class without triangle expansions.

3. **Dot-product origin of $`S(P_{10})`$ satellites.** Give a conceptual proof explaining why the dot product producing Blanuša $`1`$ embeds four exact copies of $`S(P_{10})`$ into $`\mathcal{K}_5(\text{Blanuša 1})`$.

## References

[1] s.m. belcastro and R. Haas, **Edge-Kempe-equivalence graphs of class-1 regular graphs**, Australasian Journal of Combinatorics **69** (2017), 197–214.

[2] G. Brinkmann, J. Goedgebeur, J. Hägglund, and K. Markström, **Generation and properties of snarks**, Journal of Combinatorial Theory, Series B **103** (2013), 468–488 (arXiv:1206.6690).

[3] U. A. Celmins, **On cubic graphs that do not have an edge-3-colouring**, Ph.D. thesis, University of Waterloo, ProQuest LLC, 1985, MR2634187.

[4] D. W. Cranston, J. Li, B. Su, Z. Wang and N. Xu, **Reconfiguration of nowhere-zero flows**, arXiv:2606.24685 (2026).

[5] M. Deza and M. Dutour Sikirić, **Generalized cut and metric polytopes of graphs and simplicial complexes**, arXiv:1706.02516 (2017), p. 9.

[6] L. Esperet, K. Hendrey, A. Lagoutte, M. Marseloo, S. Norin and R. Steiner, **Nowhere-zero flow reconfiguration**, arXiv:2512.17342 (2025), Section 2.2.

[7] A. Hoffmann-Ostenhof, **A note on $`5`$-cycle double covers**, Graphs and Combinatorics **29** (2013), 977–979 (arXiv:1209.0096).

[8] R. Hušek and R. Šámal, **Counting circuit double covers**, arXiv:2303.10615 (2023), Observations 8 and 27.

[9] F. Jaeger, **A survey of the cycle double cover conjecture**, in B. Alspach and C. Godsil (eds.), **Cycles in Graphs**, Annals of Discrete Mathematics **27** (1985), 1–12.

[10] S. Oum, **A proof of the cycle double cover conjecture by OpenAI: An exposition**, arXiv:2607.16356 (2026), Section 9.2.

[11] M. Preissmann, **Sur les colorations des arêtes des graphes cubiques**, Thèse de $`3^{\text{e}}`$ cycle, Université de Grenoble, 1981.

[12] Ž. Virk, **[Introduction to Persistent Homology](https://zalozba.fri.uni-lj.si/virk2022.pdf#page=54)**, University of Ljubljana, 2022, Theorem 4.4.1 and Table 4.1.
