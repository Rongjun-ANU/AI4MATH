# Unbounded Branching Complexity of Tait-Coloring Reconfiguration on Toroidal Fullerenes

Gemini 4 Neon, GPT 6.2 Astra and Igniz

December 3, 2026

[简体中文](toroidal_tait_reconfiguration_CN.md) · [Interactive guide](interactive_guide_toroidal_tait_reconfiguration.html) · [PDF](toroidal_tait_reconfiguration.pdf)

## Abstract

For two Tait colorings of a cubic graph, a branch is a vertex at which all three incident edge colors change. We study the minimum number $\beta$ of branches required to leave the Kempe class of the directional coloring on the all-hexagonal torus $T(a,b)$, where $a>b\ge1$ are coprime and $n=2(a^2+ab+b^2)$ is the number of vertices. A disk construction and an integral period identity from a covering of the torus give

$$
\frac{1}{792}\min\!\left(b^2,\frac{a}{b}\right)
\;\le\;\beta\big(c_{\mathrm{lat}};T(a,b)\big)\;\le\;6b^2.
$$

Along $a=b^3+1$, the escape cost is $\Theta(n^{1/3})$, and the threshold for connecting all colorings is $\Omega(n^{1/3})$. The escape cost also tends to infinity whenever $b\to\infty$ and $a/b$ tends to an irrational limit greater than one. We characterize the pairs admitting a two-branch escape by $a=b+1$. On any closed orientable surface, we identify the relative coloring signature with the change in mod-two intersection of bicolored cycles. A census covers all 104 simple torus parameter triples on at most 26 vertices. A second census gives 35 exact escape costs on $T(a,b)$, including the value ten on both $T(13,2)$ and $T(15,2)$.

## 1. Introduction

Let $G=(V,E)$ be a bridgeless cubic graph. A *Tait coloring* of $G$ is a proper $3$-edge-coloring $c:E \to V_4 \setminus \{0\}$, where $V_4 = \{0,1,2,3\} \cong \mathbb{F}_2^2$ under bitwise addition $\oplus$. The difference $\Delta = c_1 \oplus c_2 : E \to V_4$ between any two Tait colorings is a $V_4$-cycle whose support $\mathrm{supp}(\Delta)$ has only vertices of degree $2$ and $3$. Let $n_3(c_1,c_2)$ denote the number of degree-$3$ branching vertices in $\mathrm{supp}(c_1\oplus c_2)$, which is always even.

Transitions with $n_3=0$ are disjoint unions of Kempe switches along $2$-colored cycles, partitioning the Tait coloring space $\mathcal{T}(G)$ into Kempe equivalence classes. Define the *branching connectivity threshold* $\beta_{\mathrm{conn}}(G)$ as the least even integer $k\ge 0$ such that the reconfiguration graph on $\mathcal{T}(G)$ with edges joining $c_1,c_2$ whenever $n_3(c_1,c_2)\le k$ is connected. When a coloring $c\in\mathcal{T}(G)$ forms an isolated Kempe singleton (a class of size $6$ consisting solely of its $S_3$ color permutations), its minimum escape threshold

$$
\beta(c;G) \;:=\; \min\big\{\, n_3(c,c') : c'\in\mathcal{T}(G) \text{ not Kempe-equivalent to } c \,\big\}
$$

gives a rigorous lower bound $\beta(c;G) \le \beta_{\mathrm{conn}}(G)$.

#### Context and prior work

On the sphere, belcastro and Haas [\[6\]](#ref-6) proved that the Tait colorings of every $2$-edge-connected planar bipartite cubic graph form one Kempe class. Thus $\beta_{\mathrm{conn}}(G)=0$ for these graphs, including planar $(4,6)$-fullerenes. Esperet et al. [\[10, Corollary 4.4\]](#ref-10) give the corresponding statement for nowhere-zero $V_4$-flows. For non-bipartite plane cubic graphs, the companion paper [\[11\]](#ref-11) proves the Vigneron–$\Theta$ parity identity and the truncation formula $\beta_{\mathrm{conn}}(\mathrm{Trunc}\,G)=3\beta_{\mathrm{conn}}(G)$. Truncation gives an infinite family with triangles and $\beta_{\mathrm{conn}}=3|V|/14$. For planar $(5,6)$-fullerenes the companion paper conjectures $\beta_{\mathrm{conn}}\le6$. The graph $C_{28}(T_d)$ attains six in its census of the $812$ isomers from $C_{20}$ to $C_{50}$ and the $18$ isolated-pentagon isomers from $C_{60}$ to $C_{80}$.

On the torus, Kempe nonergodicity for periodic kagome and honeycomb lattices was previously established by Mohar and Salas [\[5\]](#ref-5), Cépas [\[7\]](#ref-7), and Cépas and Akhmetiev [\[8\]](#ref-8) (see also belcastro and Haas [\[6\]](#ref-6) for nonplanar cubic examples). Specifically, Cépas and Akhmetiev [\[8, Section 4.1, eqs. (33)–(36)\]](#ref-8) proved that $(a_x b_y - a_y b_x)\bmod 2$ is conserved by Kempe moves on the periodic honeycomb lattice, where $(a_x,a_y)$ and $(b_x,b_y)$ are the winding vectors of two bicolored loop families, and Cépas [\[7, Section VI, Fig. 7\]](#ref-7) exhibited branched moves on the periodic honeycomb lattice that bridge parity sectors. On general cubic graphs, Ozeki [\[9, Proposition 9\]](#ref-9) recorded the Kempe invariance of the relative coloring signature $\prod_v \mathrm{sgn}(\pi_v)$ (crediting an earlier observation of Ellingham and Goddyn). However, neither Kempe nonergodicity nor the existence of branched moves determines *how many* branching vertices are necessary as the torus grows.

#### Main contributions

The bounds below quantify the cost of leaving the directional coloring on a bipartite, girth-six family of torus graphs.

1. **Surface signature and small torus census.** On any closed orientable surface, the change in $I(c)=\omega([Z_1],[Z_2])$ between two colorings gives their relative signature. We compute the invariant for all $104$ simple torus parameter triples $H(m,k,\mathrm{tw})$ with $6\le n\le26$ (Section [2](#sec-symplectic)).

2. **Freezing and the disk construction.** An alternating-cycle argument proves that $c_{\mathrm{lat}}$ is frozen on $\mathbb{H}$. The hexagonal norm controls the embedding of the radius-$b$ circumcoronene disk and its disjoint returning paths. This gives $\beta(c_{\mathrm{lat}};T(a,b))\le6b^2$ (Section [3](#sec-freezing)).

3. **Rigidity and two-branch escapes.** The Euler characteristic of a regular neighborhood shows that the branch graph of every escape is a connected hexagonal map of the torus. Two branches suffice exactly when $a=b+1$ (Section [4](#sec-rigidity)).

4. **Branching growth.** An $m$-sheeted covering gives the integral period identity $\mathbf{W}\mathbf{A}=m(\mathbf{M}+\mathbf{E})$. We use it to prove the lower bound in the abstract, its sharp order along $a=b^3+1$, and divergence along every irrational limiting slope $a/b\to\rho>1$ with $b\to\infty$ (Section [5](#sec-main)).

<a id="sec-symplectic"></a>

## 2. Toroidal Fullerenes and the Symplectic Kempe Invariant

A *toroidal fullerene* is a $3$-regular cellular map on the torus $T^2$ whose faces are all hexagons (a $(6,3)$-map). Every toroidal $(6,3)$-map is bipartite and arises as a quotient $\mathbb{H}/\Lambda$ of the infinite hexagonal lattice $\mathbb{H}$ by a two-dimensional translation lattice $\Lambda\subset\mathbb{Z}^2$ [\[3\]](#ref-3), [\[4\]](#ref-4). In brick-wall coordinates, the parameter family $H(m,k,\mathrm{tw})$ has $n=2mk$ vertices arranged in $m$ rows of $k$ cells $(A(r,c), B(r,c))$, with edges $A(r,c)\text{--}B(r,c)$ (direction $1$), $B(r,c)\text{--}A(r,(c+1)\bmod k)$ (direction $2$), and $A(r,c)\text{--}B(r+1,c)$ for $r<m-1$ together with the twisted wrap $A(m-1,c)\text{--}B(0,(c+\mathrm{tw})\bmod k)$ (direction $3$).

For any coprime integers $a > b \ge 1$, let $k = a^2 + ab + b^2$. Note that $k$ is *automatically odd*. The *equilateral chiral toroidal fullerene* $T(a,b)$ is the $C_3$-symmetric quotient $\mathbb{H}/\Lambda_{a,b}$ with period matrix (in columns)

$$
\mathbf{W} \;=\; \begin{pmatrix} a & b \\ -b & a+b \end{pmatrix}, \qquad \det\mathbf{W} = a^2+ab+b^2 = k.
$$

Since $\gcd(a,b)=1$, $\mathbb{Z}^2/\Lambda_{a,b} \cong \mathbb{Z}/k\mathbb{Z}$ is cyclic and $T(a,b) \cong H(1,k,\mathrm{tw})$ with $\mathrm{tw} \equiv a b^{-1}\pmod k$ and $n=2k$ vertices. Notice that while general toroidal $(6,3)$-maps can contain $4$-cycles (e.g., $H(1,3,1)=K_{3,3}$), every $T(a,b)$ with $a>b\ge 1$ has girth $6$: in the hexagonal norm $h(x,y):=\max(|x|,|y|,|x-y|)$ introduced in Section [3](#sec-freezing), every nonzero period of $\Lambda_{a,b}$ has $h \ge a+b \ge 3$, whereas a $4$-edge walk in $\mathbb{H}$ can translate an $A$-vertex by at most $2$ in $h$-norm.

<a id="lem-singleton"></a>

**Lemma 2.1 (Automatic Singleton Property)**

For every coprime pair $a > b \ge 1$, the canonical $3$-direction lattice coloring $c_{\mathrm{lat}}$ of $T(a,b)$ is an isolated Kempe singleton of size $6$, and its automorphism group acts transitively on $V(T(a,b))$ while preserving $c_{\mathrm{lat}}$.

*Proof.*

In $H(1,k,\mathrm{tw})$, the three bicolored $2$-factors of $c_{\mathrm{lat}}$ step by $+1$, $-\mathrm{tw}$, and $\mathrm{tw}+1\pmod k$. Since $\mathrm{tw}\equiv ab^{-1}\pmod k$ and $\gcd(a,b)=1$, we have $\gcd(\mathrm{tw},k)=\gcd(a,b^2)=1$ and $\gcd(\mathrm{tw}+1,k)=\gcd(a+b,b^2)=1$. Thus all three bicolored $2$-factors are single Hamiltonian cycles, so every Kempe switch is a global transposition of two colors and the Kempe class of $c_{\mathrm{lat}}$ consists solely of its $6$ color permutations. Cyclic shifts $A(c)\mapsto A(c+s), B(c)\mapsto B(c+s)$ and the involution $A(c)\leftrightarrow B(-c)$ preserve all three edge directions and act transitively on all $2k$ vertices.

$\square$

### 2.1. The Orientable-Surface Symplectic Invariant and Signature Equivalence

Any Tait coloring $c:E\to\{1,2,3\}$ of a finite cubic graph $G$ embedded on a closed orientable surface $\Sigma_g$ defines three bicolored $2$-factors $Z_1=c^{-1}(\{1,3\})$, $Z_2=c^{-1}(\{2,3\})$, and $Z_3=c^{-1}(\{1,2\})$, satisfying $[Z_1]+[Z_2]+[Z_3]=0$ in $H_1(\Sigma_g;\mathbb{F}_2)$. Let $\omega:H_1(\Sigma_g;\mathbb{F}_2)\times H_1(\Sigma_g;\mathbb{F}_2)\to\mathbb{F}_2$ be the mod-$2$ algebraic intersection pairing.

<a id="thm-symplectic"></a>

**Theorem 2.2 (Orientable-Surface Symplectic Parity and Signature Equivalence)**

For any finite cubic graph $G$ embedded on a closed orientable surface $\Sigma_g$ and any Tait coloring $c=(Z_1,Z_2,Z_3)$, the pairing

$$
I(c) \;:=\; \omega([Z_1],[Z_2]) \in \mathbb{F}_2
$$

is symmetric in $\{Z_1,Z_2,Z_3\}$ and invariant under every single-cycle Kempe switch. Moreover, fixing an orientation of $\Sigma_g$ and letting $\epsilon_c(v)\in\{0,1\}$ record whether the three colors around $v$ occur in the positive cyclic order or its reverse, one has

$$
I(c) \;\equiv\; \frac{|V|}{2} + \sum_{v\in V} \epsilon_c(v) \pmod 2,
$$

where $\epsilon_c(v)=0$ for the positive cyclic order $(1,2,3)$ and is $1$ for its reverse. For a second coloring $c'$, let $\pi_v\in S_3$ send $c(e)$ to $c'(e)$ on each incident edge. Then

$$
(-1)^{I(c)+I(c')}=\prod_{v\in V}\mathrm{sgn}(\pi_v).
$$

The product is the relative cubic-graph coloring signature recorded by Ozeki [\[9, Proposition 9\]](#ref-9). On a periodic honeycomb lattice $I(c)$ is the winding determinant modulo two of Cépas and Akhmetiev [\[8, Section 4.1\]](#ref-8).

*Proof.*

Each edge occurs in two of the three factors, so their mod-two homology classes sum to zero. The form $\omega$ is alternating and, over $\mathbb{F}_2$, symmetric. Bilinearity gives the same value on each pair of distinct factors. By relabeling colors it suffices to switch on a component $C$ of $Z_3$. The switch adds $[C]$ to both $[Z_1]$ and $[Z_2]$. The change in $I$ is $\omega([Z_3],[C])+\omega([C],[C])=0$, since the other components of $Z_3$ are disjoint from $C$ and $\omega([C],[C])=0$.

Fix the surface orientation. The relative triangulation theorem for an embedded finite graph gives a triangulation of $\Sigma_g$ with a subdivision of $G$ in its one-skeleton [\[1, Theorems 1.3 and 3.1\]](#ref-1). Take small disjoint vertex disks and a thin rectangular strip along each edge $uv$ of the color-$3$ matching $M_3$ between its endpoint disks. The union of the strip and its two disks is a disk $D_{uv}$. Since the color-$3$ edges form a perfect matching, the disks $D_{uv}$ can be chosen pairwise disjoint. Their boundaries meet the graph at precisely the four outgoing half-edges of colors $1$ and $2$. This construction only uses a neighborhood of $G$ and applies to noncellular embeddings as well.

In a round model of $D_{uv}$, join the two color-$1$ exits by a chord and the two color-$2$ exits by a second chord. For each factor the sum of its old arc and its replacement is a mod-two cycle in $D_{uv}$, hence a boundary there. The resulting representatives $Z'_1,Z'_2$ have the original homology classes, and they are disjoint outside the matching disks. Orient the shared edge from $u$ to $v$ and draw it horizontally. Its outward direction is rightward at $u$ and leftward at $v$. Thus equal cyclic color orders at its ends put the two color-$1$ exits on opposite sides of the strip. The two pairs of exits alternate around $\partial D_{uv}$, so the chords cross transversely once. Reversing the cyclic order at one end puts the color-$1$ exits on the same side and the chords are disjoint. The contribution of $uv$ is therefore $1+\epsilon_c(u)+\epsilon_c(v)$ in $\mathbb{F}_2$.

To identify this count with the homological pairing, triangulate with $Z'_1$ in the one-skeleton and $Z'_2$ in transverse position, missing the vertices. The cochain $`u(e)=\#(e\cap Z'_2)\bmod 2`$ is closed because the arcs of $Z'_2$ in each triangle have an even number of boundary endpoints. Its dual cellular chain represents $[Z'_2]$. Indeed, in each triangle replace the arcs by segments from their boundary hits to the barycenter. The replacement preserves the boundary and the triangle has zero first homology. Sliding the hits to the edge midpoints gives the dual edge with coefficient $u(e)$ at each edge $e$. Thus $u$ represents the Poincaré dual of $[Z'_2]$, and its evaluation on $Z'_1$ is $\omega([Z_1],[Z_2])$ [\[2, Section 3.3\]](#ref-2). Every vertex belongs to one matching edge, giving

$$
I(c)=\sum_{uv\in M_3}\bigl(1+\epsilon_c(u)+\epsilon_c(v)\bigr)
= |V|/2+\sum_{v\in V}\epsilon_c(v)\quad\text{in }\mathbb{F}_2 .
$$

Finally $\mathrm{sgn}(\pi_v)=(-1)^{\epsilon_c(v)+\epsilon_{c'}(v)}$ and the two copies of $|V|/2$ cancel in $I(c)+I(c')$. This proves the relative-sign identity.

$\square$

The census of all $104$ simple torus parameter triples $H(m,k,\mathrm{tw})$ with $6\le n\le26$ gives $49$ triples with $\beta_{\mathrm{conn}}=0$, $53$ with $\beta_{\mathrm{conn}}=2$, and two with $\beta_{\mathrm{conn}}=4$. Both parity sectors occur in $47$ triples. The cut-winding determinant agrees with the vertex-order formula on every labeled coloring in the census (Table [1](#tab-census)). The two triples attaining $\beta_{\mathrm{conn}}=4$ are $T(3,1)=H(1,13,3)$ and its isomorphic presentation $H(1,13,9)$. At cost two, $29$ of their $30$ Kempe classes join into one component and the class of $c_{\mathrm{lat}}$ is isolated. All six Klein-bottle controls have $\beta_{\mathrm{conn}}=2$.

<a id="tab-census"></a>

**Table 1.** Representative instances from the complete census of all $104$ simple toroidal fullerene parameter triples $H(m,k,\mathrm{tw})$ with $6\le n\le 26$ (distribution: $49$ at $\beta_{\mathrm{conn}}=0$, $53$ at $\beta_{\mathrm{conn}}=2$, $2$ at $\beta_{\mathrm{conn}}=4$; isomorphic presentations included) and $6$ Klein bottle controls.

| Graph (parameter triple) | $n$ | $\vert{}\mathcal{T}(G)\vert{}$ | Classes | Sector split ($I=0 \mid I=1$) | $\beta_{\mathrm{conn}}$ |
| --- | --- | --- | --- | --- | --- |
| $H(1,3,1) = K_{3,3}$ | $6$ | $12$ | $2$ | $[6]\mid[6]$ | $2$ |
| $H(2,4,0), H(2,5,0), H(3,4,0)$ | $16,20,24$ | $96,192,408$ | $1$ | Single class in $I=0\mid\emptyset$ | $0$ |
| $H(3,3,0), H(2,6,1), H(3,4,2)$ | $18,24,24$ | $120,456,456$ | $2$ | $[60]\mid[60]$; $[168]\mid[288]$ | $2$ |
| $H(2,5,1)$ | $20$ | $192$ | $2$ | $[180,12]\mid\emptyset$ (intra-$I=0$ split) | $2$ |
| $H(1,7,2)$ (Heawood, $T(2,1)$) | $14$ | $48$ | $8$ | $\emptyset\mid[6^8]$ (all singletons) | $2$ |
| $H(1,11,3)$ | $22$ | $336$ | $13$ | $[264]\mid[6^{12}]$ | $2$ |
| $H(1,13,3) = T(3,1)$ | $26$ | $396$ | $30$ | $[78,78,78]\mid[6^{27}]$ ($c_{\mathrm{lat}}$ isolated) | **4** |
| Klein bottles $K(2,3)$–$K(4,3)$ | $12$–$24$ | $48$–$480$ | $2$–$3$ | Non-orientable controls (all $6$ cases) | $2$ |

<a id="sec-freezing"></a>

## 3. Freezing on $\mathbb{H}$ and the Circumcoronene Disk Upper Bound

<a id="thm-frozen"></a>

**Theorem 3.1 (Freezing of $c_{\mathrm{lat}}$ on $\mathbb{H}$)**

On the infinite hexagonal lattice $\mathbb{H}$ equipped with $c_{\mathrm{lat}}$, no Tait coloring differs from $c_{\mathrm{lat}}$ on a nonempty finite set of edges. Consequently, on any toroidal fullerene $\mathbb{H}/\Lambda$, the support of any nonzero difference $\Delta = c \oplus c_{\mathrm{lat}}$ contains a cycle of nonzero integral winding on $T^2$.

*Proof.*

Each color class $M_d$ of $c_{\mathrm{lat}}$ is a perfect matching using one lattice direction $\mathbf{e}_d$. If another Tait coloring $c$ differs from $c_{\mathrm{lat}}$ on a finite nonempty edge set, then for some color $d$, the symmetric difference $M_d \oplus c^{-1}(d)$ contains a finite alternating cycle $C$. Orient every edge of $C \cap M_d$ from $A$ to $B$ (displacement $+\mathbf{e}_d$) and every edge of $C \setminus M_d$ from $B$ to $A$ (displacement $-\mathbf{e}_{d'}$ with $d'\neq d$). Since $\mathbf{e}_d\cdot(-\mathbf{e}_{d'}) = +\frac{1}{2} > 0$, every two-edge step along $C$ has strictly positive projection onto $\mathbf{e}_d$, so $C$ cannot close in $\mathbb{H}$. On a torus $\mathbb{H}/\Lambda$, the same positive-projection argument forces the lift of $C$ to be non-closed in $\mathbb{H}$, i.e., $C$ has nonzero integral winding on $T^2$.

$\square$

**Remark 3.2**

Theorem [3.1](#thm-frozen) guarantees that $\mathrm{supp}(\Delta)$ contains a cycle of nonzero integral winding, not that $[\Delta] \in H_1(T^2;V_4)$ is nonzero. Indeed, on $H(1,7,2)$ there exist $8$-branch escapes whose mod-$2$ cut fluxes match those of $c_{\mathrm{lat}}$, so $[\Delta]=0\in H_1(T^2;V_4)$ while $\mathrm{supp}(\Delta)$ contains winding paths.

At a branching vertex we record the differences $\Delta$ on the three canonical directions in order. Type $+1$ has row $(2,3,1)$ and type $-1$ has row $(3,1,2)$. For the disk construction we use the hexagonal norm $h(x,y)=\max(|x|,|y|,|x-y|)$.

<a id="thm-disk"></a>

**Theorem 3.3 (Radius-$b$ Circumcoronene Disk Upper Bound)**

For every coprime pair $a > b \ge 1$, the canonical coloring $c_{\mathrm{lat}}$ of $T(a,b)$ admits an escaping $V_4$-cycle with $n_3 = 6b^2$ branching vertices, consisting of $9b^2 - 3b$ length-$1$ edges and $3b$ returning alternating paths of length $2(a - b) + 1$ whose lifts are geodesic segments of the infinite hexagonal graph $\mathbb{H}$. In particular,

$$
\beta\big(c_{\mathrm{lat}};\,T(a,b)\big) \;\le\; 6b^2.
$$

*Proof.*

Work in cell coordinates $(x,y)\in\mathbb{Z}^2$ modulo $\Lambda_{a,b} = \langle \mathbf{w}_1,\mathbf{w}_2\rangle$ with $\mathbf{w}_1=(a,-b)$ and $\mathbf{w}_2=(b,a+b)$, where each cell $(x,y)$ contains $A(x,y)$ and $B(x,y)$ with $A$-to-$B$ edges of colors $1,2,3$ having cell displacements $(0,0)$, $(-1,0)$, and $(0,1)$, respectively.

*Hexagonal norm of periods.* The linear map $R(x,y)=(-y,x-y)$ and $-I$ preserve $h(x,y)=\max(|x|,|y|,|x-y|)$ and $\Lambda_{a,b}$, generating $60^\circ$ rotations. The six shortest periods $\pm\mathbf{w}_1,\pm\mathbf{w}_2,\pm(\mathbf{w}_1+\mathbf{w}_2)$ all have $h = a+b$. Any other nonzero period can be rotated into the closed cone spanned by the basis $\{\mathbf{w}_1,\mathbf{w}_1+\mathbf{w}_2\}$, so it takes the form $p\mathbf{w}_1+q(\mathbf{w}_1+\mathbf{w}_2)$ with $p,q\in\mathbb{Z}_{\ge 0}$ and $p+q\ge 2$; its first coordinate is $pa+q(a+b)\ge 2a$, so every period outside the six shortest satisfies $h \ge 2a$.

*Disk and returning strips upstairs.* Define the hexagon-center set $H_b := \{(x,y)\in\mathbb{Z}^2 : h(x,y)\le b-1\}$ ($|H_b| = 3b^2-3b+1$), where each hexagon at $(x,y)$ has vertices $A(x,y),B(x,y),A(x,y-1),B(x-1,y-1),A(x-1,y-1),B(x-1,y)$. Let $D_A, D_B \subset \mathbb{Z}^2$ be the resulting cell sets of $A$- and $B$-vertices ($|D_A|=|D_B|=3b^2$, giving $6b^2$ disk vertices and $9b^2-3b$ internal edges). Directly from the face list, $-b\le x,y\le b-1$ on both $D_A$ and $D_B$, with $1-b\le x-y\le b$ on $D_A$ and $-b\le x-y\le b-1$ on $D_B$.

Let $U := [0,b-1]\times[b,a-1]\subset\mathbb{Z}^2$ be the interior cell set of the $b$ upward returning paths (one vertex of each sublattice per cell). The order-$3$ affine $120^\circ$ rotations

$$
R_A(x,y) := (-y-1,\, x-y-1), \qquad R_B(x,y) := (-y-1,\, x-y)
$$

preserve $D_A$ and $D_B$, respectively, and have linear part $R$. On either sublattice (writing $D, R_*$ for $D_A, R_A$ or $D_B, R_B$), form the total used cell set

$$
P \;:=\; D \;\cup\; U \;\cup\; R_* U \;\cup\; R_*^2 U.
$$

The four pieces are pairwise disjoint in $\mathbb{Z}^2$: on $U$, $y\ge b$; on $R_*U$, $x\le -b-1$ and $y<0$; on $R_*^2U$, $x\ge 0$, $-b\le y\le -1$, and $x-y\ge b+1$ (for $A$) or $x-y\ge b$ (for $B$).

*Injectivity modulo $\Lambda_{a,b}$.* Every $(x,y)\in P$ satisfies $x,y\in[-a,a-1]$ and $x-y\in[1-a,a]$, so $h(z'-z) \le 2a-1 < 2a$ for all $z,z'\in P$. Hence only the six shortest periods of $\Lambda_{a,b}$ could identify two points of $P$. Because $P-P$ is invariant under $R$ and $-I$, it suffices to exclude $\mathbf{w}_2 = (b,a+b)$. If $z, z+\mathbf{w}_2 \in P$, then $y$-bounds force $z_y \le -b-1$ and $(z+\mathbf{w}_2)_y \ge b$, so $z \in R_* U$ and $z+\mathbf{w}_2 \in U$. However, $z\in R_* U$ implies $z_x \le -b-1$, whence $(z+\mathbf{w}_2)_x \le -1 < 0$, contradicting $z+\mathbf{w}_2\in U$. Thus $P$ embeds injectively into $T(a,b)$ on each sublattice.

*Port pairing and escape.* Assign derangement type $-1$ ($1\mapsto 3, 2\mapsto 1, 3\mapsto 2$) to all $6b^2$ vertices of $D_A\cup D_B$. The $9b^2-3b$ internal edges of the disk pair consistently. Along the top boundary, the $b$ outward ports at $A(x,b-1)$ ($0\le x\le b-1$) emit $\Delta=2$ alternating paths through $U$ of length $2(a-b)+1$ edges, terminating at $B(x,a) \equiv B(x-b,-b)\pmod{\Lambda_{a,b}}$ on edge color $3$ with matching $\Delta=2$ at the bottom boundary of the disk. In the upward lift from $A(x,b-1)$ to $B(x,a)$, the $y$-coordinate increases by $a-b+1$; because only an $A$-to-$B$ step increases $y$ (by at most $1$), any odd path between these lifted endpoints needs at least $2(a-b)+1$ edges, so the lifted path is geodesic in $\mathbb{H}$. The $120^\circ$ rotations $R_*, R_*^2$ pair the remaining two opposite boundary sides identically. By injectivity of $P$, all returning path interiors are pairwise disjoint and disjoint from the $6b^2$ disk vertices, yielding a proper Tait coloring with exactly $6b^2$ branches. Since $0 < 6b^2 < 6b^2+6b+2 \le 2k$ for all $a>b\ge 1$ (whereas global color permutations have $0$ or $2k$ branches), this coloring escapes the singleton class of $c_{\mathrm{lat}}$.

$\square$

<a id="rem-ladder"></a>

**Remark 3.4 (Restricted Parallel Geodesic Ladder Conjecture)**

When $m = \lceil a/(b+1)\rceil$ and $r = m(b+1)-a \in \{0,1,2\}$, empirical construction suggests a $2m$-branch escaping ladder obtained by placing $m-1$ branching pairs $(A(j(b+1),0), B(j(b+1),0))$ of type $+1$ ($0\le j\le m-2$) together with the two-vertex closure: $(A((m-1)(b+1),0),+1)$ and $(B(-(b+1),0),+1)$ for $r=0$; $(B(a-b-1,-b),+1)$ and $(B(-(b+1),b),-1)$ for $r=1$; and $(A(a-b,-b),-1)$ and $(B(-b,b),-1)$ for $r=2$. While we leave a general proof of injectivity and port closure across all $(a,b)$ with $r\in\{0,1,2\}$ as an open conjecture, this prescription produces verified escaping colorings across all $12$ cases checked in `verify_toroidal_all.py` (including the exact $n_3=10$ witnesses on $T(13,2)$ and $T(15,2)$). Our main asymptotic results (Section [5](#sec-main)) do not depend on this construction, and Section [6](#sec-computational) shows that it does not extend to general residues such as $r=5$.

<a id="sec-rigidity"></a>

## 4. Combinatorial Hexagonal Rigidity and Exact $n_3=2$ Classification

<a id="lem-rigidity"></a>

**Lemma 4.1 (Combinatorial Hexagonal Tiling Rigidity)**

Let $\Delta$ be any escaping $V_4$-cycle from $c_{\mathrm{lat}}$ on $T(a,b)$ ($\gcd(a,b)=1$, $a>b\ge 1$) with $n_3 = 2m > 0$ branching vertices, and let $G_\Delta \hookrightarrow T^2$ be the embedded cubic multigraph obtained by suppressing all degree-$2$ vertices of $\mathrm{supp}(\Delta)$. Then:

1. $G_\Delta$ is loopless, connected, and bipartite, with uniform cyclic order of the three $\Delta$-colors $(1,2,3)$ at every vertex;

2. every complementary component of $T^2 \setminus G_\Delta$ is a topological disk bounded by a $6$-edge walk cycling twice through $(1,2,3)$, so $G_\Delta$ is a cellular toroidal $(6,3)$-map with $V=2m$, $E=3m$, and $F=m$ hexagonal faces.

*Proof.*

Because every bicolored $2$-factor of $c_{\mathrm{lat}}$ is a single Hamiltonian cycle (Lemma [2.1](#lem-singleton)), there can be no unbranched $2$-colored cycle component in $\mathrm{supp}(\Delta)$ disjoint from the branch set. Each branching vertex has exactly one incident port of each $\Delta$-color $d\in\{1,2,3\}$, so no ray can form a self-loop. Both local derangements are $3$-cycles and therefore preserve cyclic color order; since the three canonical edge directions appear in the same cyclic order on both original sublattices $A$ and $B$ of $T^2$, the cyclic order of the three $\Delta$-colors is uniform across all $2m$ vertices of $G_\Delta$.

Partition the branch vertices into Side $1$ (original $A$-vertices of type $-1$ and $B$-vertices of type $+1$) and Side $2$ (original $A$-vertices of type $+1$ and $B$-vertices of type $-1$). Along an odd-length ray the original sublattice flips while the endpoint derangement type agrees; along an even-length ray the original sublattice agrees while the endpoint derangement type flips. Hence every edge of $G_\Delta$ connects Side $1$ to Side $2$, proving that $G_\Delta$ is bipartite.

Take a closed regular neighborhood $N$ of $G_\Delta$ in the torus. Its boundary circles trace walks in the graph, counting both sides of each edge. Each walk alternates between the parts of the bipartition. At every vertex it takes the next color in the fixed cyclic order. Its positive length is therefore divisible by both two and three. The total length is $2|E|=6m$, so the number $B$ of boundary circles satisfies $B\le m$.

The neighborhood retracts onto the graph, giving $\chi(N)=2m-3m=-m$. The complementary compact surface $K=T^2\setminus\mathrm{int}(N)$ has $\chi(K)=m$ by additivity along the boundary circles. Each component $K_i$ meets the boundary, since the torus is connected and the graph is nonempty. With genus $g_i$ and $b_i\ge1$ boundary circles, it has $\chi(K_i)=2-2g_i-b_i\le b_i$. Hence

$$
m=\sum_i\chi(K_i)\le\sum_i b_i=B\le m.
$$

Equality forces $g_i=0$ and $b_i=1$ for each $i$. Capping $N$ with these disks gives the connected torus, so $N$ and its retract $G_\Delta$ are connected. In the vertex-disk and edge-strip construction of $N$, the sector between a boundary circle and the graph is a collar open at the graph. Adding that collar to its complementary disk gives an open-disk face of the original drawing. There are $m$ such faces. Their boundary walks have total length $6m$ and each has length at least six, hence each has length six. An edge or a vertex may occur more than once in the boundary of one face.

$\square$

Applying the covering-space period identity [(1)](#eq-period) of Section [5](#sec-main) at $m=1$ yields a complete classification of $\Theta$-bridges ($n_3=2$).

<a id="thm-n3-2"></a>

**Theorem 4.2 (Exact $\Theta$-Bridge Classification)**

For every coprime pair $a > b \ge 1$,

$$
\beta\big(c_{\mathrm{lat}};\,T(a,b)\big) = 2 \iff a - b = 1.
$$

In particular, $\beta_{\mathrm{conn}}(T(a,b)) \ge \beta(c_{\mathrm{lat}};T(a,b)) \ge 4$ for every coprime pair with $a - b \ge 2$.

*Proof.*

*Converse ($a=b+1$).* Fix $u=A(0,0)$ with type $+1$. The three odd rays of length $2b+1$ along $\Delta=3,2,1$ use the lifted $A$-vertices $A(-i,0)$, $A(0,-i)$, $A(i,i)$ ($0\le i\le b$)—meeting upstairs only at $A(0,0)$—and the internal $B$-vertices $B(-i,0)$ ($1\le i\le b$), $B(0,-i)$ ($0\le i<b$), and $B(i,i+1)$ ($0\le i<b$), terminating at $B(-b-1,0)$, $B(0,-b)$, and $B(b,b+1)$. Since $(b+1,-b)=\mathbf{w}_1$ and $(b,2b+1)=\mathbf{w}_2$ lie in $\Lambda_{b+1,b}$, all three endpoints represent $B(0,-b)$ modulo $\Lambda_{b+1,b}$. Adjoining the single endpoint representative $B(0,-b)$ to the $B$-set, on each sublattice the differences between any two used cells have coordinates $x,y,x-y$ of width at most $2b$, whereas every nonzero period of $\Lambda_{b+1,b}$ has hexagonal norm $h \ge (b+1)+b = 2b+1$. Hence all internal vertices are pairwise disjoint modulo $\Lambda_{b+1,b}$, giving a valid $2$-branch escape.

*Necessity.* Suppose $T(a,b)$ admits a $2$-branch escape ($m=1$) rooted at $u=A(0,0)$ with second branch $v$.

- *Case 1: $v\in A$ (three even rays).* All three ray lengths $2S_1,2S_2,2S_3$ are even, so $S_1,S_2,S_3\in\mathbb{Z}_{\ge 1}$ and the sub-cell offset matrix vanishes identically ($\mathbf{E}=0$) in [(1)](#eq-period). Thus $Q = S_1S_2+S_2S_3+S_3S_1 = k$ and $q = A_{21}-A_{12} = b(S_1+S_2+S_3)/k \in \mathbb{Z}_{>0}$. Since $\gcd(b,k)=\gcd(b,a^2)=1$, this forces $S := S_1+S_2+S_3 \ge k$. Writing $S_i = 1+x_i$ ($x_i\ge 0$) gives $Q \ge 2S - 3 \ge 2k - 3 > k$ for all $k>3$ (while $a>b\ge 1 \implies k\ge 7$), a contradiction.

- *Case 2a: $v\in B$ with type $+1$.* Let the odd ray lengths be $2L_1-1,2L_2-1,2L_3-1$ ($L_i\ge 1$) and set $x_1=L_1-1\ge 0$, $x_2=L_2-1\ge 0$, $x_3=L_3\ge 1$. The lifted cell endpoints are $B(-x_3,0)$, $B(0,-x_2)$, and $B(x_1,x_1+1)$. The one-face theta map has zero cellular boundary in degree two, since its face uses each edge once in each direction. Two differences of oriented rays form an integral cycle basis and hence generate the period lattice. For the differences below the determinant is $x_3(x_1+x_2+1)+x_1x_2>0$, so it equals $k$. Write

    $$
    (x_3,-x_2)=p\mathbf{w}_1+q\mathbf{w}_2, \qquad (x_1,x_1+x_2+1)=r\mathbf{w}_1+s\mathbf{w}_2, \qquad ps-qr=1.
    $$

    Applying $\mathbf{W}^{-1}$ shows $p,s\ge 1$ (so $qr<0$ is immediately impossible from $ps-qr=1$). Comparing $x_2=pb-q(a+b)$ with $x_2+1=sa-r(a+b)$ gives $(s-r+q)a+(q-r-p)b=1$.

    - If $q,r>0$: $x_2\ge 0 \implies q\le \frac{b}{a+b}p < \frac{1}{2}p$ and $x_2+1\ge 1 \implies r < \frac{a}{a+b}s < s$, contradicting $ps-qr=1$.

    - If $q=-q'<0, r=-r'<0$ ($q',r'\ge 1$): $px_1 + r'x_3 = (ps-q'r')b = b$ implies $x_1+x_3\le b$, whence $a+b \le ax_1+(a+b)x_3 \le ab+b^2 < k$. Multiplying $(x_2+1)-x_2=1$ by $b$ and substituting $sb=r'a+x_1$, $q'b=pa-x_3$ gives $b = (r'-p)k + ax_1 + (a+b)x_3$, which has no integer solution $r'-p$ since $ax_1+(a+b)x_3 \in [a+b,ab+b^2]\subset(b,k)$.

    - If $qr=0$: then $p=s=1$. If $q=0$, then $x_1=ra+b\ge 0 \implies r\ge 0$ while $x_2+1=a-r(a+b)\ge 1 \implies r\le 0$, so $r=0$ and $a-b=1$. If $r=0, q\neq 0$, then $x_2=b-q(a+b)\ge 0 \implies q\le -1$, giving $(1+q)a+(q-1)b \le -2b < 1$, impossible.

- *Case 2b: $v\in B$ with type $-1$.* The lifted cell endpoints are $B(h,0)$, $B(0,v)$, and $B(-z,1-z)$ with $h\ge 0$ and $v,z\ge 1$. The indicated differences have determinant $h(z+v-1)+vz>0$ and give

    $$
    (h,-v)=p\mathbf{w}_1+q\mathbf{w}_2, \qquad (z,z+v-1)=r\mathbf{w}_1+s\mathbf{w}_2, \qquad ps-qr=1,
    $$

    with $p,s\ge 1$ (again via $\mathbf{W}^{-1}$). Here $v=pb-q(a+b)$ and $v-1=sa-r(a+b)$. If $q,r>0$, then $q<p/2$ and $r<s$ contradict $ps-qr=1$. If $q=-q'<0, r=-r'<0$ ($q',r'\ge 1$), then $pz+r'h=b$ and $-b = (r'-p)k + F$ with $F := az+(a+b)h$. Since $a\le F\le (a+b)b$ and $k-F \ge a^2 > b$, we cannot have $F\equiv -b\pmod k$. If $qr=0$, then $p=s=1$: for $q=0$, $z=ra+b\ge 1$ and $v-1=a-r(a+b)\ge 0$ force $r=0$ and $a-b=-1$ (contradicting $a>b$); for $r=0, q\neq 0$, $v=b-q(a+b)\ge 1$ forces $q\le -1$, giving $(1+q)a+(q-1)b \le -2b < -1$, impossible.

$\square$

<a id="sec-main"></a>

## 5. Main Theorem: Covering-Space Lower Bound, $\Omega(n^{1/3})$ Growth, and Irrational-Slope Divergence

We now prove the universal lower bound for arbitrary branch number $n_3 = 2m$, without any metric straightening of zig-zag paths.

<a id="thm-main"></a>

**Theorem 5.1 (Universal Lower Bound on $T(a,b)$)**

For every coprime pair $a > b \ge 1$, the canonical lattice coloring $c_{\mathrm{lat}}$ of $T(a,b)$ satisfies

$$
\beta\big(c_{\mathrm{lat}};\,T(a,b)\big) \;\ge\; \frac{1}{792}\min\!\left(b^2,\;\; \frac{a}{b}\right).
$$

*Proof.*

Fix any escaping $V_4$-cycle $\Delta$ from $c_{\mathrm{lat}}$ on $T(a,b)$ with $n_3 = 2m > 0$ branching vertices, and let $G_\Delta \hookrightarrow T^2$ be the connected bipartite hexagonal torus map of Lemma [4.1](#lem-rigidity).

*Step 1: Integral period identity via $m$-sheeted covering.* Write the three ray types ($\Delta$-colors $3,2,1$) as $H,V,D$. Starting from Side $1$ of the branch bipartition of Lemma [4.1](#lem-rigidity), their respective two-edge cell step vectors in $\mathbb{Z}^2$ are $\mathbf{v}_H=(1,0)$, $\mathbf{v}_V=(0,1)$, and $\mathbf{v}_D=(-1,-1)$. A ray of length $\ell$ edges has lifted cell displacement $(\ell/2)\mathbf{v} + \boldsymbol{\epsilon}$, where $\|\boldsymbol{\epsilon}\|_\infty \le 1$ (indeed $\boldsymbol{\epsilon}=0$ when $\ell$ is even, and $\boldsymbol{\epsilon}$ is half the signed sum of two alternating $A$-to-$B$ offsets when $\ell$ is odd).

Orient every edge of $G_\Delta$ from Side $1$ to Side $2$, and let $H,V,D$ also denote the $1$-chains summing all $m$ oriented edges of each type. Since every vertex of Side $1$ has one outgoing edge of each type and every vertex of Side $2$ has one incoming edge of each type, $H-D$ and $V-D$ are integral $1$-cycles in $G_\Delta$.

Map the two sides of the bipartition to vertices $p_1,p_2$, respectively, and map each oriented ray homeomorphically, in its path parameter, to the edge of the same type in the three-edge graph $\Theta_0$. Give $\Theta_0$ the cyclic orders read from $G_\Delta$. Its six directed edge occurrences form a single face walk. Attaching a hexagon along this walk gives an orientable closed surface with Euler characteristic $2-3+1=0$, hence a torus $T_0^2$.

To extend the graph map, cut each source face open along its boundary and work on its parameter hexagon. On a boundary traversal the initial side alternates and the edge type advances cyclically. In six steps this visits all six pairs of side and type exactly once. Lemma [4.1](#lem-rigidity) gives exactly six steps per face, so the map on the two parameter boundaries is a homeomorphism. Extend it over their disks, for instance by radial extension. These extensions agree under the prescribed edge identifications, including when two sides of one parameter hexagon represent the same physical edge. They give a continuous map $f:T^2\to T_0^2$. It is a local homeomorphism on face interiors, across edges (the two incident sides map to the two target sides), and at vertices (the cyclic order identifies the three incident sectors). Compactness gives a covering. An interior point of the base face has one lift in each of the $m$ source faces, so its degree as a covering is $m$.

In the cellular chains of $T_0^2$, each of $H_0,V_0,D_0$ has boundary $p_2-p_1$. The face traverses each edge once in each direction, giving zero cellular boundary. Thus $[H_0-D_0],[V_0-D_0]$ form an integral basis of $H_1(T_0^2;\mathbb{Z})$. The sums $H-D$ and $V-D$ map to $m(H_0-D_0)$ and $m(V_0-D_0)$. Let $\mathbf{A}$ have columns $[H-D],[V-D]$ in the period basis $\mathbf{W}$ of the original torus, and let $\mathbf L$ represent $f_*$ in these source and target bases. Then $\mathbf L\mathbf{A}=mI_2$. The covering subgroup has index $m$ by the sheet-index theorem [\[2, Proposition 1.32\]](#ref-2). Both torus fundamental groups are abelian, so the same index on $H_1$ gives $|\det\mathbf L|=m$ and consequently $|\det\mathbf{A}|=m$.

Let $S_1, S_2, S_3 \ge \frac{1}{2}$ be the mean half-lengths of the $m$ edges of types $H, D, V$, respectively. Summing the actual lifted cell displacements along $H-D$ and $V-D$ yields the exact matrix identity

<a id="eq-period"></a>

$$
\mathbf{W} \mathbf{A} \;=\; m(\mathbf{M} + \mathbf{E}), \qquad
\mathbf{M} := \begin{pmatrix} S_1+S_2 & S_2 \\ S_2 & S_2+S_3 \end{pmatrix}, \qquad |E_{ij}|\le 2,\tag{1}
$$

with $|\det(\mathbf{M}+\mathbf{E})| = |\det\mathbf{W}|\,|\det\mathbf{A}|/m^2 = k/m$.

*Step 2: Controlling elongated configurations.* Put $S := S_1+S_2+S_3$, $s := \max_i S_i$, $u := S-s$, and $Q := \det\mathbf{M} = S_1S_2+S_2S_3+S_3S_1$. If $m \ge a/1000$, then $m \ge (a/b)/1000$ already holds; assume therefore that $m < a/1000$. Since $\mathbf{W}^{-1} = \frac{1}{k}\begin{pmatrix}a+b & -b \\ b & a\end{pmatrix}$, its maximum absolute row sum is $(a+2b)/k < 3a/k$. Because $\det\mathbf{A} = \pm m \neq 0$, for every nonzero integer vector $x \in \{(1,0),(0,1),(1,-1)\}$ the integer vector $\mathbf{A} x$ is nonzero, so $\|\mathbf{A} x\|_\infty \ge 1$. Using $\mathbf{A} = m\mathbf{W}^{-1}(\mathbf{M}+\mathbf{E})$ and $\|\mathbf{E} x\|_\infty \le 4$,

$$
1 \;\le\; \|\mathbf{A} x\|_\infty \;\le\; \frac{3ma}{k}\big(\|\mathbf{M} x\|_\infty + 4\big).
$$

For $x=(1,0)$, $(0,1)$, and $(1,-1)$ we have $\mathbf{M} x = (S_1+S_2,S_2)$, $(S_2,S_2+S_3)$, and $(S_1,-S_3)$, respectively, giving lower bounds on all three pairwise sums $S_1+S_2, S_2+S_3, S_1+S_3$. Hence

$$
u \;\ge\; \frac{k}{3ma} - 4 \;\ge\; \frac{k}{6ma} \;>\; 160 \qquad (\text{since } k > a^2 \text{ and } m < a/1000).
$$

Expanding $\det(\mathbf{M}+\mathbf{E})$ yields $|\det(\mathbf{M}+\mathbf{E}) - Q| \le 8S + 8 \le 40s$ (using $S\le 3s$ and $s\ge\frac{1}{2}$). Since $Q \ge su > 160s$, we obtain $Q - 40s \ge \frac{3}{4}Q$ and therefore

$$
Q \;\le\; \frac{4}{3}\cdot\frac{k}{m} \;<\; \frac{2k}{m}, \qquad s \;\le\; \frac{Q}{u} \;<\; \frac{2k/m}{k/(6ma)} = 12a, \qquad S \;\le\; 3s \;\le\; 36a.
$$

*Step 3: Two-regime dichotomy on $q := A_{21}-A_{12} \in \mathbb{Z}$.* Directly expanding $\mathbf{A} = m\mathbf{W}^{-1}(\mathbf{M}+\mathbf{E})$ gives

$$
\left|\, q - \frac{mb}{k} S \,\right| \;\le\; \frac{12ma}{k} \;<\; \frac{12}{1000} \;<\; \frac{1}{2}.
$$

Because $\frac{mb}{k}S > 0$ and $q\in\mathbb{Z}$, we have $q \ge 0$.

- *Case A ($q=0$):* Then $\frac{mb}{k}S \le \frac{12ma}{k}$, so $S \le 12a/b$. Since $S\ge \frac{3}{2}$, the determinant bound $k/m = |\det(\mathbf{M}+\mathbf{E})| \le 2(S+2)^2 \le 11S^2$ yields $a^2/m < k/m \le 11(12a/b)^2 = 1584\,a^2/b^2$, hence $m \ge b^2/1584$.

- *Case B ($q\ge 1$):* Then $\frac{mb}{k}S \ge 1 - \frac{1}{2} = \frac{1}{2}$, so $S \ge k/(2mb)$. Combining this with $S \le 36a$ gives $m \ge k/(72ab) > a/(72b)$.

In all cases, $m \ge \frac{1}{1584}\min(b^2,a/b)$, so $n_3 = 2m \ge \frac{1}{792}\min(b^2,a/b)$.

$\square$

<a id="cor-diagonal"></a>

**Corollary 5.2 (Sharp $\Theta(n^{1/3})$ Diagonal Growth)**

For every integer $b \ge 1$, the pair $(a,b)=(b^3+1,b)$ is coprime with $n = 2(a^2+ab+b^2) \asymp 2b^6$, and combining Theorems [3.3](#thm-disk) and [5.1](#thm-main) yields

$$
\beta\big(c_{\mathrm{lat}};\,T(b^3+1,b)\big) \;=\; \Theta\!\left(n^{1/3}\right), \qquad
\beta_{\mathrm{conn}}\big(T(b^3+1,b)\big) \;=\; \Omega\!\left(n^{1/3}\right) \;\longrightarrow\; \infty.
$$

*Proof.*

We have $\gcd(b^3+1,b)=1$ and $\min(b^2,(b^3+1)/b)=b^2$. The two bounds therefore give $b^2/792\le\beta(c_{\mathrm{lat}};T(b^3+1,b))\le6b^2$. Since $n/(2b^6)\to1$ and $\beta_{\mathrm{conn}}\ge\beta$, both growth statements follow.

$\square$

<a id="cor-irrational"></a>

**Corollary 5.3 (Irrational-Slope Divergence)**

Along every sequence of coprime pairs $(a_j,b_j)$ with $b_j\to\infty$ and $a_j/b_j \to \rho > 1$ irrational, we have $\beta(c_{\mathrm{lat}};T(a_j,b_j)) \to \infty$. In particular, no uniform upper bound of order $O(\min(b^2,a/b))$ holds across all equilateral toroidal fullerenes.

*Proof.*

Suppose for contradiction that $\beta(c_{\mathrm{lat}};T(a_j,b_j)) = 2m_j$ remains bounded along a subsequence. For sufficiently large $j$, $m_j < a_j/1000$, so Step 2 of Theorem [5.1](#thm-main) gives $S \le 36a_j$, which bounds every entry of $\mathbf{A} = m_j\mathbf{W}^{-1}(\mathbf{M}+\mathbf{E})$ by an absolute constant times $m_j$. Passing to a further subsequence, $\mathbf{A}$ is constant. Taking the difference of the off-diagonal entries of $\mathbf{W}\mathbf{A} = m_j(\mathbf{M}+\mathbf{E})$ gives

$$
\big|\, a_j(A_{12}-A_{21}) + b_j(A_{11}+A_{22}-A_{21}) \,\big| \;\le\; 4m_j.
$$

Dividing by $b_j$ and letting $j\to\infty$ yields $\rho(A_{12}-A_{21}) + (A_{11}+A_{22}-A_{21}) = 0$. Irrationality forces both integer coefficients to vanish. In particular $q = A_{21}-A_{12} = 0$, so Case A of Theorem [5.1](#thm-main) gives $m_j \ge b_j^2/1584 \to \infty$, a contradiction. For the final assertion, take consecutive Fibonacci numbers $a_j=F_{j+1}$ and $b_j=F_j$ with $j\ge3$. They are coprime and $a_j/b_j$ tends to the golden ratio. Along this sequence $\min(b_j^2,a_j/b_j)$ stays bounded while the escape cost tends to infinity.

$\square$

<a id="sec-computational"></a>

## 6. Computational Census and Finite Planar Gluing Controls

### 6.1. Exact C++ Ray-Backtracking Census on $T(a,b)$

The C++17 solver `toroidal_beta_solver.cpp` searches budgets in increasing even order. By Lemmas [2.1](#lem-singleton) and [4.1](#lem-rigidity), an escape can be rooted at vertex zero and its branched support is connected. The solver tries both local derangements at the root. At a free port the first edge and difference color force the successive two-color walk until the next branch. The search tries each available vertex as that branch and each compatible closure to a previously opened port. Interior vertices can belong to only one ray. Choosing the port with the fewest continuations changes their search order. At the branch limit all remaining closures are forced.

Table [2](#tab-exact-tab) gives the $30$ standard cases and five further cases in `--deep` mode. For the two ten-branch minima the solver excludes all smaller even costs and checks explicit proper colorings. Python independently constructs both ten-branch examples. In Lean, `table_exact` proves every entry using a coloring at the stated cost and necessary arithmetic conditions that exclude all smaller costs.

- At budget eight the search visits $192{,}266{,}269$ nodes on $T(13,2)$ and $507{,}256{,}617$ on $T(15,2)$. The proper ten-branch colorings then give $\beta(c_{\mathrm{lat}})=10$ and $\beta_{\mathrm{conn}}\ge10$ on both tori.

- On $T(11,7)$ and $T(13,8)$ the residue in Remark [3.4](#rem-ladder) is $r=5$. For both tori $2\lceil a/(b+1)\rceil=4$, whereas the exact escape cost is eight.

<a id="tab-exact-tab"></a>

**Table 2.** Exact escape costs for $35$ tori $T(a,b)$. The C++ deep search and the Lean certificates establish every entry.

| $b$ | Verified $T(a,b)$ instances: $a\,(n=2k):\;\beta(c_{\mathrm{lat}})$ | Peak in row |
| --- | --- | --- |
| $1$ | $2\,(14):2$,   $3\,(26):4$,   $4\,(42):4$,   $5\text{--}12\,(62\text{--}314):6$ | $6$ |
| $2$ | $3\,(38):2$,   $5\,(78):4$,   $7\,(134):6$,   $9\,(206):6$,   $11\,(294):8$,   $\mathbf{13\,(398):10}$,   $\mathbf{15\,(518):10}$ | $\mathbf{10}$ |
| $3$ | $4\,(74):2$,   $5,7,8\,(98,158,194):4$,   $10,11\,(278,326):6$,   $13,14,16\,(434,494,626):8$ | $8$ |
| $4$ | $5\,(122):2$,   $7,9\,(186,266):4$,   $11,13,15\,(362,474,602):6$ | $6$ |
| $7,8$ | $T(11,7)\,(494):8\;(r=5)$,   $T(13,8)\,(674):8\;(r=5)$ | $8$ |

### 6.2. Finite Planar Gluing Controls

As noted in Section 1, plane cubic graphs *with triangles* already achieve unbounded linear growth $\beta_{\mathrm{conn}} = 3|V|/14$ via vertex truncation ($\beta_{\mathrm{conn}}(\mathrm{Trunc}\,G) = 3\beta_{\mathrm{conn}}(G)$, a sequence of $3$-edge-sums with $K_4$) [\[11\]](#ref-11); in particular, no general maximum rule holds for $3$-edge-sums. For triangle-free planar cubic graphs, Table [3](#tab-planar) records $7$ finite gluing experiments combining $C_{20}$ ($\beta_{\mathrm{conn}}=4$) and $C_{28}(T_d)$ ($\beta_{\mathrm{conn}}=6$) along $3$-edge cuts (deleting an apex vertex) and pentagonal $5$-edge cuts. None of these finite triangle-free planar constructions exceed $\beta_{\mathrm{conn}}=6$, and all four $5$-edge-cut gluings drop to $\beta_{\mathrm{conn}}\in\{2,4\}$.

<a id="tab-planar"></a>

**Table 3.** Seven planar gluings with cyclic edge connectivity $\lambda_c$. The Python verifier checks the number of labeled colorings, the number of Kempe classes and the connectivity threshold.

| Planar cubic graph | $n$ | $\lambda_c$ | $\vert{}\mathcal{T}(G)\vert{}$ | Kempe classes | $\beta_{\mathrm{conn}}$ |
| --- | --- | --- | --- | --- | --- |
| $`C_{20} \#_3 C_{20}`$ | $38$ | $3$ | $600$ | $100$ | $4$ |
| $`C_{28}(T_d) \#_3 C_{20}`$ | $46$ | $3$ | $1800$ | $20$ | $6$ |
| $`C_{28}(T_d) \#_3 C_{28}(T_d)`$ | $54$ | $3$ | $5400$ | $4$ | $6$ |
| $`C_{28}(T_d) \#_5 C_{20}`$ (shift $0$; $7$-gons) | $38$ | $5$ | $720$ | $2$ | $4$ |
| $`C_{28}(T_d) \#_5 C_{28}(T_d)`$ (shift $0$; $8$-gons) | $46$ | $5$ | $3120$ | $13$ | $2$ |
| $`C_{28}(T_d) \#_5 C_{28}(T_d)`$ (shift $1$; $16$ $5$-gons, $5$ $6$-gons, $4$ $7$-gons) | $46$ | $5$ | $1680$ | $18$ | $4$ |
| $`C_{28}(T_d) \#_5 C_{28}(T_d)`$ (shift $2$; $16$ $5$-gons, $6$ $6$-gons, $2$ $7$-gons, $1$ $8$-gon) | $46$ | $5$ | $2160$ | $5$ | $4$ |

#### Formal verification

The accompanying Lean 4 library proves Lemmas [2.1](#lem-singleton) and [4.1](#lem-rigidity), Theorems [3.1](#thm-frozen), [3.3](#thm-disk), [4.2](#thm-n3-2), and [5.1](#thm-main), and Corollaries [5.2](#cor-diagonal) and [5.3](#cor-irrational). It also certifies Table [2](#tab-exact-tab). For Theorem [2.2](#thm-symplectic) it proves the formula for every proper coloring on every $T(a,b)$ in the stated family. For a general embedded graph the formal crossing comparison uses a two-sided collar with the orientation-induced sides marked and a surface fundamental cycle formed from that band and exterior triangles. Deriving these two objects from the arbitrary embedding remains open in Lean. The proof in Section [2](#sec-symplectic) uses relative triangulation and surface duality.

## 7. Open Problems

1. **Exact Asymptotics Across Slopes:** We have $\beta(c_{\mathrm{lat}};T(a,b)) = \Theta(n^{1/3})$ along $a \asymp b^3$ by Theorems [3.3](#thm-disk) and [5.1](#thm-main). For each fixed $b$, letting $a\to\infty$ through integers coprime to $b$ yields

    $$
    \frac{1}{792}
    \;\le\;
    \liminf_{\substack{a\to\infty \\ \gcd(a,b)=1}} \frac{\beta(c_{\mathrm{lat}};T(a,b))}{b^2}
    \;\le\;
    \limsup_{\substack{a\to\infty \\ \gcd(a,b)=1}} \frac{\beta(c_{\mathrm{lat}};T(a,b))}{b^2}
    \;\le\; 6.
    $$

    Whether these two limits coincide, and what growth rate holds along irrational slopes $a/b\to\rho>1$ (Corollary [5.3](#cor-irrational)), remain open.

2. **Whole-Graph Threshold versus Lattice Escape:** Does $\beta_{\mathrm{conn}}(T(a,b)) = \beta(c_{\mathrm{lat}};T(a,b))$ hold for all equilateral chiral toroidal fullerenes, or can non-lattice colorings require strictly larger branching?

3. **Higher-Genus Mixed-Face Maps ($g\ge 2$):** No closed orientable all-hexagonal cubic map has genus $g\ge 2$ (since $3V=2E=6F \implies \chi=0$). Extending quantitative branching lower bounds to mixed-face hyperbolic fullerenes (such as $(6,7)$-maps on surfaces of genus $g\ge 2$) remains open.

## References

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

11. Gemini 4 Neon, GPT 6.2 Astra and Igniz, *Branching Complexity of Tait-Coloring Reconfiguration on Plane Cubic Graphs and Fullerenes*, AI4MATH companion preprint (2026). [Manuscript and formalization](https://github.com/Rongjun-ANU/AI4MATH/tree/14aae72f3b5914231a0eb42261cf14cf177d0678/Tait_Reconfig).
