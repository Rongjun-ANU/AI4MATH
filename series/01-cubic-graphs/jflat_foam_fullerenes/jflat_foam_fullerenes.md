# Equivariant $\mathrm{SL}(3)$ Foam Homology of Planar and Surface-Embedded Cubic Webs

Gemini 4 Neon, GPT 6.3 Astra and Igniz

Proof completed December 21, 2026.

[Paper PDF](jflat_foam_fullerenes.pdf) · [简体中文](jflat_foam_fullerenes_CN.md) · [Interactive guide](interactive_guide_jflat_foam_fullerenes.html) · [Proof map](lean/README.md)

## Abstract

The ordinary combinatorial foam spaces of the dodecahedron $C_{20}$ and the fullerene $W_4=C_{28}(T_d)$ have dimensions $58$ and $178$. Their instanton dimensions are at least $60$ and $180$, respectively. On $C_{20}$ a count of facet sides reduces every negative-degree regular half-foam to an incoming zip or I–H move. This also determines the comparison maps between regular and conical states. On $W_4$ three boundary colorings forced by a putative degree-$(-5)$ generator violate a parity condition on their common vertex stars.

The four ordinary homology dimensions are $(0,2,2,2)$ at every dodecahedral edge and $(0,1,0,1)$ at the marked edge of $W_4$. We recover all eight graded multiplicity lists in Boozer's Table 1. A closed-pairing minor distinguishes the pairing radical from a direction in the integral kernel and changes the marked homology calculation. On $C_{30}\#2$ at edge $14$ explicit regular half-foams attain all four Tait bounds and give ordinary homology $(0,2,4,2)$, violating the instanton opposite-corner equality.

A transfer calculation resolves $203$ of $293$ edge orbits on nine fullerenes and detects edge dependence on three of them. For $107$ sampled planar lattices, $E$ annihilates every discriminant module. On five benchmarks we determine the three-variable reflexive hulls and their complete-intersection quotients under the homogeneous pairing hypothesis. Finally, for bipartite cubic graphs on the torus we characterize when Kempe moves preserving a color matching can reduce the vertex charge to zero. Among toroidal fullerenes only the Heawood map lacks a zero-charge coloring.

## 1 Introduction and Main Results

For a planar trivalent web $K$, Khovanov and Robert [19] construct a finite-dimensional $\mathbb{F}_2$-vector space $J^{\flat}(K)$ by pairing foams with boundary $K$ and dividing by the radical. Kronheimer and Mrowka [23] associate an instanton homology group $J^{\sharp}(K)$ to the same web. For the dodecahedron and $W_4=C_{28}(T_d)$ we find

$$
\begin{aligned}
\dim_{\mathbb{F}_2}J^{\flat}(C_{20})&=58<60=|\mathrm{Tait}(C_{20})|\le\dim_{\mathbb{F}_2}J^{\sharp}(C_{20}),\\
\dim_{\mathbb{F}_2}J^{\flat}(W_4)&=178<180=|\mathrm{Tait}(W_4)|\le\dim_{\mathbb{F}_2}J^{\sharp}(W_4).
\end{aligned}
$$

Both equalities on the left attain Boozer's lower bounds [7, Table 2]. The inequalities on the right are the planar instanton bounds of Kronheimer and Mrowka [22, Cor. 1.3]. On the dodecahedron every nonzero homogeneous class has odd degree. We show that any negative-degree regular foam reduces to a sum of states with a prescribed last local move. The resulting two ranks, $9$ and $20$, determine the whole space by duality (Theorem 5.8). Allowing conical singularities gives dimension $60$ as in [20, Prop. 1.1]. Corollary 5.9 computes the comparison maps of [20, diagram (15)] and identifies the full three-variable regular modules on both webs.

We use the equivariant pairing over $R=\mathbb{F}_2[E_1,E_2,E_3]$, where $\deg E_k=2k$. The universal construction takes the free module of boundary foams modulo the radical of the closed pairing [19, Sec. 4.5]. Applied over $\mathbb{F}_2[E]$ with $E_1=E_2=0$ and $E_3=E$, it gives a free module of rank $|\mathrm{Tait}(K)|$ [19, Prop. 4.18]. At $E=0$ one must take the radical quotient of the reduced pairing to obtain $J^{\flat}(K)$. For $W_4$ the reduced pairing has a two-dimensional radical. To see why, we first rule out an extra generator of degree $-1$ using two evaluations. Any remaining enlargement of the disk lattice would require a generator of degree $-5$. Its coloring vector at $E=1$ would be supported on a prescribed set of $54$ colorings. Three of them agree on all incident edges at just one vertex. For three colorings extending across a common regular half-foam this count must be even (Lemma 5.5).

Boozer [7] computed lower bounds for the smallest fullerenes. His journal article [8] reports that the planar restrictions of $J^{\sharp}$ and $J^{\flat}$ differ. We give an independent witness on $C_{30}\#2$ and separately examine the marked example in the published argument [8, Thm. 1.4]. The comparison uses the exact triangles of Kronheimer and Mrowka [21, diagram (21), Lemmas 10.2–10.3]. For an edge $e$ let $L_0$ be the original web, $L_1$ its I–H move and $K_0,K_1$ the two smoothings in the order of Section 5.1. The four instanton maps form a complex. Its homology dimensions, in this cyclic order, satisfy

$$
h_0 = h_2, \qquad h_1 = h_3.
\tag{1}
$$

Khovanov and Robert [19, Lemma 4.11, Prop. 4.12] establish vanishing of compositions and exactness of the combinatorial four-periodic sequence after inverting the discriminant $D=E_1E_2+E_3$. At $E=0$, our direct closed-pairing certificate on $C_{30}\#2$ (Proposition 5.1) violates (1). Remark 5.2 specifies the remaining geometric scope on other irreducible corners.

Theorems 1.1–1.3 describe sampled lattices, their three-variable quotients and the classes of conical foams. Theorem 1.4 compares the four maps and determines the ordinary state spaces of $W_4$ and $C_{20}$. Theorem 1.5 turns to embedded graphs on surfaces, where we study which boundary colorings can extend across a foam. Table 5 and the accompanying proof map specify the computational and formal checks.

Write $\mathrm{Tait}(K)$ for the Tait colorings and $T=|\mathrm{Tait}(K)|$. At each order $N$ we number fullerene isomers $C_N\#k$, starting at $k=1$, by increasing $T$ and then by face-spiral discovery order. The two $C_{36}$ isomers with $T=408$ illustrate this tie rule. Edge numbers in the engine start at zero.

#### Theorem 1.1 · Pure $E^1$-Torsion of Sampled Discriminant Modules

Our $107$ planar webs comprise the $92$ fullerene isomers through $C_{40}$, the nanotube $C_{48}(D_{6d})$, four graphs of girth five with heptagons and ten connected sums. For each such web $K$, let $M_{\mathrm{run}}(K)$ denote the sampled $\mathbb{F}_2[E]$-sublattice generated by the one-step (and, where specified, capped two-step) I–H transfers in Section 2. We use the graded transfer pairing of Section 2.1. Every sampled lattice has full generic rank $r=T$.

**(1)** Exactly $17$ webs ($16$ fullerenes and $1$ heptagon web) achieve zero pairing deficit ($\ell = T$), so $M_{\mathrm{run}}(K) = M_{\mathrm{run}}(K)^\#$ is unimodular. If the sampled transfers represent regular foams, $M_{\mathrm{run}}(K) = \langle K\rangle_{\mathbb{F}_2[E]}$ and $\dim J^{\flat}(K) = T$.

**(2)** Every one of the remaining $90$ deficient webs ($76$ fullerenes, $C_{48}(D_{6d})$, $3$ heptagon webs, and $10$ connected sums) has discriminant module $Q = M_{\mathrm{run}}(K)^\# / M_{\mathrm{run}}(K)$ satisfying $\dim_{\mathbb{F}_2}(Q) = \delta = T - \ell$ and $\dim_{\mathbb{F}_2}(E Q) = 0$ (equivalently, all $\delta$ nonunit Smith normal form invariant factors equal $E^1$, corroborated by the degree-sum identity $S = \sum_j j(r_j - \ell_j) = 3\delta$).

**(3)** By Lemma 2.1, every integral intermediate lattice $N$ satisfying $M_{\mathrm{run}}(K) \subseteq N \subseteq N^\# \subseteq M_{\mathrm{run}}(K)^\#$, in particular $\langle K\rangle_{\mathbb{F}_2[E]}$ whenever $M_{\mathrm{run}}(K) \subseteq \langle K\rangle_{\mathbb{F}_2[E]}$, also satisfies $E N^\# \subseteq N$.

#### Theorem 1.2 · Three-Variable Complete-Intersection Structure

Over $R = \mathbb{F}_2[E_1,E_2,E_3]$, let $P = E_1^2+E_2$, $D = E_1E_2+E_3$, and $I = (P, D)$. Using $15$ generic evaluation triples in $\mathbb{F}_{64}^3$ whose $90\times |M_d|$ binary evaluation matrices over $\mathbb{F}_2$ have full column rank for every even weighted degree $d \le 42$, we certify the following exact $R$-module identities across all $28{,}776$ one-step transfer vectors on the five benchmark fullerenes (under the graded basis-selection rule of Section 3 generating $F_0 \subseteq M_1(K)$, with maximum cleared degree $\le 36$, assuming homogeneous polynomiality of the closed foam pairings):

**(1)** *Discriminant Determinant Law.* $\det G_R(F_0) = D^{\delta}$ in $R_{6\delta}$ (with $\delta = T - \ell$) for $C_{20}\#1$ ($\delta=2$), $C_{24}\#1$ ($0$), $C_{30}\#1$ ($2$), $C_{28}\#2(T_d)$ ($2$), and $C_{26}\#1(D_{3h})$ ($4$).

**(2)** *Freeness.* $M_1(C_{24}\#1) = F_0$ is free of rank $120$ over $R$.

**(3)** *Complete-Intersection Quotients.* Let $F_1 = M_1(K)^{\#\#}$ be the reflexive hull of $M_1(K)$ inside $F_0^\#$. Then $F_1$ is free, integral, and unimodular ($F_1 = F_1^\# = M_1(K)^\#$), and

$$
F_1 / M_1(K) \cong (R/I) u_{d_0}
$$

for $C_{20}\#1$ ($d_0=-3$), $C_{30}\#1$ ($d_0=-4$), and $C_{28}\#2(T_d)$ ($d_0=-5$), while

$$
F_1 / M_1(C_{26}\#1) \cong (R/I) u_{-5} \oplus (R/I) u_{-3}.
$$

#### Theorem 1.3 · Conical Foams on $C_{20}, C_{26}, C_{28}$ and Kempe Census

We use the pairing and basis hypotheses of Theorem 1.2 for the module assertions below. Among all $92$ fullerene isomers through $C_{40}$, exactly $69$ are weakly Kempe-homogeneous, $2$ are semi-homogeneous, $2$ are globally Kempe-homogeneous ($C_{20}\#1$ with $10$ classes of size $6$, $d=3$, and $C_{30}\#1$ with $8$ classes of size $12$, $d=4$), and $C_{20}\#1$ is the unique Kempe-small fullerene. Evaluation at the $15$ certified triples gives the following identities for direct boundary cones and two-step transfers.

**(1)** On $C_{20}\#1$, every *single* normalized cone $C^+(\kappa_j)$ ($0 \le j \le 9$) satisfies $C^+(\kappa_j) \equiv u_{-3} \pmod{F_0}$ and therefore generates $F_1/M_1(C_{20})$, whereas the sum of all $10$ cones satisfies $\sum_{j=0}^9 C^+(\kappa_j) \in F_{0,(-3)}$. Every vector in the selected $9$-element basis of $F_{0,(-3)}$ is a fixed sum of two cones (certified at all $15$ points).

**(2)** On $C_{20}\#1$, for a fixed representative first edge, all $2{,}196$ two-step I–H vectors (spanning degrees $-3$ through $7$, max cleared degree $22$, verified across all $131{,}760$ coordinates) lie inside $M_1(C_{20})$.

**(3)** On $C_{26}\#1(D_{3h})$, each of the two homogeneous Kempe classes $A$ and $B$ has size $6$ and $(d_{01},d_{02},d_{12})=(1,1,1)$. Their cones have degree $-3$ and satisfy $C^+(A) \equiv C^+(B) \equiv u_{-3} \pmod{F_0}$. A rank increase from $31$ to $32$ and an explicit $20$-coordinate separating functional show that neither cone lies in $F_0$ or $M_1$. Their sum belongs to $F_0$, so they represent the same nonzero quotient class.

**(4)** On $C_{28}\#2(T_d)$, the unique homogeneous Kempe class (size $120$, $d=6$) yields a degree-$(-6)$ boundary cone lying inside $F_0$.

#### Theorem 1.4 · Four-Periodic Transfer Complexes and Edge Dependence

Use the cyclic order $(L_0,L_1,K_0,K_1)$ of [8, Fig. 1] and the transfer weights of Section 5.1. The complex on colorings is exact at $E=1$. Suppose the homogeneous Gram and image pairings agree with these weights at $1$ and the specialized Gram rank equals the Tait count at every corner. Then the four coordinate maps over $\mathbb{F}_2[E]$ have zero consecutive products. Parts (1) and (2) apply this criterion at $E=0$. Parts (3) and (4) treat degenerate specialized pairings.

**(1)** *Zero-drop violations of (1) and geometric witness on $C_{30}\#2$.* For $C_{30}\#2$ ($T=132$, edge $14$), direct closed pairings of explicit embedded regular half-foams saturate all four ordinary Gram ranks $(132,222,204,114)$ with vanishing compositions and ordinary homology $(0,2,4,2)$, violating $h_0=h_2$ (Proposition 5.1). In the transfer complex, $C_{36}\#6$ ($T=432$, edge $0$) and $C_{36}\#14$ ($T=888$, edge $1$) likewise have saturated corners and homology $(0,2,4,2)$.

**(2)** *Complete zero-deficit census through $C_{36}$ and edge dependence.* Among all nine fullerenes through $36$ vertices with zero sampled pairing deficit, the prescribed reduction and one-step procedure saturates all four corners for $203$ of $293$ $\mathrm{Aut}^+$-edge orbits (leaving $90$ undecided), realizing four homology profiles: $(0,0,0,0)$ ($142$ orbits), $(0,2,4,2)$ ($49$), $(2,0,2,4)$ ($10$), and $(2,4,2,0)$ ($2$). Different resolved edges on each of $C_{36}\#7$ ($T=456$), $C_{36}\#8$ ($T=462$), and $C_{36}\#12$ ($T=564$) yield distinct homology dimensions, including both occurrences of $(2,4,2,0)$ ($C_{36}\#7$ edge $2$ and $C_{36}\#12$ edge $44$).

**(3)** *The ordinary dimension and marked maps on $W_4=C_{28}(T_d)$.* The ordinary one-variable lattice equals the disk lattice of Proposition 5.4. We have $\dim J^{\flat}(W_4)_{-1}=19$, $J^{\flat}(W_4)_{-5}=0$ and $\dim J^{\flat}(W_4)=178$. At the marked edge $e_4$ the four ordinary homology dimensions are $(0,1,0,1)$ (Theorem 5.6). The degree-$(-1)$ calculation excludes Case 2 of [8, Secs. 3.1–3.3]. The boundary-star obstruction excludes Case 3. The proof uses the evaluation and pairing rules for arbitrary ordinary testers [19, Thm. 2.17, Prop. 2.20, Prop. 3.8] and the disk realizations of Proposition 5.1.

**(4)** *The dodecahedron.* At every edge of $C_{20}$ the ordinary dimension is $58$ and the four homology dimensions are $(0,2,2,2)$ (Theorem 5.8). Over $R$, the one-step modules of $C_{20}$ and $W_4$ are the full regular modules (Corollary 5.9).

#### Theorem 1.5 · Coloring obstructions for surface-embedded webs

For a cubic ribbon web $K \hookrightarrow \Sigma_g$ with Vigneron vertex charge $V(c) \in \mathbb{Z}$ on each $c \in \mathrm{Tait}(K)$, let $\mathrm{Tait}_{\mathrm{int}}(K) = \{c \in \mathrm{Tait}(K) : V(c) \equiv 0 \pmod 4\}$ and $\mathrm{Tait}_0(K) = \{c \in \mathrm{Tait}(K) : V(c) = 0\}$.

**(1)** *Exact-zero Heawood uniqueness and Kempe refinement.* Let $c$ be a Tait coloring of a finite bipartite cubic graph cellularly embedded in $T^2$. Kempe moves preserving one of the three color matchings of $c$ can reach charge zero if and only if $4\mid V(c)$ (Theorem 6.4). Consequently, for every permitted toroidal fullerene $H(p,q,t)$ ($p \ge 2$, $q \ge 1$, $0 \le t < p$, with $t \ge 2$ if $q=1$), $\mathrm{Tait}_0(H(p,q,t)) = \emptyset$ and $\mathrm{Tait}_{\mathrm{int}}(H(p,q,t)) = \emptyset$ both hold if and only if $(p,q,t) \in \{(7,1,3), (7,1,5)\}$, representing the single Heawood ribbon map $H_{14}$ ($|\mathrm{Tait}|=48$, $V \in \{\pm 14, \pm 2\}$) up to global orientation reversal.

**(2)** *Matrix ranks on $K_{3,3}$.* On $H(3,1,2)\hookrightarrow T^2$ the six-row Gram matrix in characteristic two is constant along $E_1=E_2=0$ and has rank six at $E_3=0$. The $81\times12$ matrix over $\mathbb{F}_{101}$ has rank six, with nonzero columns precisely on $\mathrm{Tait}_0$. The unweighted three-variable pairing fails to be polynomial. Reversing the cyclic order at a single vertex gives an embedding in $\Sigma_2$ with one $18$-gon face, $|\mathrm{Tait}_{\mathrm{int}}|=6$ and $|\mathrm{Tait}_0|=0$.

**(3)** *Flip-Parity Theorem.* If $K \hookrightarrow \Sigma_g$ is a cubic ribbon web with $|\mathrm{Tait}(K)| \ge 1$ and $V(c) \equiv 0 \pmod 4$ for all $c \in \mathrm{Tait}(K)$, then reversing the cyclic orientation at any odd number of vertices yields $\mathrm{Tait}_{\mathrm{int}} = \emptyset$ (e.g., $Q_3 \hookrightarrow T^2$ with $|\mathrm{Tait}|=24$, $|\mathrm{Tait}_{\mathrm{int}}|=0$).

**(4)** *Petersen eligible-support vanishing.* For the toroidal Petersen web $P_{10} \hookrightarrow T^2$ (mask-$11$ rotation system, edge $(0,5)$), the Boozer-ordered four-periodic neighbors have $|\mathrm{Tait}| = (0,12,18,6)$ and $|\mathrm{Tait}_{\mathrm{int}}| = (0,0,0,0)$.

## 2 Local Foam Weights, One-Variable Census, and Connected Sums

### 2.1 Local Foam Transfer Weights and Field Normalization

Let $K \subset S^2$ be a bridgeless planar cubic web with $T = |\mathrm{Tait}(K)|$ Tait colorings. Working over a splitting field in characteristic $2$ with distinct roots $(x_0,x_1,x_2)$ and adjoined square roots, the coordinate vector of an embedded planar half-foam $F$ with boundary $K$ (following Khovanov–Robert [19, Figs. 18–22]) sums over admissible facet colorings $f$ restricting to $c \in \mathrm{Tait}(K)$:

$$
Y_F(c) = \sum_{f|_{\partial F} = c}
\left(\prod_{i=0}^2 x_i^{m_i(f)}\right)
\prod_{0 \le i < j \le 2} (x_i + x_j)^{-\chi(F_{ij}(f))/2},
\tag{2}
$$

where $m_i(f)$ counts dots on color-$i$ facets and $F_{ij}(f)$ is the union of color-$i$ and color-$j$ facets glued along seams. Because gluing two half-foams along $K$ joins each bicolored surface along circles of Euler characteristic $0$, the ordinary unweighted dot product of $Y$-vectors recovers the closed foam evaluation, whose polynomiality and grading in $R$ follow from [19, Thm. 2.17, Prop. 2.20].

For any local cobordism supported in a disk, set $\Delta_{ij} = \chi(F_{ij}^{\mathrm{loc}}) - \chi(T_{ij}^{\mathrm{in}})$, the Euler characteristic of the local $(i,j)$-surface minus that of the incoming $(i,j)$-tangle (where each incoming arc contributes $1$ and each circle $0$). Subtracting the product movie gives the local factor $\prod_i x_i^{m_i} \prod_{i<j}(x_i+x_j)^{-\Delta_{ij}/2}$ of degree $2\sum_i m_i - \sum_{i<j}\Delta_{ij}$. Applying this to the four elementary planar reductions [19, Props. 3.12–3.15] (with $a,b,k$ distinct unless noted):

**(1)** *Circle creation* ($m\in\{0,1,2\}$ dots on color $a$, deg $2m-2$): $\Delta_{ab}=\Delta_{ak}=1$, giving $x_a^m / \sqrt{(x_a+x_b)(x_a+x_k)}$.

**(2)** *Bigon creation* ($m\in\{0,1\}$ dots on cap color $b$, through color $a$, deg $2m-1$): $\Delta_{bk}=1$, giving $x_b^m/\sqrt{x_b+x_k}$.

**(3)** *Vertex-to-triangle expansion* (deg $0$): the entire local foam is a cone on the tetrahedral graph $K_4$, and each two-color surface is a cone on a $4$-cycle (a disk meeting the incoming $Y$ in one arc), so $\Delta_{ij}=0$ for all $i<j$ and the factor is $1$.

**(4)** *Smoothing-to-square expansion* (deg $0$, cyclic legs $0,1,2,3$ with exterior colors $a,a,c,c$): the local patch has two continued exterior sheets, two parallel cap sheets, and a connecting disk of color $k \notin \{a,c\}$ meeting each cap and its sheet along one of two disjoint seam intervals. The continued sheets cancel the incoming arcs in the Euler difference. For $a\neq c$, the two caps and transverse disk have three distinct colors. Each pair retains two disks, and subtracting the two seam intervals gives zero (factor $1$). For equal legs $a=c$ with common parallel cap color $b$, we obtain $(\Delta_{ab},\Delta_{ak},\Delta_{bk}) = (0,-1,1)$ and factor $\sqrt{(x_a+x_k)/(x_b+x_k)}$. Comparing both smoothings gives the $2\times 2$ matrix $(x_b+x_k)^{-1/2}\bigl(\begin{smallmatrix}\sqrt{x_a+x_k} & \sqrt{x_a+x_b}\\ \sqrt{x_a+x_b} & \sqrt{x_a+x_k}\end{smallmatrix}\bigr)$, which is orthogonal over the characteristic-$2$ splitting field (for example, at $(x_a,x_b,x_k)=(1,\omega,\omega^2)$ its first row is $(\omega^2,\omega)$).

In the one-variable specialization $E_1=E_2=0, E_3=E$ evaluated at $E=1$ via $(x_0,x_1,x_2) = (1,\omega,\omega^2)$ ($\omega^2+\omega+1=0$), the pair sums in order $(01,02,12)$ are $(\omega^2,\omega,1)$. Storing $Z(c) = \omega^{d_{02}(c)} Y(c)$ in `jflat_foam_engine.cpp` equips the dot product with weight $\omega^{-2d_{02}(c)} = \omega^{d_{02}(c)}$ and gives local multiplier exponent $m_1 + 2m_2 - \Delta_{01} - (\Delta_{02}+d'-d)/2 \pmod 3$, where $d,d'$ are incoming and outgoing $02$-circle counts (so $\Delta_{02}+d'-d$ is even by orientability). At fixed degree $d$, descendants of earlier generators of degree $b \le d$ ($b \equiv d \pmod 6$) contribute $E^{(d-b)/6}$ times those generators. A homogeneous vector whose coordinates vanish at $E=1$ pairs to $0$ there with every homogeneous test foam. Because each such pairing is either $0$ or a single monomial times a binary scalar, it vanishes identically and hence the vector is $0$ in the radical quotient. This justifies reading binary filtration increments at $E=1$ as homogeneous basis counts (while at $E=0$ only opposite degrees pair, and a degree-$s$ map from degree $a$ to $b$ carries exponent $(a+s-b)/6$). Our three-variable Python certifier uses $Y$ directly. We note that translating properties of our sampled transfer lattices into unconditional statements about the regular state spaces $\langle K\rangle_R$ and $\langle K\rangle_{\mathbb{F}_2[E]}$ requires identifying the implemented reduction patches and bases with regular foams in [19].

### 2.2 Sampled Lattices, Discriminant Modules, and Monotonicity

For a full-rank homogeneous lattice $M$ with integral, generically nondegenerate pairing over $\mathbb{F}_2[E]$, set

$$
M^\#=\{x\in M\otimes_{\mathbb{F}_2[E]}\mathbb{F}_2(E)\mid\langle x,M\rangle\subseteq\mathbb{F}_2[E]\},
\quad \ell=\mathrm{rank}_{\mathbb{F}_2} G_M(0),\quad \delta=T-\ell.
$$

Here the rank is $T$, the rank of the one-variable state space by [19, Prop. 4.18]. The module $M$ is free over this principal ideal domain. The torsion we measure is that of the discriminant module $M^\#/M$.

#### Lemma 2.1 · Monotonicity of Pure $E^1$-Torsion

Let $M \subseteq N \subseteq N^\# \subseteq M^\#$ be full-rank $\mathbb{F}_2[E]$-lattices in a nondegenerate symmetric bilinear space over $\mathbb{F}_2(E)$. If $E M^\# \subseteq M$, then $E N^\# \subseteq N$.

**Proof**

Immediate from the chain of inclusions $E N^\# \subseteq E M^\# \subseteq M \subseteq N$.

∎

In `jflat_foam_engine.cpp`, each run builds a specific sampled sublattice $M_{\mathrm{run}}(K)$ by grouping first I–H moves into $\mathrm{Aut}^+(K)$-orbits, stopping after one step when $\ell_1 = T$ or when two-step moves are not requested, and otherwise adjoining two-step transfers (skipping the reverse edge and capping successful second edges per first move at `max_k2`). Whenever $M_{\mathrm{run}}(K)$ embeds in the integral state space $\langle K\rangle_{\mathbb{F}_2[E]}$, we have $M_{\mathrm{run}}(K) \subseteq \langle K\rangle_{\mathbb{F}_2[E]} \subseteq \langle K\rangle_{\mathbb{F}_2[E]}^\# \subseteq M_{\mathrm{run}}(K)^\#$. Thus certifying $E M_{\mathrm{run}}(K)^\# \subseteq M_{\mathrm{run}}(K)$ proves that the discriminant module of $\langle K\rangle_{\mathbb{F}_2[E]}$ is annihilated by $E^1$ (and when $\delta = 0$, $M_{\mathrm{run}}(K)$ is unimodular and equals $\langle K\rangle_{\mathbb{F}_2[E]}$).

To define the sampled lattice, separate the generator degrees by residue modulo six. Within each residue retain independent binary vectors at $E=1$ in order of increasing degree. A discarded vector of degree $a$ expands in selected vectors of degrees $b\le a$ in the same residue. Multiply each coefficient by $E^{(a-b)/6}$ to recover the homogeneous expansion. Let $r_j$ count the selected vectors of degree $j$ and let $\ell_j$ be the rank of the degree-$(j,-j)$ pairing at zero.

On every final sample the selected list has length $T$. The engine checks that its Gram matrix at $1$ is binary and invertible. For each nonzero entry with degrees $b_i,b_j$ it checks that $(b_i+b_j)/6$ is a nonnegative integer. Replacing that entry by $E^{(b_i+b_j)/6}$ gives an integral form with nonzero determinant. Bilinearity and the homogeneous expansions above recover the pairings on the entire list. This defines $M_{\mathrm{run}}$ independently of whether the generators have been realized geometrically. We check $E M_{\mathrm{run}}^\#\subseteq M_{\mathrm{run}}$ in two ways.

**(1)** `analyze_e_torsion` inverts the Gram matrix at $1$ to obtain dual vectors of degrees $-b_i$. In degree $j$, evaluation at $1$ identifies the homogeneous component with the span of the vectors whose degrees are at most $j$ and congruent to $j$ modulo six. To compute $\dim_{\mathbb{F}_2}(E^s Q)$, add the dual span at $j$ to the original span at $j+6s$ and sum the rank increments over $j$. The deficient rows give $\delta$ at $s=0$ and zero at $s=1$.

**(2)** Letting $b_1,\dots,b_T$ be the degrees of a homogeneous basis of $M_{\mathrm{run}}(K)$ and $S = \sum_{i=1}^T b_i = \sum_j j(r_j - \ell_j)$ (using symmetry $\ell_j = \ell_{-j}$ of specialized pairing ranks), a nonzero homogeneous Gram determinant over $\mathbb{F}_2[E]$ has degree $2S$ and therefore equals $E^{S/3}$ ($\deg E = 6$). Since there are $\delta = T - \ell$ nonunit invariant factors whose exponents sum to $S/3$, verifying $S = 3\delta$ independently forces every positive valuation to equal $1$.

### 2.3 The 107-Web Planar Manifest

Fullerenes are cyclically $5$-edge-connected planar cubic graphs whose faces are pentagons and hexagons. We enumerate all $92$ isomers through $C_{40}$ via a face-spiral search, checking distinct spherical maps and comparing the counts at each order with [11, Table 3]. For an independent recursive generation method see [10, Thm. 2.1, Sec. 4]. Table 1 records the $92$-fullerene census and the nanotube $C_{48}(D_{6d})$. On the five smallest fullerenes, our specialized pairing ranks agree with the lower bounds of Boozer [7, Table 2]: $\dim J^{\flat}(C_{20}) \ge 58$ ($T=60$), $\dim J^{\flat}(C_{24}) = 120$, $\dim J^{\flat}(C_{28}\#1) = 162$, $\dim J^{\flat}(C_{28}\#2) \ge 178$ ($T=180$), and $\dim J^{\flat}(C_{26}\#1) \ge 188$ ($T=192$). Theorems 5.8 and 5.6 give equality in the first and fourth bounds.

**Table 1**  One-variable pairing census for all $92$ fullerenes $C_{20}$–$C_{40}$ and the nanotube $C_{48}(D_{6d})$. Every deficient sampled lattice has discriminant module $\mathrm{SNF} = \delta\cdot E^1$ ($\dim Q = \delta$, $\dim EQ = 0$, and $S = 3\delta$). For $C_{40}\#38$–$\#40$ and $C_{48}(D_{6d})$, two-step transfers (`max_k2=100`) lift generic rank $r$ to $T$.

| Family | $n$ | Zero | $E^1$ | Deficit dist. | $T$ range | 2-step lifts $(\ell_1,r_1)\!\to\!(\ell_2,r_2)/T$ |
| --- | --- | --- | --- | --- | --- | --- |
| $C_{20}$–$C_{28}$ | $5$ | $2$ | $3$ | $\{2:2,\, 4:1\}$ | $60$–$192$ | none needed |
| $C_{30}$ | $3$ | $1$ | $2$ | $\{2:1,\, 4:1\}$ | $96$–$240$ | none needed |
| $C_{32}$ | $6$ | $0$ | $6$ | $\{2:3,\, 4:3\}$ | $180$–$468$ | none needed |
| $C_{34}$ | $6$ | $0$ | $6$ | $\{2:2,\, 4:4\}$ | $288$–$492$ | none needed |
| $C_{36}$ | $15$ | $6$ | $9$ | $\{2:4,\, 4:3,\, 6:1,\, 10:1\}$ | $342$–$912$ | $C_{36}\#15$: $(896,912)\!\to\!(902,912)/912$ |
| $C_{38}$ | $17$ | $1$ | $16$ | $\{2:7,\, 4:8,\, 6:1\}$ | $450$–$1098$ | $C_{38}\#16$: $(898,912)\!\to\!(908,912)/912$ |
| $C_{40}$ | $40$ | $6$ | $34$ | $\{2:19,\, 4:6,\, 6:5,\, 8:3,\, 10:1\}$ | $534$–$1680$ | $\#38$: $(1508,1524)\!\to\!(1530,1536)/1536$ |
|  |  |  |  |  |  | $\#39$: $(1594,1602)\!\to\!(1606,1608)/1608$ |
|  |  |  |  |  |  | $\#40$: $(1648,1668)\!\to\!(1672,1680)/1680$ |
| All $C_{20}$–$C_{40}$ | $92$ | $16$ | $76$ | $\{2:38,\,4:26,\,6:7,\,8:3,\,10:2\}$ | $60$–$1680$ | $5$ isomers lifted by 2-step I–H |
| $C_{48}(D_{6d})$ | $1$ | $0$ | $1$ | $\{24:1\}$ | $6336$ | $(6176,6240)\!\to\!(6312,6336)/6336$ |

To test whether pure $E^1$-torsion is specific to fullerenes, `jflat extra107` evaluates $4$ explicit girth-$5$ planar cubic webs containing heptagonal faces and $10$ planar connected sums ($2$-edge-cut $K_1 \#_2 K_2$ and $3$-edge-cut vertex-sum $K_1 \#_3 K_2$, with two-step cap $15$). All $14$ webs attain full generic rank $r=T$ and pure $E^1$-torsion (or zero deficit), bringing the documented planar manifest to $92 + 1 + 4 + 10 = 107$ runs ($17$ zero-deficit, $90$ pure $E^1$). The $4$ heptagon webs are obtained by single I–H moves from parent fullerenes $(N,T,e) = (32,264,7)$, $(34,384,15)$, $(36,552,23)$, and $(36,552,25)$ respectively (the index after `s` records spiral discovery order before sorting by $T$). For each of these four webs the program verifies girth $5$ by deleting each edge in turn and computing the shortest remaining path between its endpoints.

- `G32_288_s5e7` ($V=32$, one $7$-gon) has $T=\ell=288$, zero deficit.

- `G34_390_s1e15` ($V=34$, one $7$-gon) has $T=390$, $\ell=384$, $\mathrm{SNF}=6E^1$.

- `G36_588_s2e23` ($V=36$, one $7$-gon) has $T=588$, $\ell=586$, $\mathrm{SNF}=2E^1$.

- `G36_552_s2e25` ($V=36$, two $7$-gons) has $T=552$, $\ell=546$, $\mathrm{SNF}=6E^1$.

### 2.4 Finite Connected-Sum Measurements and Failure of Universal Extrapolation

Table 2 records all $10$ planar connected sums in our manifest. On every one of these $10$ inputs, all one-step I–H neighbors fail to reduce ($\ell_1 = r_1 = 0$), and two-step I–H transfers lift the sampled lattice to full generic rank $r_2 = T$ with strictly $E^1$-torsion.

**Table 2**  Exact two-step pairing ranks and deficits for all $10$ planar connected sums in the $107$-web manifest (all with $r_2 = T$ and pure $E^1$-torsion).

| Connected sum | $V$ | $T$ | $\ell_2$ | Deficit $\delta$ | $\mathrm{SNF}$ |
| --- | --- | --- | --- | --- | --- |
| $C_{20}\#_3 C_{20}$ | $38$ | $600$ | $558$ | $42$ | $42\,E^1$ |
| $C_{20}\#_2 C_{20}$ | $40$ | $1200$ | $1120$ | $80$ | $80\,E^1$ |
| $C_{20}\#_3 C_{24}$ | $42$ | $1200$ | $1160$ | $40$ | $40\,E^1$ |
| $C_{20}\#_2 C_{24}$ | $44$ | $2400$ | $2320$ | $80$ | $80\,E^1$ |
| $C_{20}\#_3 C_{26}\#1$ | $44$ | $1920$ | $1812$ | $108$ | $108\,E^1$ |
| $C_{20}\#_3 C_{28}\#1$ | $46$ | $1620$ | $1566$ | $54$ | $54\,E^1$ |
| $C_{20}\#_3 C_{28}\#2$ | $46$ | $1800$ | $1718$ | $82$ | $82\,E^1$ |
| $C_{20}\#_3 C_{30}\#1$ | $48$ | $960$ | $906$ | $54$ | $54\,E^1$ |
| $C_{20}\#_2 C_{30}\#1$ | $50$ | $1920$ | $1816$ | $104$ | $104\,E^1$ |
| $C_{20}\#_3 C_{34}\#4$ | $52$ | $3840$ | $3690$ | $150$ | $150\,E^1$ |

#### Remark 2.2 · Limits of the connected-sum formulas

For a two-edge sum the two cut ends in each factor have the same color, and for a three-edge sum the three ends have distinct colors. Indeed each color meets the cut with the parity of the number of vertices on that side. In the three-edge case the factor has lost one vertex, so all three counts are odd. Relabeling colors gives equal counts for the three single-color choices or the six ordered triples. Thus the two Tait counts are $T_1T_2/3$ and $T_1T_2/6$, respectively.

The rows of Table 2 agree numerically with the bilinear expressions $\delta(K_1\#_2 K_2) = (T_1 \delta_2 + T_2 \delta_1)/3$ and $\delta(K_1\#_3 K_2) = (T_1 \delta_2 + T_2 \delta_1)/6 + \delta_1 \delta_2/2$. Neither formula can hold universally under iteration. Iterating the vertex-sum expression on $n$ copies of $C_{20}$ ($T_1=60, \delta_1=2$) gives $T_n = 6\cdot 10^n$ and $\delta_{n+1} = 11 \delta_n + 2\cdot 10^n$, hence $\delta_n = 2(11^n - 10^n)$. At $n = 15$ this forces

$$
\delta_{15} = 6{,}354{,}496{,}338{,}831{,}302 > 6{,}000{,}000{,}000{,}000{,}000 = T_{15},
$$

contradicting $\ell = T - \delta \ge 0$. Likewise, iterating the edge-sum expression on $n$ copies of $C_{20}$ gives $\delta_n / T_n = n/30$, which exceeds $1$ at $n = 31$. Accordingly, we treat Table 2 strictly as finite empirical evidence for pure $E^1$-torsion under $2$- and $3$-edge cuts, with no universal recurrence claimed.

## 3 Three-Variable Equivariant Structure over $R = \mathbb{F}_2[E_1,E_2,E_3]$

### 3.1 Injective evaluation over $\mathbb{F}_{64}$

Give $R=\mathbb{F}_2[E_1,E_2,E_3]$ the grading $\deg E_k=2k$. For even $d\ge 0$ the monomials in $M_d=\{E_1^a E_2^b E_3^c : 2a+4b+6c=d\}$ form a basis of $R_d$ over $\mathbb{F}_2$. The negative and odd components vanish. We evaluate each monomial at $15$ triples $(x_0,x_1,x_2)\in\mathbb{F}_{64}^3$ with distinct coordinates and $D=E_1E_2+E_3\ne 0$. Writing the $15$ values in a binary basis gives a column of length $90$. The class `BinaryPolyCertifier` in `verify_jflat_theorems.py` checks that the resulting matrix $\mathcal E_d$ has rank $|M_d|$ for every even $d$ from $0$ to $42$, with $|M_{42}|=48$. Thus evaluation $R_d\to\mathbb{F}_{64}^{15}$ is injective in this range. A homogeneous identity of weighted degree at most $42$ holds in $R$ if it holds at all $15$ points.

### 3.2 Proof of Theorem 1.2

The calculation assumes homogeneous polynomial pairings for the transfer vectors. For regular foams this follows from Khovanov–Robert [19, Thm. 2.17, Prop. 2.20], and for homogeneous conical pairings from [20, Prop. 2.4]. The generic coloring space has dimension $T$ over the splitting field. The regular state space has the same generic rank by [19, Prop. 4.13].

For each of the five benchmark fullerenes $C_{20}\#1$, $C_{24}\#1$, $C_{30}\#1$, $C_{28}\#2(T_d)$, and $C_{26}\#1(D_{3h})$, we enumerate all one-step I–H transfer vectors ($28{,}776$ in total across the five graphs) and select a $T$-element basis $\{v_1,\dots,v_T\}$ of degrees $b_i = \deg v_i$ by greedy selection in increasing degree at $(1,\omega,\omega^2)$ (generating the free sublattice $F_0 = \bigoplus_{i=1}^T R v_i \subseteq M_1(K)$). Table 3 records the exact vector counts, degree sums $2\sum_i b_i = 6\delta$, maximum cleared degrees, and witness/pivot indices.

**Table 3**  Three-variable certification summary across all $28{,}776$ one-step transfer vectors on the five benchmark fullerenes (zero-indexed witness IDs and basis pivot IDs as in `verify_jflat_theorems.py`).

| Fullerene $(N,T)$ | 1-step vecs | $2\sum b_i$ | $\delta$ | Max deg | Witness / pivot ID for $u_{d_s}$ |
| --- | --- | --- | --- | --- | --- |
| $C_{20}\#1$ $(20,60)$ | $2{,}160$ | $12$ | $2$ | $20$ | $d=-3$: witness $19$ / pivot $49$ |
| $C_{24}\#1$ $(24,120)$ | $4{,}896$ | $0$ | $0$ | $12$ | none (free of rank $120$) |
| $C_{30}\#1$ $(30,96)$ | $5{,}880$ | $12$ | $2$ | $22$ | $d=-4$: witness $61$ / pivot $70$ |
| $C_{28}\#2$ $(28,180)$ | $8{,}496$ | $12$ | $2$ | $26$ | $d=-5$: witness $1129$ / pivot $112$ |
| $C_{26}\#1$ $(26,192)$ | $7{,}344$ | $24$ | $4$ | $36$ | $d=-5$: $985$/$95$; $d=-3$: $43$/$154$ |

**Proof of Theorem 1.2**

Write $P = E_1^2+E_2$ and $D = E_1E_2+E_3$.

*Step 1 (Determinant and generic basis).* The Gram matrix $G_R(F_0)$ has entries in $R$ of degree $b_i+b_j$, so $\det G_R(F_0)$ is homogeneous of degree $2\sum_{i=1}^T b_i$. In every case the verifier asserts the exact equality $2\sum_i b_i = 6\delta$ ($\le 24$) and checks $\det G_R(F_0) = D^\delta$ at all $15$ points. By injectivity of $\mathcal{E}_{6\delta}$, $\det G_R(F_0) = D^\delta \neq 0$ in $R$, so $\{v_1,\dots,v_T\}$ spans the coloring space over the splitting field. Since the Gram entries and all test pairings lie in $R$, the coordinates of every transfer vector belong to $\operatorname{Frac}(R)$. This gives a basis of the generic sampled space over $\operatorname{Frac}(R)$. For $C_{24}\#1$, $\delta=0$ gives $\det G_R(F_0)=1$, and checking all $4{,}896$ one-step vectors confirms $c_i(w) \in R_{\deg w - b_i}$ for every $i$, proving $M_1(C_{24}\#1) = F_0$.

*Step 2 (Cleared-degree certification of both inclusions).* For any one-step vector $w$ of degree $a$, Cramer's rule yields $c_i(w) = A_i / D^\delta$ with $A_i \in R_{a - b_i + 6\delta}$. On each deficient benchmark we take the $m = \delta/2$ explicit one-step witnesses $w_s$ of degree $d_s + 4$ in Table 3 and fix the polynomial decomposition

$$
D c_i(w_s) = P q_i^{(s)} + D f_{si}, \qquad
q_i^{(s)} \in R_{d_s + 6 - b_i}, \qquad f_{si} \in R_{d_s + 4 - b_i}
$$

selected by `verify_jflat_theorems.py` (clearing denominators by $D^{\delta-1}$ gives a polynomial identity of degree $d_s + 4 - b_i + 6\delta$ certified at all $15$ points). Setting $Q_s = \sum_{i=1}^T q_i^{(s)} v_i \in F_0$ and $u_s = D^{-1} Q_s$ yields $w_s = P u_s + \sum_i f_{si} v_i$, witnessing $P u_s \in M_1(K)$ (any other decomposition changes $q_i^{(s)}$ by a multiple of $D$, hence changes $u_s$ by an element of $F_0$). Checking $D \cdot \bigl((G_R q^{(s)})_j / D - \rho_j^{(s)}\bigr) = 0$ for the interpolated dual pairings $\rho_j^{(s)} \in R_{b_j + d_s}$ at all $15$ points certifies the polynomial identity of degree $b_j + d_s + 6$ for every $j$, proving $u_s \in F_0^\#$. For every one-step vector $w$, extracting $h_s \in R_{a - d_s - 4}$ from the pivot coordinates and checking the coordinate remainder $r_i \in R_{a - b_i}$ at all $15$ points certifies the cleared polynomial identity

$$
A_i - P D^{\delta-1} \sum_s h_s q_i^{(s)} - D^\delta r_i = 0
$$

of weighted degree $a - b_i + 6\delta \le 36$ (including when $a - b_i < 0$ and $r_i = 0$), because $D \neq 0$ at every evaluation point. This certifies both inclusions of $M_1(K) = F_0 + \sum_s P R u_s$.

*Step 3 (Pivot replacement, integrality, and reflexivity).* For each $s$, the verifier confirms that the pivot coordinate of $Q_s = D u_s$ equals $1$. On $C_{26}\#1$ ($m=2$), the $2\times 2$ pivot submatrix of $(Q_1, Q_2)$ ordered by increasing $\deg u_s$ is unitriangular (the degree-$(-5)$ numerator has coefficient $0$ in the degree-$(-3)$ pivot row $154$). Hence replacing the $m$ pivot basis vectors by $\{Q_s\}$ yields another $R$-basis of $F_0$. Letting $B$ be the free $R$-span of the remaining $T-m$ basis vectors and setting $F_1 = F_0 + \sum_s R u_s$, we obtain simultaneous direct-sum decompositions

$$
F_0 = B \oplus \bigoplus_{s=1}^m R Q_s, \qquad
F_1 = B \oplus \bigoplus_{s=1}^m R u_s, \qquad
M_1(K) = B \oplus \bigoplus_{s=1}^m I u_s.
$$

This directly proves that $F_1$ is free of rank $T$ over $R$ and that $F_1 / M_1(K) \cong \bigoplus_{s=1}^m (R/I) u_{d_s}$.

Finally, each $u_s$ pairs integrally with $F_0$ by Step 2. For any $s, t$, let $x = \langle u_s, u_t\rangle \in \operatorname{Frac}(R)$. Then $D x = \langle u_s, Q_t\rangle \in R$ since $Q_t \in F_0$, and $P^2 x = \langle P u_s, P u_t\rangle \in R$ since $P u_s, P u_t \in M_1(K)$. Because $D$ and $P^2$ are coprime in the UFD $R$, it follows that $x \in R$, so $F_1$ is integral. Replacing $m = \delta/2$ columns and their dual rows divides the Gram determinant by $D^{2m}$, giving $\det G_R(F_1) = D^{\delta - 2m} = 1$, hence $F_1 = F_1^\#$ is unimodular. Under the triangular change of variables $(E_1,E_2,E_3) \mapsto (E_1, P, D)$, the ideal $I = (P,D)$ has height $2$, so $\{z \in \operatorname{Frac}(R) : z I \subseteq R\} = R$. Dualizing $M_1(K) = B \oplus \bigoplus_s I u_s$ therefore yields $M_1(K)^\# = F_1^\# = F_1$, and hence $M_1(K)^{\#\#} = F_1$.

∎

#### Remark 3.1 · Automorphism action on $F_1/M_1(K)$

Consider graded $R$-linear symmetries preserving the realization. In the single-summand cases $C_{20}\#1$, $C_{30}\#1$ and $C_{28}\#2(T_d)$ the lowest graded piece is a line over $\mathbb{F}_2$. Every symmetry fixes its unique nonzero vector $[u_{d_0}]$. The same reasoning fixes $[u_{-5}]$ on $C_{26}\#1(D_{3h})$. In degree $-3$ the quotient has basis $[E_1u_{-5}],[u_{-3}]$, so the dimension argument alone no longer suffices. The orientation-preserving group of order six fixes the two homogeneous classes $A,B$ individually, and the full group of order twelve acts transitively on them. Section 4 identifies $[C^+(A)]=[C^+(B)]=[u_{-3}]$. Every symmetry permuting the cones therefore fixes this generator as well and acts trivially on the whole quotient.

## 4 Conical Foams and Kempe Homogeneity

Following Khovanov and Robert [20, Sec. 2.1–2.3], a *direct boundary cone* $C^+(\kappa)$ over a homogeneous Kempe equivalence class $\kappa \subseteq \mathrm{Tait}(K)$ (with constant total bicolored cycle count $d(c) = d_{01}(c)+d_{02}(c)+d_{12}(c)$) is the normalized vector with coordinate

$$
C^+(\kappa)_c = \mathbf{1}_{c \in \kappa} \prod_{0 \le i < j \le 2} (x_i + x_j)^{-d_{ij}(c)/2}.
\tag{3}
$$

A class with varying total cycle count does not produce a homogeneous cone of the form (3). For the homogeneous classes considered below on $C_{20}\#1$ and $C_{26}\#1$ ($d_{01}=d_{02}=d_{12}=1$), (3) simplifies to $\mathbf{1}_{c\in\kappa} D^{-1/2}$ of degree $-3$. For $C_{28}\#2(T_d)$ ($d=6$), it has degree $-6$.

**Proof of Theorem 1.3**

The Kempe census in `jflat kempe` enumerates all $92$ fullerenes through $C_{40}$ ($63{,}660$ labeled Tait colorings across $484$ Kempe classes) and partitions their Tait colorings into Kempe classes. Exactly $69$ fullerenes have at least one class of constant $d$ (weakly homogeneous), $2$ have every class of constant $d$ (semi-homogeneous), $2$ have globally constant $d$ ($C_{20}\#1$, with $10$ classes of size $6$ and $d=3$, and $C_{30}\#1$, with $8$ classes of size $12$ and $d=4$, on which $\mathrm{Aut}(C_{30}\#1)$ acts in two orbits of size $4$), and $1$ is Kempe-small ($C_{20}\#1$). In particular, the existence question of Khovanov–Robert [20, Sec. 4] for a semi-homogeneous web that is not homogeneous has no fullerene example through $40$ vertices.

To check membership in $F_0$, first pair the vector in question with the $F_0$ basis. For a homogeneous vector of degree $a$, Cramer's rule in Section 3 gives a numerator of weight $a-b_i+6\delta$ after multiplication of coordinate $i$ by $D^\delta$. In the checks below these weights are at most $36$. Thus the injectivity test applies to the cleared polynomials even though individual coloring coordinates may contain square roots.

*Dodecahedron $C_{20}\#1$.* Building on the conical dodecahedron analysis of Khovanov–Robert [20, Prop. 1.1, Sec. 3.2] (which describes two rotation orbits of $15$ Hamiltonian cycles), our verifier directly computes the automorphism actions on the $10$ Kempe classes: $\mathrm{Aut}^+(C_{20})$ (order $60$) acts in *two orbits of size $5$*, while the full symmetry group $I_h$ (order $120$) acts transitively, with single-class stabilizer of order $12$ ($A_4$: element counts $1, 3, 8$ in orders $1, 2, 3$). Across all $15$ certified $\mathbb{F}_{64}$ points, `verify_jflat_theorems.py` verifies:

**(1)** $C^+(\kappa_j) - C^+(\kappa_0) \in F_0$ ($1 \le j \le 9$), $D C^+(\kappa_0) \in F_0$, and $C^+(\kappa_0) - u_{-3} \in F_0$ (equivalently $w_{19} - P C^+(\kappa_0) \in F_0$ and $D(C^+(\kappa_0)-u_{-3}) \in F_0$, so coprime denominator clearing gives $C^+(\kappa_0) \equiv u_{-3} \pmod{F_0}$). Equality of all $10$ classes already yields invariance under every symmetry preserving $M_1$ and permuting the cones.

**(2)** Summing all $10$ cones gives $[\sum_{j=0}^9 C^+(\kappa_j)] = 10[u_{-3}] = 0$ in characteristic $2$, certified directly as $\sum_{j=0}^9 C^+(\kappa_j) \in F_{0,(-3)}$ (a nonzero vector in $F_{0,(-3)}$, since the $10$ supports partition $\mathrm{Tait}(C_{20})$).

**(3)** Every one of the $9$ degree-$(-3)$ basis vectors of $F_0$ equals a fixed sum of two cones $C^+(\kappa_a) + C^+(\kappa_b)$ across all $15$ evaluation points.

**(4)** By edge-transitivity of $\mathrm{Aut}^+(C_{20})$, we test all $30$ second edges after an initial I–H move (the reverse edge returns to $C_{20}$ and supplies no basis, and the remaining $29$ yield $2{,}196$ two-step vectors with degree distribution $(68,18,330,54,592,72,592,54,330,18,68)$ across degrees $-3$ through $7$). Checking every coordinate of every vector against $F_0 + P R u_{-3}$ across all $15$ points ($131{,}760$ scalar coordinates, max cleared degree $7-(-3)+12=22$) certifies that all $2{,}196$ two-step vectors lie in $M_1(C_{20})$. (Conceptually, every first I–H neighbor of $C_{20}$ is reducible, so once its reduction basis is identified over $R$ via [19, Props. 3.12–3.15, Sec. 4.4], any regular state from a second step already lies in that basis and maps into $M_1(C_{20})$.)

*Counterexample and quotient class on $C_{26}\#1(D_{3h})$.* In the ordered coloring basis used by `verify_jflat_theorems.py` ($T=192$), the two homogeneous degree-$(-3)$ Kempe classes have supports

$$
A = \{22, 60, 65, 126, 131, 169\}, \qquad
B = \{25, 63, 64, 127, 128, 166\},
$$

each with $(d_{01},d_{02},d_{12})=(1,1,1)$. At the specialization $(1,\omega,\omega^2)$ ($E_1=E_2=0, D=1$), the only lower generator degree in $M_1(C_{26}\#1)$ is $-5$, and any degree-$2$ multiplier in $R_2 = \mathbb{F}_2 E_1$ vanishes there. Hence the $654$ one-step vectors of degree $-3$ span the entire degree-$(-3)$ image of $M_1$ at $(1,\omega,\omega^2)$, with rank $31$. Adjoining $A$ alone, $B$ alone, or both raises the rank to $32$, whereas adjoining $A+B$ alone keeps the rank at $31$. Explicitly, setting $s_U(v) = \sum_{i\in U} v_i$ for

$$
U = \{2,3,22,25\},\quad
V = \{1,5,6,7,12,13,15,16\},\quad
W = \{0,4,10,11,23,24,26,27\},
$$

the $20$-coordinate linear functional $\lambda(v) = s_U(v) + \omega s_V(v) + \omega^2 s_W(v)$ vanishes identically on all $654$ degree-$(-3)$ one-step vectors while evaluating to $1$ on both $C^+(A)$ and $C^+(B)$. Thus neither cone lies in $F_0$ or $M_1$. Across all $15$ certified $\mathbb{F}_{64}$ points, `verify_jflat_theorems.py` certifies $C^+(A) - u_{-3} \in F_0$ and $C^+(B) - u_{-3} \in F_0$, hence $C^+(A) \equiv C^+(B) \equiv u_{-3} \pmod{F_0}$ (unique among $a u_{-3} + b E_1 u_{-5}$ by the direct sum in Theorem 1.2, since $E_1 \neq 0$ in $R/I$) and $C^+(A)+C^+(B) \in F_0$.

*Homogeneous cone on $C_{28}\#2(T_d)$.* The unique homogeneous Kempe class of $C_{28}\#2(T_d)$ has size $120$ and total cycle count $d=6$. Evaluating (3) across all $15$ certified points confirms $C^+(\kappa) \in F_0$ (this concerns homogeneous classes only and does not rule out conical foams with interior singularities).

∎

## 5 Four-Periodic Complexes, Zero-Drop Obstructions, and Edge Dependence

### 5.1 Setup, Smoothing Order, and Local Transfer Weights

![C30 #2 · W4](assets/marked-webs.svg)

**Figure 1**  The two marked webs with the endpoints of the chosen edge filled. Left, $C_{30}\#2$ with engine vertices $7,8$ and zero-based edge $14$. Right, $W_4$ with notebook vertices $2,3$ and edge $e_4$. Reading counterclockwise after the marked edge at each endpoint gives the port labels $(2,14,16,17)$ and $(1,12,13,5)$, respectively, using one-based edge labels in both drawings.

Fix an edge $e=(u,v)$ of a planar cubic web $L_0$ and read the counterclockwise triples $(e,a,b)$ at $u$ and $(e,c,d)$ at $v$. Figure 1 shows our two marked examples. Following Boozer [8, Fig. 1 and eqs. (2)–(3)], we form the four-periodic sequence

$$
L_0 \xrightarrow{\;d_0\;} L_1 \xrightarrow{\;d_1\;} K_0 \xrightarrow{\;d_2\;} K_1 \xrightarrow{\;d_3\;} L_0,
$$

Here $L_1$ is the I–H move, $K_0$ joins $(a,b)$ and $(c,d)$, and $K_1$ joins $(a,d)$ and $(c,b)$. The arrows are the I–H cobordism, unzip, saddle and zip of [19, Sec. 4.3, Fig. 22]. We keep the same cyclic order when we identify the exterior of the four diagrams.

#### Exactness on colorings

An exterior coloring at a trivalent corner determines the central color uniquely. At a smoothing it must agree on each merged pair. Testing these requirements gives the following exhaustive list, where $i\ne j$ and $(x_0,x_1,x_2)=(1,\omega,\omega^2)$.

| Colors on $(a,b,c,d)$ | Corners and arrow | Degree | Multiplier at $E=1$ |
| --- | --- | --- | --- |
| $(i,j,i,j)$ | $L_0\to L_1$ | 1 | $\sqrt{x_i+x_j}$ |
| $(i,i,j,j)$ | $L_1\to K_0$ | 1 | $\sqrt{x_i+x_j}$ |
| $(i,i,i,i)$ | $K_0\to K_1$ | 2 | $x_i$ |
| $(i,j,j,i)$ | $K_1\to L_0$ | 1 | $\sqrt{x_i+x_j}$ |

For the three degree-one arrows the only nonzero Euler increment is $\Delta_{ij}=-1$. For the saddle the two increments $\Delta_{ih}$ with $h\ne i$ are $-1$, and $\sqrt{\prod_{h\ne i}(x_i+x_h)}=x_i$ at these roots. Each exterior coloring that extends therefore contributes a two-term complex of one-dimensional spaces with an invertible arrow. Their direct sum is exact and the rank of each arrow counts its exterior colorings.

#### From the coloring calculation to the polynomial maps

Let $S=\mathbb{F}_2[E]$ with $\deg E=6$. At each corner suppose the sampled homogeneous Gram and image pairings have the prescribed degrees over $S$ and agree at $1$ with the coloring calculation. Suppose also that the Gram rank at $0$ equals the Tait count $T_i$. From a redundant list choose representatives of a basis modulo the radical at zero. Their principal Gram matrix $G_i$ is nonsingular there. Every term of its determinant has degree twice the sum of the chosen degrees. Its nonzero constant term thus forces $\det G_i=1$. In particular the $T_i$ coloring vectors at $1$ form a basis over the splitting field.

Let $P_i$ pair the images of the chosen source vectors with the chosen target vectors, with target tests indexing rows. Then $D_i=G_{i+1}^{-1}P_i$ is the coordinate matrix. Write $a_k$ for the degree of source vector $k$, $b_j$ for the degree of target vector $j$ and $s_i$ for the arrow degree. The only possible nonzero entries are

$$
(P_i)_{jk}=E^{(a_k+s_i+b_j)/6}, \qquad
(D_i)_{jk}=E^{(a_k+s_i-b_j)/6}.
$$

A negative or nonintegral exponent forces a zero entry. The second formula follows by grading the inverse Gram matrix, or by Cramer's rule. At $1$ these binary coordinate matrices give the coloring maps after extending scalars, so their ranks already give exactness over $\mathbb{F}_2$. In a product $D_{i+1}D_i$ the intermediate degree cancels from the exponent. Each entry is homogeneous and vanishes at $1$, hence vanishes in $S$. At zero, a nonzero coordinate requires $b_j=a_k+s_i$, while a nonzero pairing requires $b_j=-(a_k+s_i)$. Writing $r_i(t)=\mathrm{rank} D_i(t)$ gives

$$
r_{i-1}(1)+r_i(1)=T_i,\qquad
\dim_{\mathbb{F}_2} H_i(0)=T_i-r_{i-1}(0)-r_i(0).
$$

#### Passage to ordinary states

For regular half-foams with the stated closed evaluation and gluing rules, the one-variable state lattice is free of rank $T_i$ by [19, Prop. 4.18]. The chosen unimodular lattice has full rank and contains every state pairing integrally with it, so it is the whole lattice. Reduction modulo $E$ gives the ordinary basis because the reduced form is nondegenerate. The same argument for ordinary maps needs the gluing rule only for the selected images against the chosen tests. Proposition 5.1 verifies this geometric application at the marked edge of $C_{30}\#2$. We retain the transfer interpretation on the other census rows.

### 5.2 Complete Zero-Deficit Census Through $C_{36}$ and Edge-Dependent Homology

Table 1 identifies exactly *nine* zero-deficit fullerenes through $36$ vertices: $C_{24}\#1$, $C_{28}\#1$, $C_{30}\#2$, $C_{36}\#3$, $C_{36}\#6$, $C_{36}\#7$, $C_{36}\#8$, $C_{36}\#12$, and $C_{36}\#14$ ($T=888$). In `jflat squares all extend`, we sweep all $293$ $\mathrm{Aut}^+$-orbits of edges across all nine graphs, resolving any irreducible neighbor corner whose one-step pairing already saturates $T_i$ (leaving the remaining $90$ undecided orbits open). Exactly $203$ of $293$ orbits resolve to four saturated corners, realizing four homology profiles whose exact graded basis degrees (each of multiplicity $1$) are:

| Resolved orbits | $H(L_0)$ | $H(L_1)$ | $H(K_0)$ | $H(K_1)$ |
| --- | --- | --- | --- | --- |
| $142$ | — | — | — | — |
| $49$ | — | $3,4$ | $-2,-1,0,1$ | $-4,-3$ |
| $10$ | $-4,-3$ | — | $3,4$ | $-1,0,1,2$ |
| $2$ | $3,4$ | $-2,-1,0,1$ | $-5,-4$ | — |

In particular, the $10$-count profile $(2,0,2,4)$ and the $2$-count profile $(2,4,2,0)$ differ in grading as well as in position. On $C_{36}\#14$ ($T=888$), $6$ of $10$ $\mathrm{Aut}^+$-edge orbits resolve (edges $1,2,3,7,15,16$, while $0,4,5,6$ remain open), all six giving $(0,2,4,2)$.

Table 4 lists representative zero-drop violations of (1) together with examples of edge-dependent homology on $C_{36}\#7$, $C_{36}\#8$, and $C_{36}\#12$ (including both occurrences of $(2,4,2,0)$: $C_{36}\#7$ edge $2$ and $C_{36}\#12$ edge $44$). Every one of the $11$ rows in Table 4 is independently verified in `verify_jflat_theorems.py --with-engine ./jflat`, which rebuilds all four corners with reversed vertex numbering, works in unweighted coordinates, verifies full specialized Gram rank at each corner, asserts $d_{i+1}d_i = 0$ at $E=1$ and $E=0$ with nonnegative integral $E$-exponents, and asserts the exact corner dimensions, $E=0$ ranks, and homology vector $H$.

**Table 4**  Zero-drop four-periodic transfer complexes violating opposite-corner equality (1) and demonstrating edge-dependent homology on $C_{36}\#7$, $C_{36}\#8$, and $C_{36}\#12$. All $11$ rows are asserted directly in `verify_jflat_theorems.py --with-engine ./jflat`.

| Fullerene | $T$ | Edge | Corner dims $(T_0,T_1,T_2,T_3)$ | $E=0$ ranks $(r_0,r_1,r_2,r_3)$ | $H = (h_0,h_1,h_2,h_3)$ |
| --- | --- | --- | --- | --- | --- |
| $C_{30}\#2$ | $132$ | $14$ | $(132,222,204,114)$ | $(78,142,58,54)$ | $(0,2,4,2)$ |
| $C_{36}\#6$ | $432$ | $0$ | $(432,522,384,294)$ | $(246,274,106,186)$ | $(0,2,4,2)$ |
| $C_{36}\#14$ | $888$ | $1$ | $(888,1260,654,282)$ | $(672,586,64,216)$ | $(0,2,4,2)$ |
| $C_{36}\#7$ | $456$ | $6$ | $(456,330,348,474)$ | $(150,180,166,304)$ | $(2,0,2,4)$ |
| $C_{36}\#7$ | $456$ | $2$ | $(456,996,672,132)$ | $(418,574,96,36)$ | $(2,4,2,0)$ |
| $C_{36}\#7$ | $456$ | $9$ | $(456,504,354,306)$ | $(252,252,102,204)$ | $(0,0,0,0)$ |
| $C_{36}\#8$ | $462$ | $42$ | $(462,432,354,384)$ | $(210,222,130,250)$ | $(2,0,2,4)$ |
| $C_{36}\#8$ | $462$ | $0$ | $(462,510,336,288)$ | $(264,246,90,198)$ | $(0,0,0,0)$ |
| $C_{36}\#12$ | $564$ | $29$ | $(564,408,294,450)$ | $(240,168,124,322)$ | $(2,0,2,4)$ |
| $C_{36}\#12$ | $564$ | $44$ | $(564,1212,780,132)$ | $(526,682,96,36)$ | $(2,4,2,0)$ |
| $C_{36}\#12$ | $564$ | $0$ | $(564,558,354,360)$ | $(306,252,102,258)$ | $(0,0,0,0)$ |

#### Proposition 5.1 · Embedded Regular Realization and Direct Closed-Pairing Witness on $C_{30}\#2$

Consider a planar cubic web with a completed path of the following moves. At $L_0$ first smooth an edge between distinct vertices, reversing a zip. At each corner use simple facial bigon, triangle or square reductions. Require connected loopless spherical rotation systems until the last move produces a single circle, with no detached circles at intermediate steps. Reversing such a path gives an ordinary embedded PL half-foam in the category of Khovanov–Robert [19, Sec. 3.1, Figs. 18–21]. Its coordinate at each top Tait coloring vanishes if a local constraint fails and otherwise equals the weight of its unique extension. For $C_{30}\#2$ at edge $14$ (edge $(7,8)$ in the engine rotation system), the four cobordisms of [19, Fig. 22] give the following data.

| Corner | Completed disk paths | Dotted words | Ordinary Gram rank ($=T$) | Outgoing rank |
| --- | --- | --- | --- | --- |
| $L_0$ | $377$ | $4{,}968$ | $132$ | $78$ |
| $L_1$ | $16$ | $222$ | $222$ | $142$ |
| $K_0$ | $14$ | $204$ | $204$ | $58$ |
| $K_1$ | $8$ | $114$ | $114$ | $54$ |

All four ordinary Gram matrices attain their Tait upper bounds, all four consecutive compositions vanish in the resulting full ordinary bases, and the ordinary four-periodic homology is

$$
(h_0, h_1, h_2, h_3) = (0, 2, 4, 2)
$$

(in degrees $\emptyset$ at $L_0$, $\{3,4\}$ at $L_1$, $\{-2,-1,0,1\}$ at $K_0$, and $\{-4,-3\}$ at $K_1$). Since $h_0 = 0 \neq 4 = h_2$ violates Kronheimer–Mrowka [21, diagram (21), Lemmas 10.2–10.3], no natural isomorphism intertwines $J^{\flat}$ and $J^{\sharp}$ on this planar cobordism category.

**Proof**

Fix the orientation of the sphere so that the cyclic orders of the drawing agree with the rotation table. At a facial step the distinct rim edges $r_i$ and distinct vertices with cyclic triples $(r_{i-1},x_i,r_i)$ give a simple polygonal circle. Its two closed sides are PL disks by the polygonal Schönflies theorem [3, Theorems 0.11.2 and 0.11.4]. To use the planar statement, puncture the sphere away from the rim and use a PL chart on the punctured sphere. The compactly supported change of coordinates extends across the puncture. This also treats an exterior face.

The incoming and outgoing directions at consecutive corners orient the circle. The order $(r_{i-1},x_i,r_i)$ places every exterior stub $x_i$ on the same side. Choose the opposite disk. Any part of the graph in its interior would have to reach the rim by connectedness. Its first contact would be a vertex with a stub entering this disk, contrary to the cyclic order. The disk can therefore be enlarged locally at the corners to include short stubs.

For the initial smoothing, take a thin PL rectangle about the chosen edge. The edge is a collapsible subpolyhedron of the surface, so its regular neighborhood is a disk [5, Theorem 2.11]. To fix the four ports, subdivide the edge at its bends and take disjoint small vertex disks joined by narrow strips along the intervening segments, as in the disk and ribbon description of an embedded graph [4]. At each endpoint use the two other incident rays as the short side of a half-disk containing the edge germ. Subdivide the fan at that germ. Map the two sectors linearly on a common subdivision to the two halves of the end of a rectangle. At each bend the two edge germs split its vertex disk into two sectors, which extend the adjacent strips. The pieces run along an interval, so we may match their transverse coordinates successively. Finiteness and embeddedness allow all pieces to avoid the remaining edges and marked vertices.

In coordinates $[0,1]\times[-1,1]$ the edge runs along $t=0$. For cyclic triples $(e,a,b)$ and $(e,c,d)$ the sides $t=1$ and $t=-1$ join $a$ to $d$ and $b$ to $c$, respectively. The two closed half-rectangles meet exactly along $e$. We cut at the four corners, indexing a stub by its edge and its endpoint. If one edge supplies two ports, the cuts leave a single intervening subarc. Splice the adjacent ports and carry the identifications of exterior edges through the splice. We check the rotation system and circle count after each move.

The Lean construction uses two elementary properties of triangulated disks. Every triangulated disk admits a shelling. In this order we attach each successive triangle along one edge or two adjacent edges [1, §3.4], [6, §4.1]. The link of an interior point is a circle, and the link of a boundary point is an interval in the surface link. Indeed, subdivide at the point and read the incident triangles in cyclic order. At the boundary the incident triangles in the disk form one consecutive block. Intersecting their cones with the unit octahedron gives polygonal arcs after subdivision along coordinate planes. Lean takes these disk facts, oriented PL separation and the adapted rectangle as geometric inputs. It constructs the marked link charts, the face panels and the smoothing on the prescribed drawing.

Read the path backwards using one concentric sphere collar per move in a $3$-ball and the product outside each support. A disk fills the final circle, with $0,1,2$ dots. Use three pages along a seam for a bigon with $0,1$ dot on the chosen cap, and a cone on $K_4$ for a triangle. For a square push two seams into disjoint collars of the two boundary bigons, span the intervening quadrilateral by a transverse disk and attach the continued and cap pages [19, Figs. 18–21]. To recover the prescribed planar boundary, take a disk on the outer sphere containing the web. Map it to the top disk of a solid cylinder, extend the boundary identification over the ball by coning and straighten the collar. Reflection across the top gives the required closed extension.

A top coloring fixes every merged strand, triangle, cap and terminal disk if the port equalities, equality of the two transverse rim colors and distinct triangle colors hold. The middle patches are the ordinary I–H cone on $K_4$, the unzip and zip on theta boundaries with one seam, and the saddle disk [19, Fig. 22]. For a two-color restriction retaining $m$ exterior ends the middle surface is a disk when $m>0$ and empty otherwise. Its Euler increment is $\mathbf{1}_{m>0}-m/2$, giving the weights of Section 5.1.

For $C_{30}\#2$ the zero-based engine edge $14$ has internal label $15$ with cyclic ports $(2,14,16,17)$. The verifier checks all $377+16+14+8$ paths, orders their dotted words by degree, and keeps the successive independent vectors at $y=(1,59,58)$ in $\mathbb{F}_{64}$. For these selected words, only total degree zero can contribute a constant term. By [19, Thm. 2.17, Props. 2.20 and 3.8] these entries are binary constants before evaluation. We check them at $x=(2,48,17)$ and $y$, both for the Gram forms and for images paired with target tests.

There is also a direct polynomial check of these constants. For every surviving coloring sum, multiply by

$$
\prod_{0\le i<j\le 2}(x_i+x_j)^{16}.
$$

The program checks that the glued two-color Euler characteristics are even and that every resulting exponent is nonnegative. On the selected $C_{30}\#2$ Gram and image matrices it expands $29{,}602$ degree-zero entries in $\mathbb{F}_2[x_0,x_1,x_2]$. Each numerator is zero or the clearing factor itself. All $146{,}754$ entries of negative or odd degree have zero numerator. Positive even degree contributes no constant by polynomiality.

For any corner, the one-variable state space is free of rank $T$ by [19, Prop. 4.18]. The zero-parameter pairing on the free span of half-foams pulls back from the reduction of this rank-$T$ form. Taking the radical quotient thus gives ordinary dimension at most $T$. The measured Gram ranks $(132,222,204,114)$ attain these bounds, so the selected words give ordinary bases. With tests indexing rows and sources indexing columns, solve $G_{j+1}d_j=P_j$ for the closed image pairings $P_j$. Each $G_{j+1}$ is invertible, the resulting ranks are $(78,142,58,54)$ and all four consecutive products vanish. Subtracting incoming and outgoing ranks in each degree gives the stated homology. A natural isomorphism on this category would identify the four-term diagrams and preserve their homology dimensions.

∎

#### Remark 5.2 · Smith pivots and scope on other irreducible corners

Write $(a,b,e)$ for a nonunit Smith pivot $E^e$ from source degree $a$ to target degree $b$. The three rows with homology $(0,2,4,2)$ in Table 4 have the same pivots. For $d_1$ they are $(3,-2,1)$ and $(4,-1,1)$. For $d_2$ they are $(0,-4,1)$ and $(1,-3,1)$. On $C_{36}\#7$ at edge $6$, $d_2$ has $(3,-1,1)$ and $(4,0,1)$, and $d_3$ has $(1,-4,1)$ and $(2,-3,1)$. Proposition 5.1 establishes the ordinary geometric complex for $C_{30}\#2$ at edge $14$ without asserting a difference of state dimensions on this web. The remaining $202$ resolved orbits have transfer calculations. Extending the direct closed-pairing proof to them remains open.

### 5.3 The ordinary dimension of $W_4$ and its marked complex

Boozer [8, Table 1 and Secs. 3.1–3.3] considers $W_4=C_{28}(T_d)$, with $180$ Tait colorings and a specialized pairing of rank $178$. Case 1 gives ordinary dimension $178$. Cases 2 and 3 give dimension $180$, with an additional generator in degree $-1$ or $-5$, respectively. The published article and the preprint [9] give the same three cases. We compare the marked calculation with the saved computations linked in [8, Ref. 2].

**Degree $-1$ in Theorem 1.4(3)**

*First argument (graded submodule).* Assume a common graded realization $M_1 \subseteq A \subseteq M_1^\# = F_1 = F_0 + R u_{-5}$ for the regular state space $A = \langle C_{28}(T_d)\rangle_R$, with $F_1$ integral (Theorem 1.2). Then $A/M_1$ is a graded submodule of $F_1/M_1 \cong (R/I) u_{-5} = \mathbb{F}_2[E_1] u_{-5}$, so $A/M_1$ is $0$ or $(E_1^k) u_{-5}$ ($k \ge 0$). Any $y \in A_{-1}$ has the form $y = f_0 + q u_{-5}$ with $f_0 \in F_{0,(-1)}$ and $q \in R_4 = \operatorname{span}_{\mathbb{F}_2}\{E_1^2, E_2\}$, so $\langle y - f_0, z\rangle = q \langle u_{-5}, z\rangle \in (E_1, E_2)$ for all $z \in A$. Thus every class of the specialized radical quotient of $A$ in degree $-1$ is represented by the $19$ degree-$(-1)$ generators of $F_0$, whose degree-$(-1,+1)$ pairing block has rank $19$.

*Second argument (two-point evaluation).* On the marked $W_4$ web in Remark 5.3, Proposition 5.1 realizes all $294$ completed $L_0$ paths as regular half-foams. They give $4{,}248$ dotted words, including six of degree $8$. The verifier checks the two-point argument directly on these paths and compares all four lists of vectors with those used for the one-variable calculation. The separate dart implementation evaluates $4{,}242$ words in degrees $-6$ through $6$. The formulas of [19, Thm. 2.17, Prop. 2.20, Prop. 3.8, eq. (13)] apply to arbitrary ordinary testers, allowing all their coloring extensions. Use $x=(2,48,17)$ and $y=(1,59,58)$ in $\mathbb{F}_{64}=\mathbb{F}_2[z]/(z^6+z+1)$ with elementary symmetric triples $(35,37,11)$ and $(0,0,1)$.

**(1)** At $x$, the even span has dimension $120$ and nondegenerate restricted pairing, so its orthogonal complement is a nondegenerate $60$-space containing every odd half-foam. By grading, the span of *all* negative-degree odd half-foams is totally isotropic and hence has dimension $\le 30$. Our negative odd word span $N_x$ already has dimension $30$ (with degree-$(-3)$ subspace $U_x$ of dimension $10$), so $N_x$ spans all negative odd vectors at $x$.

**(2)** Fix any finite family of ordinary degree-$1$ testers. At $x$ the rows for arbitrary degree-$(-1)$ inputs lie in the span of the rows for our negative odd words. Each entry for these original words is a binary constant or zero by grading. Transfer the entries for the original words and the same testers to $y$. This preserves rank over $\mathbb{F}_2$ and its field extensions. No expression of an arbitrary input in the span at $x$ is needed at $y$.

**(3)** At $y$, $\dim N_y = 29$ and $\dim U_y = 10$, so every such binary pairing matrix factors through $N_y / U_y$ of dimension $29 - 10 = 19$. Conversely, both the selected $30\times 49$ submatrix and the full $324\times 432$ degree-$(-1,+1)$ binary pairing matrix agree entry by entry at $x$ and $y$ and have rank $19$, attaining the upper bound and excluding Case 2. Clearing denominators as in Proposition 5.1 also recovers all $139{,}968$ entries of the full block symbolically.

∎

#### Remark 5.3 · The marked edge of $W_4$, the pairing radical and the rank-four minor

The public notebook linked in [8, Ref. 2] marks $e_4=(v_2,v_3)$ on `webpaper4`, the oblique edge in [8, Fig. 2]. Its ports are $(1,12,13,5)$. The edge is $(25,20)$ in the dart labeling. Matching cyclic orders gives engine representative $4$, and reversing them gives representative $3$. The corner Tait counts are $(180,168,72,84)$.

Put $S=\mathbb{F}_2[E]$. We use the one-variable images of the bases of $F_0,F_1$ from Section 3. We write $v_i$ for the original I–H vectors with zero-based indices. At $(E_1,E_2,E_3)=(0,0,E)$ the numerator $Q=D u_{-5}$ becomes

$$
Q=v_{112}+v_{113}+v_{118}+v_{124}+v_{125}+v_{126}+v_{127}.
$$

Write $e_i$ for the basis of $F_0$ after replacing $v_{112}$ by $Q$. In this basis the radical of $F_0/EF_0$ is spanned by $e_{112}$ of degree $1$ and $e_{178}$ of degree $5$. The generic rank of $d_0$ is $108$. Two blocks determine which directions disappear.

- *Degree $4 \to 5$.* At $E = 0$, incoming $d_3$ sends source generator $81$ to $e_{178}$ (over $\mathbb{F}_2[E]$, edge $3$ has $d_3(e_{81}) = e_{178} + E \sum_{i\in J} e_i$ with $J = \{51,55,57,58,59,61,62,63,64,66,69\}$ of target degree $-1$, whereas edge $4$ has no extra terms). In the $178$-dimensional radical quotient $e_{178}$ dies, leaving surviving homology in degree $-4$ at $L_1$ and degree $+4$ at $K_1$.

- *Degree $0\to1$.* There are $20$ degree-one generators in $F_0$ and no degree-$(-5)$ generator. They span the entire degree-one component. Keeping all allowed powers of $E$ in the target, the outgoing restriction has rank $16$. The four incoming columns $40$–$43$ have rank four and compose to zero with it, so they span its kernel. Reduction at zero lowers the outgoing rank to $15$ and increases the kernel dimension from four to five. The additional direction is $[Q]=e_{112}$, since $d_0(Q)=E\,d_0(u_{-5})$ with degree-$(-4)$ rows $\{2,3,7\}$ on edge $3$ and $\{4,5,9\}$ on edge $4$. For a vector with coordinates $z_i$ in the replaced basis, the functional $z_{112}+z_{118}$ on edge $3$, or $z_{112}$ on edge $4$, vanishes on all four incoming columns and takes value one on $[Q]$. Thus $[Q]$ lies outside the reduction of the integral kernel. It becomes zero both in the radical quotient and under the map to $F_1/EF_1$.

The first row below gives the raw fiber, which has a degenerate pairing. The second row gives its radical quotient. The third uses the unimodular lattice obtained by dividing $Q$ by $E$.

| Computation at $E=0$ | $\dim L_0$ | Ranks $(d_0,d_1,d_2,d_3)$ | Homology $(h_0,h_1,h_2,h_3)$ |
| --- | --- | --- | --- |
| Raw $F_0/EF_0$ (intermediate) | $180$ | $(107, 60, 12, 72)$ | $(1, 1, 0, 0)$ |
| Quotient by pairing radical | $178$ | $(107, 60, 12, 71)$ | $(0, 1, 0, 1)$ |
| Enlarged lattice $F_1$ | $180$ | $(108, 60, 12, 72)$ | $(0, 0, 0, 0)$ |

Case 1 in [8, Sec. 3.1] assigns the two lost images to sources of degrees $0$ and $4$, giving homology dimensions $(1,1,0,2)$ and incoming rank $70$. Case 3 in [8, Sec. 3.3] assigns a degree-zero source to $E$ times a degree-$(-5)$ kernel generator, predicting graded dimensions $(q^{-5}+q,q^{-4},0,1)$. Both assignments require $\dim H(K_1)_0=1$. The saved Smith diagonals of the notebook's pairing matrices instead give ranks $(107,60,12,71)$ at zero. The notebook grades the $K_1$ columns after the zip and divides their rank polynomials by $q$. Its single incoming nonunit has recorded degree $5$, hence source degree $4$. We test degree zero directly below.

For the four columns and four tests we use `supplement/closed_w4.py`. Dart $3i+j$ is position $j$ at vertex $i$, starting both indices at zero. We use $Z$ for the initial smoothing and $T,S,B$ for reductions of a triangle, square and bigon. At each step choose the shortest face, breaking ties by the lexicographically least rim starting at its least dart. At a square the bit $0$ pairs consecutive exterior ports starting there, and $1$ moves the start one place forward. The following rows specify the edge $e$, word $w$, zero-based depth-first leaf $\ell$, square bits $\sigma$ in reduction order and dot slots $s_1,s_2,s_3$ on the first rim edge of each bigon and the final circle.

$$
  \begin{array}{c|c|c|c}
  e & w & (\ell,\sigma) & (s_1,s_2,s_3)\\ \hline
  (20,25)&\mathrm{ZTSTSTSBTTB}&(4,101)&(25,55,79)\\
  (0,5)&\mathrm{ZTSTSTSBTTB}&(6,111)&(52,49,65)\\
  (0,6)&\mathrm{ZTTSTSTTSBB}&(2,010)&(42,75,77)
  \end{array}
$$

The marked edge in the first row is the same unoriented edge $e_4$. The two test edges are $e_{34}=(v_{26},v_{27})$ and $e_{40}=(v_{26},v_{17})$ in the notebook numbering. At $(0,6)$ the same word with bits $000,001,011$ gives zero rows for the tests below. The script `supplement/marked_minor.py` gives all three paths directly as ordered facial rims using these edge labels.

The seven leaves of $K_1$ have $1,3,1,1,2,3,1$ bigons and one circle each. Before the zip the $84$ generators have graded dimension $(4s+2s^3+s^2)(q^{-2}+1+q^2)$ with $s=q^{-1}+q$, by the local decompositions. Only leaf $4$ contributes in degree zero, with dot triples $002,011,101,110$ in column order. Zip these four states and test them against the last two paths in the table, using $001,010$ in that order on each. The zipped states have degree $1$ and the testers have degree $-1$.

Here is a short check at $y=(1,\omega,\omega^2)$. Here $e_i$ again denotes an edge of the notebook graph. Normalize the first three edge colors to $(0,1,2)$ and order the $30$ representatives lexicographically by $e_1,\ldots,e_{42}$, starting at $c_0$. For each tester path keep the representatives extending across both it and the zipped path. Writing the respective column and tester weights as $\omega^{u_i}$ and $\omega^{v_j}$, the local rules give exactly

$$
 \begin{array}{c|c|c|c}
 e & c & (u_1,u_2,u_3,u_4) & (v_1,v_2)\\ \hline
 (0,5)&c_0&(1,2,1,2)&(1,2)\\
 (0,6)&c_0&(1,2,1,2)&(2,1)\\
 (0,6)&c_1&(1,2,2,0)&(1,0)
 \end{array}
$$

Every permutation of the colors is $a\mapsto\pm a+b$ modulo three. The common scaling by $\omega^b$ cancels in a closed pairing of degree zero. For $m=u_i+v_j$ the six relabelings therefore contribute $3(\omega^m+\omega^{-m})$, equal in characteristic two to $0$ if $3\mid m$ and $1$ otherwise. Adding these bits gives the following matrix with tests indexing rows. Symbolic denominator clearing over $\mathbb{F}_2[X_0,X_1,X_2]$ and a separate reconstruction of the glued facets ($24$ color orbits over the full matrix) give the same $16$ entries.

$$
B = \begin{pmatrix}
1 & 0 & 1 & 0 \\
0 & 1 & 0 & 1 \\
1 & 1 & 0 & 0 \\
0 & 1 & 0 & 0
\end{pmatrix},
\qquad \det B = 1.
$$

The minor is invertible, so the incoming map is injective on its entire four-dimensional source in degree zero. This argument uses neither an identification of integral samples with the notebook's sample nor a choice between ordinary dimensions $178$ and $180$.

#### Comparison of the disk and I–H bases

Proposition 5.1 applies to the $294+14+8+7$ completed disk paths. The $252$ exterior colorings split as $(108,60,12,72)$. After matching exterior labels, let $X_i$ carry coordinates in the selected disk basis to coordinates in the I–H calculation at corner $i$. At $1$ we solve against the target Gram form and check every reconstructed coloring vector. We solve independently in the reverse direction. For each nonzero coefficient from degree $a$ to degree $b$ the exponent $(a-b)/6$ is a nonnegative integer in both changes of basis. Thus the two matrices lift over $S$. In degree zero at $K_1$, with rows and columns ordered $40,41,42,43$, they give the following forward blocks for the two engine edges.

$$
\left.X_{K_1}^{(3)}(0)\right|_{\deg 0}=
\begin{pmatrix}0&1&1&0\\0&1&0&0\\0&0&1&1\\1&0&1&1\end{pmatrix},
\qquad
\left.X_{K_1}^{(4)}(0)\right|_{\deg 0}=
\begin{pmatrix}1&1&0&0\\1&0&0&0\\0&0&0&1\\0&0&1&1\end{pmatrix}.
$$

At $L_0$ the chosen disk radical vectors occupy positions $127$ and $178$ after basis replacement. Their reductions map to $e_{112}$ and $e_{178}$. Write $Y_i$ for the reverse matrix. The supplement multiplies the matrices over $\mathbb{F}_2[E]$ and verifies

$$
\begin{aligned}
X_iY_i=Y_iX_i&=1, &
X_i^{\mathsf T}G_i^{\mathrm{I\text{--}H}}X_i&=G_i^{\mathrm{disk}},\\
D_i^{\mathrm{I\text{--}H}}X_i&=X_{i+1}D_i^{\mathrm{disk}}, &
D_i^{\mathrm{disk}}Y_i&=Y_{i+1}D_i^{\mathrm{I\text{--}H}}.
\end{aligned}
$$

The identities hold on the initial lattices and after separately dividing either matched radical lift by $E$. In particular the two computations have the same pairing radicals and induce the same maps on the quotients.

#### Graded multiplicities

For each outgoing matrix $C$ with source degrees $a_i$, set

$$
R(b)=\mathrm{rank}_{\mathbb{F}_2}\{C_i(1)\mid a_i\le b,\ a_i\equiv b\pmod 6\}.
$$

Each eligible source generator has a unique multiple by a power of $E$ in degree $b$. Evaluation at $1$ is injective on that homogeneous component of the target. The complement multiplicity in degree $b$ is therefore $R(b)-R(b-6)$ and the kernel multiplicity is the number of source generators of degree $b$ minus this difference. The eight coefficient lists agree with [8, Table 1] when the parenthesized terms are counted in the totals. To locate a vanishing generator one must also compute the position of the radical relative to the integral kernel. In degree $1$ the outgoing rank drops from $16$ to $15$ on $20$ columns, so the raw specialized kernel acquires one extra direction. The four independent incoming columns already span the integral kernel in that degree, while the radical direction lies outside their reduction. For the degree-$(-5)$ enlargement we find

$$
\Delta\operatorname{qrank}(\ker d_0) = 0, \qquad
\Delta\operatorname{qrank}(\text{complement}) = q^{-5} - q.
$$

Thus the new degree-$(-5)$ generator replaces a generator in the complement. Case 3 of [8] assigns this change to the kernel. Dividing the degree-$5$ radical lift would instead shift the kernel by $q^{-1}-q^5$ and leave the complement unchanged.

#### Proposition 5.4 · Exhaustion of One-Variable Enlargements on $W_4$

Let $S = \mathbb{F}_2[E]$ ($\deg E = 6$), and let $M$ be the rank-$180$ one-variable $L_0$-sample of ordinary embedded regular half-foams on `webpaper4` (marked edge `e4`, realized via Proposition 5.1 and certified by our Python verifier), with targets $L_1, K_0, K_1$ of ranks $(168, 72, 84)$. Using the Khovanov–Robert polynomiality, boundary-pairing, and freeness results [19, Thm. 2.17, Prop. 2.20, Prop. 3.8, Prop. 4.18], the following statements hold:

**(1)** The four Gram determinants over $S$ are $(E^2, 1, 1, 1)$, so $L_1, K_0, K_1$ are already unimodular and the ordinary one-variable lattice $A = \langle W_4 \rangle_S$ satisfies $M \subseteq A \subseteq M^\#$ with $EA \subseteq M$.

**(2)** The radical of $M/EM$ has two homogeneous lines, in degrees $1$ and $5$. Fix homogeneous lifts $r_1, r_5 \in M$ of their nonzero elements. If $M \subsetneq A$, the quotient $A/M$ has length one, and the map $a + M \mapsto Ea + EM$ embeds $A/M$ into $\operatorname{rad}(M/EM)$ with degree shift $+6$. Thus $A$ is one of $M$, $M + S(r_1/E)$, and $M + S(r_5/E)$.

**(3)** The enlargement $M + S(r_5/E)$ produces $20$ specialized classes in degree $-1$ and is excluded by the degree-$(-1)$ part of Theorem 1.4(3). The two remaining lattices give different ordinary homologies.

- If $A = M$, then $\dim J^{\flat}(W_4) = 178$. The specialized ranks are $(107, 60, 12, 71)$ and the homology dimensions are $(0, 1, 0, 1)$ (degrees $-4$ at $L_1$ and $+4$ at $K_1$).

- If $A = M + S(r_1/E)$, then $\dim J^{\flat}(W_4) = 180$ with a lift in degree $-5$. The specialized ranks are $(108, 60, 12, 72)$ and the complex is exact.

In particular, both remaining possibilities give $H(L_0) = H(K_0) = 0$ and $H(K_1)_0 = 0$.

**Proof**

The verifier checks the empty-disk support of all $294+14+8+7$ completed paths (Proposition 5.1) and selects homogeneous words with invertible Gram matrices at $y = (1,59,58)$, where $E=1$. These selected words define $M$ at $L_0$ and the samples at the other corners. Their degree sums are $(6,0,0,0)$, so homogeneity gives determinants $(E^2,1,1,1)$. By [19, Prop. 4.18] the ordinary one-variable state lattices are free of the corresponding Tait ranks. Integrality gives $M \subseteq A \subseteq M^\#$ and forces equality with the sample at each unimodular corner. Reducing the Gram entries of $M$ to degree zero gives rank $178$ and radical lines in degrees $1$ and $5$. Hence the two nonunit invariant factors both equal $E$, and $EM^\# \subseteq M$.

If $T$ is the inclusion matrix of $M$ in $A$, then $E^2 = (\det T)^2 \det G_A$. A proper enlargement has $\det T = E$ and is unimodular, so $A/M$ has length one. The map $a + M \mapsto Ea + EM$ is well defined by $EA \subseteq M$, injective by torsion freeness, and lands in $\operatorname{rad}(M/EM)$ since $\langle Ea, M \rangle \subseteq ES$. Its image is graded and hence one of the two lines. Changing a lift by a vector in $EM$ leaves the enlargement unchanged.

The ordinary zero-parameter space is $(A/EA)/\operatorname{rad}(G_A \bmod E)$, since the zero-parameter pairing on the free span of half-foams pulls back from this reduced form before taking its radical quotient. To compute each map, solve the target Gram system over $\mathbb{F}_2(E)$ with the closed image pairings on the right: from degree $a$ to degree $b$, a nonzero entry of a degree-$s$ map is $E^{(a+s-b)/6}$, fixed by its value at $1$. The verifier checks nonnegative integral exponents, retains the exponent-zero entries, and measures the incoming rank modulo the radical by applying the reduced target Gram (also confirming a second rank-$4$ minor on $K_1$ columns $40$–$43$ against $L_0$ tests $51,52,58,59$). Dividing a radical lift by $E$ lowers its degree by $6$ without changing its vector at $1$, so the exponent test applies again, yielding the stated ranks and homologies. The enlargement $M + S(r_5/E)$ would give $20$ degree-$(-1)$ classes and is excluded by the two-point argument above.

∎

#### Lemma 5.5 · Agreement on boundary stars

Suppose three Tait colorings of a web extend over the same ordinary regular half-foam. The number of vertices at which all three colorings agree on every incident edge is even.

**Proof**

Choose one extension of each coloring. Along an open seam, agreement of the three extensions on the three incident facets is locally constant. At a tetrahedral point each extension gives a Tait coloring of the link $K_4$ [19, Fig. 3]. Each color is a perfect matching, so opposite edges have equal colors. Agreement on the star of any one link vertex forces agreement on all six edges.

Cut the compact PL singular graph at the tetrahedral points and the boundary vertices. Discard the circles without vertices. Sample each open interval near both ends. At an interior sample the three local pages meet at most three global facets. Near a tetrahedral point the six local sectors label the six link edges by their global facets. Near the boundary the product collar gives the facets of the three open web edges. This accounts for all ends, including both ends of a loop.

Each interval contributes zero or two ends where the extensions agree. At each tetrahedral point we have counted zero or four such ends. Subtracting the interior contributions leaves an even number of boundary stars of agreement.

∎

#### Theorem 5.6 · The ordinary lattice of $W_4$

In the notation of Proposition 5.4,

$$
r_1/E\notin A,\qquad A=M,\qquad A_{-5}=0,\qquad
\dim_{\mathbb{F}_2}J^{\flat}(W_4)=178.
$$

At the marked edge $e_4$ the four ordinary map ranks are $(107,60,12,71)$. The homology dimensions are $(0,1,0,1)$, with the two classes in degree $-4$ at $L_1$ and degree $4$ at $K_1$. In particular,

$$
\dim_{\mathbb{F}_2}J^{\flat}(W_4)=178<180\le \dim_{\mathbb{F}_2}J^{\sharp}(W_4).
$$

**Proof**

Let $F$ be a single ordinary regular half-foam of degree $-5$. Evaluate (2) at $y=(1,\omega,\omega^2)$, where $\omega=59$ and $\omega^2=58$ in the field used above. Thus $(E_1,E_2,E_3)=(0,0,1)$. Write $Y_F|_y$ for the resulting vector and extend the formula linearly.

Let $a_0,\ldots,a_{179}$ be the selected disk words of Proposition 5.4 in the order of the verifier. Form a basis $b_j$ by replacing $a_{127}$ with the sum

$$
r_1=\sum_{i\in\{110,111,114,115,117,119,123,126,127\}}a_i,
\qquad r_5=a_{178}.
$$

All other columns stay fixed. These are the two radical lifts of Remark 5.3. Put $B_j=Y_{b_j}|_y$. The Gram matrix at $1$ is invertible, so the $B_j$ form a basis of $\mathbb{F}_{64}^{180}$. The disk computation gives

$$
\{j\mid\deg b_j-5\in 6\mathbb{Z}_{\ge0}\}=\{178\},\qquad
B_{127}\cdot B_j=\delta_{178,j}.
$$

Indeed, the basis degrees range from $-6$ to $6$ and only $b_{178}$ has degree $5$. The second identity is row $127$ of the Gram matrix at $1$.

The closed pairing of $F$ with $b_j$ belongs to $S$ and has degree $\deg b_j-5$. It vanishes for $j\ne178$. Taking dot products against the basis now gives

$$
Y_F|_y=\bigl((Y_F|_y)\cdot B_{178}\bigr)B_{127}.
\tag{4}
$$

As a check using all $4{,}248$ dotted words, the $4{,}140$ with degree different from $5$ have rank $179$ at $y$. Their common orthogonal line has support of size $54$.

Three entries suffice. Read the colors in the order $e_1,\ldots,e_{42}$ of `webpaper4`. The first column is the zero-based index in lexicographic order.

| Index | $B_{127}(c)$ | Boundary coloring $c$ |
| --- | --- | --- |
| 0 | $\omega^2$ | `012102021012211020010202121021102120221001` |
| 6 | $\omega$ | `012120210102010221210212010120012012120120` |
| 18 | $1$ | `012210201021021210120102102012201201012012` |

The pairs $(0,6)$, $(0,18)$ and $(6,18)$ agree on $4$, $4$ and $2$ stars, respectively. All three colorings agree on the star $\{e_1,e_2,e_3\}$ of $v_1$ and on no other star. If $Y_F|_y\ne0$, equation (4) makes all three entries nonzero. Each is a sum over extensions to $F$, so each coloring has at least one extension to that same $F$. This contradicts Lemma 5.5. The argument allows cancellations among arbitrarily many extensions. At a conical point the link may differ from $K_4$, so the parity argument need not apply.

It follows that every closed pairing of $F$ with a homogeneous tester vanishes at $E=1$. Such a pairing in $S$ is zero or a single power of $E$, so it vanishes identically. Hence $F$ represents zero in $A$. We have applied the parity lemma separately to individual foams. Their classes span the ordinary state space in degree $-5$, so $J^{\flat}(W_4)_{-5}=0$.

If $r_1/E$ belonged to $A$, Proposition 5.4 would make $A$ unimodular. The new basis element of degree $-5$ would then survive in $J^{\flat}(W_4)$, a contradiction. Changing $r_1$ by an element of $EM$ leaves the conclusion unchanged. The degree-$(-1)$ calculation already excludes $r_5/E$. Thus $A=M$. Its smallest basis degree is $-6$ and none is $-5$, so $A_{-5}=0$. The fiber $A/EA$ has dimension $180$ and its pairing radical has dimension two, in degrees $1$ and $5$. Proposition 5.4 gives the ranks and homology. Finally, $W_4$ is planar with $180$ Tait colorings, so the instanton bound follows from [22, Cor. 1.3].

∎

#### What the two notebook lists determine

The intrinsic description of $M$ already follows from Proposition 5.4. At that stage $A/M$ is zero or concentrated in degree $-5$. Since no chosen generator of $M$ has degree $-5$, we have

$$
M=\sum_{d\ne -5} S A_d.
$$

Thus any $180$ homogeneous states in $A$ of degrees different from $-5$ with Gram determinant $E^2$ form a basis of $M$. Indeed, all belong to $M$. Their coordinate matrix $C$ satisfies $E^2=(\det C)^2 E^2$, so $C$ is invertible over $S$. For a state of degree $d$, its coordinate at a generator of degree $w$ is homogeneous of degree $d-w$, since the disk generators form a homogeneous basis of $M$.

The notebook in [8, Ref. 2] appends indices $1201$ and $1202$ to its list of $178$ half-foams. The saved Smith diagonals of the Gram matrices have $178$ units in both runs and two further entries $E,E$ in the larger run. The saved degree list has no entry $-5$. If these are homogeneous regular states in the same $A$ with the recorded pairings and degrees, the larger list therefore spans $M$. Write $N$ for the span of the smaller list. Its pairing is unimodular, so its reduction meets the radical of $M/EM$ trivially. Both $N/EN$ and the radical quotient have dimension $178$, so the induced map between them is an isomorphism.

Subtracting the two saved kernel polynomials gives $q+q^5$, the parenthesized terms in Table 1 of [8]. The two complement polynomials agree. Suppose the saved kernel ranks describe the restrictions of $d_0$. In degree one the kernel dimensions are $4$ on $M$ and $3$ on $N$. The four incoming columns of Remark 5.3 span the first kernel, so at least one of them, say $z$, lies outside $N$. The $20$ and $19$ degree-one generators span the respective degree-one parts, since the smallest generator degree is $-6$ and degree $-5$ is absent. Thus $\dim (M/N)_1=1$. Unimodularity puts $r_1$ outside $N$, so $z+r_1\in N$ over $\mathbb F_2$. Reduction is injective in degree one since $M_{-5}=0$. The four incoming columns remain independent in the radical quotient. Hence $z$ survives there and $r_1$ dies. They agree modulo $N$ and differ modulo the radical. The direct minor is independent of the notebook hypotheses.

#### Comparison with the published argument

Theorem 1.4 of [8, p. 50] asserts $H(K_0)=0$ and $H(L_0)\ne0$ at the marked edge of Figure 2 there. We obtain $H(K_0)=H(L_0)=0$. Case 1 on p. 54 requires a nonzero degree-zero source vector whose incoming image belongs to the radical. The degrees of the vanishing generators alone do not give this incidence. The rank-four minor of Remark 5.3 is invertible on the *entire* degree-zero source, so no nonzero vector there dies in the quotient. The incoming rank is $71$, and $178-107-71=0$. The broader conclusion that the two planar functors differ follows independently from either state dimension above and from Proposition 5.1.

### 5.4 Short facets and the dodecahedron

The boundary-star test of Lemma 5.5 alone cannot exclude a single dodecahedral cone. Its six boundary colorings differ by global permutations, so two distinct ones disagree on every star. We use the local links of a regular foam a second way. After removing sphere components, a count of facet sides forces a small disk in negative degree.

#### Lemma 5.7 · Short facets

Let $K$ be a planar embedding of a finite simple cubic graph, with no vertexless circle components. In each degree $d<0$, $J^{\flat}(K)_d$ is spanned by the images of the degree-$(d-1)$ spaces of $K_1(e)$ and $L_1(e)$ under the zip and the reverse I–H cobordism, respectively, as $e$ ranges over all edges of $K$.

**Proof**

The exclusion of vertexless circles matters under the convention of [19, Sec. 3.1]. The undotted disk on such a circle has degree $-2$ and pairs to $1$ with the twice-dotted disk. The circle has no edge with two trivalent ends to cut.

Work in a PL ball with $K$ on its boundary and the product collar along $K$. Take an ordinary regular half-foam $F$ of degree $d$. If it admits no coloring, every closure has zero evaluation. Otherwise fix a coloring. Separate the local sheets along the singular set to obtain the compact surfaces $P$ of the individual facets. They are orientable, since their interiors lie in the orientable two-color surfaces of the colored double. At a tetrahedral point the six sectors are the edges of the link $K_4$. Opposite edges have the same color.

Write $n,e,t,i,m$ for the numbers of web vertices, web edges, tetrahedral points, interval seams and dots. Count the sides $k(P)$ of a facet with multiplicity, one per web edge or interval seam along its boundary. A seam circle with no vertices contributes no sides. If $s$ is the singular set, then

$$
2e=3n,\quad 2i=n+4t,\quad \chi(s)=n+t-i,\quad
\sum_P k(P)=e+3i .
$$

Adding the interiors of the web edges and then the facet interiors gives $\chi(F)=\chi(s)-e+\sum_P\chi(P)$. Each compact surface has the same relative Euler characteristic modulo its boundary as its ordinary Euler characteristic. Substitution into $d=2m-2\chi(F)-\chi(s)$ [19, eq. (9), Prop. 3.1] gives

$$
\sum_P\bigl(4\chi(P)-k(P)\bigr)=4m-2d>0.
\tag{5}
$$

A positive summand comes from a sphere or a disk with at most three sides.

Choose a counterexample of least complexity in lexicographic order on the numbers of tetrahedral points, seam circles and facets. A sphere component can be removed by scalar evaluation, since the coloring sum factors even for nested components. For an internal disk the number of interval seams is even by bipartiteness of the singular graph of the colored double [19, Prop. 2.3]. The two possibilities are as follows.

- With zero sides the disk ends on a seam circle. The three pages have distinct colors, so a circuit cannot permute them. The disk meets that circle once and the two remaining pages cut out two circles on the boundary of a thin ball about the disk. Expand this two-circle state in pairs of dotted disks. This removes the seam circle without introducing a tetrahedral point.

- With two sides the seams join two distinct tetrahedral points. A sector joins different germs, and bipartiteness excludes a loop. Thus the two intervals are distinct. The sphere about the disk meets the two free seam germs at each end in a pair of vertices joined by the sector opposite the disk. Along each of the two intervals the other pages match the vertices of one pair to those of the other. Label the two free germs at each end by the colors of their sectors against the first interval. Against the second interval the labels interchange at *both* ends by the opposite-edge rule. The two matchings therefore coincide. The sphere carries two digons joined by two edges. Its state space is spanned by two successive bigon expansions of a circle disk, with zero or one dot at each expansion and zero, one or two dots on the disk. These fillings have no tetrahedral points.

In both cases the disk is embedded. Distinct pages incident to a seam cannot belong to the same colored facet, and the two-corner circuit has no repeated vertex. A thin PL regular neighborhood is a ball [5, Theorem 2.11]. After closing $F$ with any tester, its complementary ball supplies a tester for the small sphere. Thus the circle and digon decompositions [19, Props. 3.12–3.13, 4.2–4.3] apply regardless of how the outside facets are connected. Projecting to degree $d$ retains only terms of smaller complexity. This contradicts minimality.

Suppose the disk meets the web. Two successive web sides must be separated by a seam interval, since the three sectors at a boundary vertex are distinct. There are at most three sides, hence exactly one web edge. Its ends are distinct. The remaining sides are one seam interval or two intervals meeting at a single tetrahedral point. There are no repeated corners or sides, so the disk is embedded.

Triangulate the ball, its boundary, the foam and this disk simultaneously. Subdivide to make the disk a full subcomplex. Give its vertices height zero and all other vertices height one, extending linearly on each simplex. A small positive sublevel is a regular neighborhood of the disk. It is a ball and meets the boundary in a regular neighborhood of the web edge, itself a disk [5, Thm. 2.11 and the note before Thm. 2.16]. Between nearby positive levels below one the sections of each simplex form a prism up to subdivision. These prisms agree on faces, giving a product collar compatible with the foam. The frontier disk together with the remaining boundary disk forms a PL sphere. The closure of the complement is a ball by Alexander's theorem [2, Sec. 3.2, Thm. 3.11].

With one interval, the two other pages connect the arms at opposite ends. Noncrossing in the frontier disk forces the pairs $(a,d)$ and $(b,c)$ of Section 5.1. With two intervals, the sector opposite the disk joins the two free seam germs at the tetrahedral point. Each germ meets one arm from each end. The same cyclic order gives the two vertices of $L_1$. Identify the frontier tangle with the corresponding planar tangle relative to its four ports and extend the boundary parametrization over the complementary ball by coning. The local sheets are the selected disk, strips along its sides and, in the second case, the sectors of the tetrahedral link. They have exactly the color extensions and two-color Euler increments of the zip and reverse I–H patches, respectively. Gluing to any exterior and tester therefore gives the same closed values, even when exterior sheets belong to a common facet.

Dots on the selected disk can be moved off it one at a time. Along an adjacent seam the dot on one page equals the sum of dots on the other two pages at $E_1=0$ [19, Prop. 2.32]. Move the latter dots along the strips into the complementary ball. The undotted patch has degree $1$ in each case, leaving a regular input of degree $d-1$. This proves the spanning assertion.

∎

#### Theorem 5.8 · Ordinary dodecahedral states and maps

Let $K=C_{20}\#1$. Then

$$
\operatorname{qdim}J^{\flat}(K)=9q^{-3}+20q^{-1}+20q+9q^3,\qquad
\dim_{\mathbb{F}_2}J^{\flat}(K)=58<60\le\dim_{\mathbb{F}_2}J^{\sharp}(K).
$$

The selected one-step I–H basis of Section 3 specializes to a basis of the full regular lattice over $S=\mathbb{F}_2[E]$. At every edge the ordinary corner dimensions, map ranks and homology dimensions in cyclic order are

$$
(58,72,48,36),\qquad (35,35,11,23),\qquad (0,2,2,2).
$$

**Proof**

All $60$ colorings have one Hamiltonian circle of each color pair. For an extension over $F$, each two-color surface therefore has one boundary component and odd Euler characteristic, including any closed orientable components in the count. Thus $2m-\sum_{a<b}\chi(F_{ab})$ is odd. Uncolorable generators vanish. The ordinary pairing is nondegenerate and pairs opposite degrees, so it suffices to determine the negative part.

For each of the $30$ edges, use the circle, digon, triangle and square expansions of Section 2.1 on $L_1$ and $K_1$. The paths have spherical disk support as in Proposition 5.1. Their ordinary Gram ranks are $72$ and $36$, equal to their Tait counts. Thus the homogeneous lists are bases. Their graded dimensions are respectively $6p$ and $3p$, where

$$
p=q^{-4}+3q^{-2}+4+3q^2+q^4 .
$$

After the degree-one patches of Lemma 5.7, the entire negative list is as follows. Both ranks in each row are over $\mathbb{F}_2$.

| Degree | Reverse I–H | Zip | Combined coloring rank | Pairing rank |
| --- | --- | --- | --- | --- |
| $-3$ | $180$ | $90$ | $9$ | $9$ |
| $-1$ | $540$ | $270$ | $20$ | $20$ |

For the coloring rank, evaluate (2) at $y=(1,\omega,\omega^2)=(1,59,58)$ and write each of the $60$ entries in the binary basis $(1,\omega)$. Reduce the resulting $120$-row matrix separately in each degree. In degree $-3$ each column is the sum of the indicators of two of the ten Kempe classes. These columns span the even subspace of the ten indicators. A single normalized cone represents an odd vector.

For a smaller check of the upper bound in degree $-3$, take edge $0=(0,4)$ in the Python numbering. Index the ten classes from $0$ by their least color words in lexicographic order on edges $0,\ldots,29$. The six reverse I–H columns and three zip columns have the following pairs of supporting classes, with coefficient one on each.

$$
\begin{array}{cl}
\text{Reverse I–H} &(0,6),\ (0,5),\ (4,5),\ (1,4),\ (6,7),\ (4,6)\\
\text{Zip} &(2,9),\ (2,8),\ (3,9)
\end{array}
$$

Rotations carry these source bases to bases at every edge and permute the ten indicators. Every resulting vector therefore lies in the same nine-dimensional even subspace.

To see why the coloring ranks give upper bounds, close a binary relation of fixed degree against an arbitrary homogeneous tester. Only testers of the opposite degree matter. The closed pairing then has degree zero and hence the same value at $E=1$ and $E=0$. It vanishes by the dot product at $y$. Equivalently, the functional on the binary coordinates takes the coefficient of $1$ in that dot product, using only the block opposite the test degree. This argument covers every tester, so the relation vanishes in the ordinary quotient. Lemma 5.7 now bounds the dimension by $2(9+20)=58$.

For the lower bound take the $60$ independent I–H columns selected in increasing degree at $y$. Their degree multiplicities at $-3,-1,1,3$ are $9,20,20,11$. Pairing the negative lists against these columns at zero gives the last column of the table. The selected Gram matrix itself has rank $58$ at zero and $60$ at one. This recovers the lower bound of [7, Table 2, Remark 4.2] and proves the graded formula. The instanton bound is [22, Cor. 1.3]. We do not use the proposed value $64$ of [24].

The degree sum is $6$, so the Gram determinant over $S$ is $E^2$. By the same determinant factorization as in Proposition 5.4, a proper inclusion in the full free rank-$60$ lattice would make the latter unimodular. Its ordinary quotient would then have dimension $60$, contradicting the upper bound. The reduced pairing has a two-dimensional radical in degree $3$.

In fact the degree-$(-3)$ bound alone excludes an enlargement. Write $M$ for the selected lattice and $A$ for the full one. If $M\subsetneq A$, the inclusion determinant is $E$. Multiplication by $E$ embeds the one-dimensional $A/M$ in the radical of $M/EM$ with shift $+6$. That radical lies in degree $3$, so the extra class has degree $-3$. Hence $A_{-9}=0$ and $\dim_{\mathbb{F}_2} A_{-3}=10$. All ten classes survive in the ordinary quotient by unimodularity, contradicting the bound of nine.

Finally select $58$ independent Gram columns at zero. The three other corners have full Gram ranks $72,48,36$. Solving $G_{j+1}d_j=P_j$ on these ordinary bases gives the displayed ranks and zero consecutive products. For example the homology dimension at $L_0$ is $58-35-23=0$, whereas at $K_0$ it is $48-35-11=2$. Rotations act transitively on the edges, and the Python verifier also solves all $30$ diagrams directly. As a further numerical check, restricting the maps by degree gives the homology degrees $\emptyset$, $(-2,0)$, $(-5,4)$ and $(0,2)$ in cyclic order at every edge.

∎

### 5.5 Regular and conical states over the three coefficient rings

#### Corollary 5.9 · The regular modules and the dodecahedral comparison maps

For $K=C_{20}$ and $W_4$ the full regular module over $R$ equals the one-step module $M_1(K)$ of Theorem 1.2. For $C_{20}$ write $u=u_{-3}$ and use the summand $B$ of Section 3. The conical space, the image of regular foams in it, and the regular space in [20, Prop. 2.5, diagram (15)] are

$$
\begin{array}{rccccc}
R & B\oplus Ru &\hookleftarrow& B\oplus Iu &\xrightarrow{\sim}& B\oplus Iu\\
S & B_S\oplus Su &\hookleftarrow& B_S\oplus ESu &\xrightarrow{\sim}& B_S\oplus ESu\\
k & B_k\oplus ku &\hookleftarrow& B_k &\twoheadrightarrow& B_k/\operatorname{rad} B_k .
\end{array}
$$

Here $k=\mathbb{F}_2$, subscripts denote scalar extension of $B$, and the left arrows are inclusions. The bottom row has dimensions $60,59,58$ and the last kernel is a line of degree $3$.

**Proof**

The $2{,}160$ and $8{,}496$ I–H words for the two webs are regular. The verifier checks connected spherical rotations throughout each reduction to the final circle. The facial argument of Proposition 5.1 applies, and the last I–H patch is the tetrahedral movie in a disk. Thus their homogeneous pairings meet the hypotheses of Theorem 1.2. The $F_0$ columns span the generic coloring space, so a regular state is determined by its pairings with them. In that space the regular module $A_R$ satisfies

$$
M_1\subseteq A_R\subseteq M_1^\#=F_1,\qquad
M_1=B\oplus Iu,\quad F_1=B\oplus Ru ,
$$

where $u$ has degree $-3$ or $-5$. A nonzero graded submodule of $F_1/M_1=(R/I)u=\mathbb{F}_2[E_1]u$ contains $E_1^j u$ modulo $M_1$ for some $j\ge0$. Hence a strict inclusion would give a regular linear combination $a$ representing $E_1^j u$.

Write $Q=Du\in F_0$, so $Da=E_1^j Q$. Start with generic roots satisfying $E_1=E_2=0$, $E_3=E$ over a splitting field of $\mathbb{F}_2(E)$ with square roots adjoined as in Section 2.1, then substitute $x_i+t$ for $x_i$. The symmetric functions become $t,t^2,E+t^3$, respectively, and $D$ becomes $E$. Every pair sum is unchanged. By (2), each coefficient of a translated regular word is a sum of regular words obtained by deleting dots. The same holds over $S$ for a linear combination with translated polynomial coefficients. Denote translation after this choice of roots by a subscript $t$. Taking the coefficient of $t^j$ in

$$
E a_t=t^j Q_t
$$

gives $E[t^j]a_t=Q_0$. Indeed, the original equality holds in coloring coordinates over the root ring with the pair sums and their square roots inverted. Their images are nonzero, so substitution is defined there. Dot deletion places the extracted coefficient in the regular $S$-lattice. Equality in this lattice follows by pairing with the specialized $F_0$ columns, whose Gram matrix is nonsingular over $\mathbb{F}_2(E)$.

But $Q_0$ is a basis element of the specialized $F_0$ by the pivot replacement in Section 3. This lattice is the full regular $S$-module. Indeed its determinant is $E^2$ and a proper inclusion would give ordinary dimension $60$ or $180$, contrary to Theorems 5.8 and 5.6. A basis element cannot be divisible by $E$ there. This proves $A_R=M_1$ for both webs.

For $C_{20}$ a single undotted Kempe cone represents $u$ modulo $F_0$ by Theorem 1.3. Thus conical states contain $F_1$. Integrality of conical pairings [20, Prop. 2.4] and $F_1^\#=F_1$ force equality. The perfect form on this basis remains perfect after either specialization, and the same spanning identities persist by closing against arbitrary conical testers. The image of regular foams is obtained by specializing its generators $B,Pu,Du$. Over $R$ and $S$ the restricted form has nonzero determinant over the fraction field, so the quotient map has zero kernel. Over $k$ the image is $B_k$, with degree multiplicities $(9,20,20,10)$ in degrees $(-3,-1,1,3)$. Theorem 5.8 gives its radical and the last quotient. In particular the middle term is the *image* after specialization. Tensoring $B\oplus Iu$ directly with $k$ would retain both formal ideal generators and give dimension $61$.

∎

The extra direction supplied by a cone in degree $-3$ pairs nontrivially with the radical line of $B_k$. At each of the other three corners the regular basis has full generic rank and Gram determinant one. Integrality against this basis leaves no room for further conical states, also after specialization. With one cone adjoined at $L_0$, the verifier solves the two adjacent maps at all $30$ edges. Their ranks remain $35$ and $23$, the consecutive products vanish, and the homology dimensions are $(2,2,2,2)$. The ordinary calculation of Theorem 5.8 uses only regular foams.

## 6 Surface-Embedded Cubic Webs, Heawood Uniqueness, and Virtual Snarks

### 6.1 Signed-Seam Obstructions, Eligible Support, and Matrix Ranks

Let $K \hookrightarrow \Sigma_g$ be a cubic ribbon web embedded in a closed oriented surface $\Sigma_g$. Each $c \in \mathrm{Tait}(K)$ assigns to every vertex $v$ a sign $\epsilon_c(v) \in \{+1,-1\}$ according to whether the cyclic order of colors around $v$ matches $(0,1,2)$ or $(0,2,1)$, and its *Vigneron charge* is $V(c) = \sum_{v \in V(K)} \epsilon_c(v)$.

#### Proposition 6.1 · Signed-Seam Obstructions for Colored Embedded Surface Foams

Let $F$ be a compact tame embedded $\mathrm{SL}(3)$ foam with singular set consisting of seams and finitely many tetrahedral vertices in an oriented $3$-manifold $M$ with induced oriented boundary $\partial M = \Sigma_g$, meeting $\partial M$ transversely along the entire web $K$, and equipped with a *global admissible facet coloring* extending $c \in \mathrm{Tait}(K)$ (which orients each seam by the cyclic order of its three incident facet colors and the ambient orientation of $M$).

**(1)** If $F$ permits tetrahedral singular points, then $V(c) \equiv 0 \pmod 4$.

**(2)** If $F$ is tetrahedral-free, then $V(c) = 0$ in $\mathbb{Z}$.

**Proof**

Excise small open $3$-balls around all tetrahedral singular points of $F$. The remaining singular locus is a compact oriented $1$-manifold whose closed circles contribute $0$ and whose seam intervals have endpoints of opposite induced sign on the boundary. Each excised spherical link is a properly colored $K_4$, whose four vertices carry four equal signs (contributing $\pm 4$). Summing over $\partial(M \setminus \bigcup B)$ gives $V(c) \equiv 0 \pmod 4$, and $V(c) = 0$ when no tetrahedral points occur.

∎

#### Remark 6.2 · Necessity of global facet extension

A coloring of the boundary web alone does not suffice. Removing a disk inside a face of $G = H(3,1,2) \hookrightarrow T^2$ (with edges $b_i a_{i+d}$ for $i, d \in \mathbb{Z}_3$) gives a once-punctured torus $S$. In the oriented $3$-manifold $S \times [0,1]$ (with corners rounded, boundary $\Sigma_2$), the product $G \times [0,1]$ is a tetrahedral-free foam with boundary two copies of $G$. Coloring each top edge $b_i a_{i+d}$ by $d$ ($V = +6$) and each bottom edge $b_i a_{i+d}$ by $d - i \pmod 3$ ($V = 0$, opposite signs on the $b$- and $a$-parts) yields total boundary charge $\pm 6 \not\equiv 0 \pmod 4$, because the two colorings do not extend globally across the product rectangles. Proposition 6.1 also applies specifically to this oriented-seam embedded category, distinct from the general labeled model of Robert–Wagner [26, Sec. 2–3] and the singular-circle definition of Khovanov [18, Sec. 3.2].

The sets $\mathrm{Tait}_{\mathrm{int}}(K)$ and $\mathrm{Tait}_0(K)$ give necessary conditions on the support of a filling. To see what the corresponding matrices measure, consider $K_{3,3}=H(3,1,2)$ on the torus. Label the vertices $a_i=2i$ and $b_i=2i+1$ for $0\le i<3$, with the rotation of Section 6.2. Of its twelve Tait colorings, six have charge zero and three each have charge $6$ and $-6$. For an edge $uv$ from the even to the odd part, write $i,j$ for the colors following and preceding it at $u$. If the colors following and preceding it at $v$ are $j,i$, assign the row $(u,v;a,b)$ the entry

$$
\frac{x_i^a x_j^b}{x_i-x_j}, \qquad 0\le a,b\le 2.
$$

All other entries are zero. The six zero-charge colorings form one orbit under permutations of the colors and have opposite vertex signs at both ends of every edge. The other six have constant vertex sign. Thus the $81\times12$ matrix has precisely six nonzero columns. At a fixed edge these columns run through all ordered pairs of distinct roots. At $(1,3,7)$ in $\mathbb{F}_{101}$, interpolation of degree at most two in each variable on the $3\times3$ grid separates all six pairs. Scaling the columns by the nonzero denominators preserves rank, so the rank is six.

In characteristic two take the six eligible columns and the rows

$$
(0,1;0,0),\ (0,3;0,0),\ (0,1;0,1),\ (0,1;1,0),\ (0,1;0,2),\ (0,1;1,1).
$$

Their degrees $2(a+b)-2$ are $-2,-2,0,0,2,2$. Set $(x_0,x_1,x_2)=(s,s\omega,s\omega^2)$ in $\mathbb{F}_4[s,s^{-1}]$, with $\omega^2+\omega+1=0$. Then $E_1=E_2=0$ and $E_3=s^3$. A row of degree $d$ scales by $s^{d/2}$. Replacing $s$ by $\omega s$ permutes the six columns simultaneously. A nonzero dot product therefore requires $6\mid d_i+d_j$, which here forces $d_i+d_j=0$. The Gram matrix is constant on this family and extends uniquely over $E_3=0$. Evaluating at $s=1$ gives

$$
G_{K_{3,3}} = \begin{pmatrix}
0 & 0 & 0 & 0 & 1 & 0 \\
0 & 0 & 0 & 0 & 1 & 1 \\
0 & 0 & 1 & 0 & 0 & 0 \\
0 & 0 & 0 & 1 & 0 & 0 \\
1 & 1 & 0 & 0 & 0 & 0 \\
0 & 1 & 0 & 0 & 0 & 0
\end{pmatrix}
$$

of rank six. These are ranks of the specified matrices. A geometric state-space interpretation would require a choice of fillings and a gluing rule. In fact, for independent roots the dot product of rows $(0,1;0,0)$ and $(0,1;1,0)$ is the rational function of degree $-2$

$$
\sum_{i \neq j} \frac{x_i}{(x_i + x_j)^2}
= \sum_{i < j} \frac{1}{x_i + x_j}
= \frac{E_1^2 + E_2}{E_1 E_2 + E_3} = \frac{P}{D} \notin R,
$$

which vanishes when $E_1=E_2=0$ with $D \neq 0$, yet is nonpolynomial since $P$ and $D$ are coprime. In our field encoding $\mathbb{F}_{64} = \mathbb{F}_2[z]/(z^6+z+1)$ using binary coefficient words, evaluating at the triple $(2,48,17)$ gives $P = 16$ ($z^4$), $D = 49$ ($z^5+z^4+1$), and $P/D = 3$ ($z+1$), obstructing that naive generic equivariant extension.

Reversing the cyclic orientation at vertex $0$ of $H(3,1,2)$ produces $K_{3,3} \hookrightarrow \Sigma_2$ with a single $18$-gon face. Its $12$ Tait colorings have charge histogram $\{-4:3, -2:3, 2:3, 4:3\}$: only $6$ colorings are eligible modulo $4$ ($V \in \{-4,4\}$), while $|\mathrm{Tait}_0| = 0$, separating the two support notions.

### 6.2 Heawood Uniqueness and Exact-Zero Kempe Refinement on the Torus

Following Kang [14, Thm. 6, Sec. 6] and Cépas [12, eq. (8), Fig. 3], a toroidal fullerene $H(p,q,t)$ ($p \ge 2$, $q \ge 1$, $0 \le t < p$, with $t \ge 2$ if $q=1$) has $n = pq$ hexagonal faces and $2n$ vertices $\{a_{x}, b_{x} : x \in G\}$ indexed by $G = \mathbb{Z}^2 / \Lambda$, where $\Lambda = \langle (p,0), (-t,q) \rangle$. The counterclockwise cyclic neighborhoods are

$$
a_x : (b_x,\, b_{x - e_1},\, b_{x - e_2}), \qquad
b_x : (a_x,\, a_{x + e_1},\, a_{x + e_2}),
$$

where $e_1 = (1,0)$ and $e_2 = (0,1)$ (so in coordinates $(i,j) \in \mathbb{Z}_p \times \{0,\dots,q-1\}$, $e_2$ wraps row $q-1$ to row $0$ with horizontal shift $+t \pmod p$).

#### Theorem 6.3 · Heawood Uniqueness for Mod-$4$ Eligible Support

For every permitted triple $(p,q,t)$ ($p \ge 2$, $q \ge 1$, $0 \le t < p$, with $t \ge 2$ if $q=1$), $\mathrm{Tait}_{\mathrm{int}}(H(p,q,t)) = \emptyset$ if and only if $(p,q,t) \in \{(7,1,3), (7,1,5)\}$. These two presentations define the same Heawood ribbon map $H_{14}$ up to global orientation reversal.

**Proof**

Coloring edges by their direction $(0, e_1, e_2)$ gives $V = 2n$, which is divisible by $4$ whenever $n = pq$ is even. Assume henceforth that $n$ is odd, so both $p$ and $q$ are odd.

*Step 1 (Matching-permutation sign criterion).* For any $c \in \mathrm{Tait}(H(p,q,t))$, let $m$ be the number of vertices with $\epsilon_c(v) = -1$, so $V(c) = 2n - 2m$. Each color $k \in \{0,1,2\}$ defines a perfect matching and hence a permutation $\pi_k : G \to G$ sending $b_x$ to $a_{\pi_k(x)}$. Factoring the bijection $(x,k) \mapsto (\pi_k(x), k)$ on $G \times \{0,1,2\}$ into (i) replacing color by direction at each $b_x$, (ii) translating each direction layer by $d \in \{0, e_1, e_2\}$ (an even permutation since $|G|=n$ is odd), and (iii) replacing direction by color at each $a_y$, we obtain $(-1)^m = \prod_{k=0}^2 \operatorname{sgn}(\pi_k)$. Thus $V(c) \equiv 0 \pmod 4$ if and only if $\prod_{k=0}^2 \operatorname{sgn}(\pi_k) = -1$.

*Step 2 (Sign of a single matching).* For a perfect matching $\pi$, let $r, s$ count its steps in directions $e_1, e_2$, and let $k$ be the number of its nonconstant cycles, with step counts $(r_i, s_i)$ and lengths $L_i = r_i + s_i$. If $k = 0$, then $\pi = \mathrm{id}$ has $r = s = 0$ and $\operatorname{sgn}(\pi) = +1$. For $k > 0$, no nonconstant cycle can have both $r_i, s_i$ even. Otherwise $(r_i/2, s_i/2) \in \Lambda$ (since $|G|$ is odd), and sliding a window of length $L_i/2$ along the cyclic word would hit a window with average vertical count $s_i/2$, closing a proper subcycle modulo $\Lambda$. Next, any two nonconstant cycles have the same slope $s_i/L_i$. To see this, lift their periodic words to $\mathbb{Z}^2$. Each path meets every diagonal $x+y=j$ at height $j s_i/L_i + O(1)$. If two slopes differed, the integer height difference (changing by at most $1$ per diagonal) would change sign and vanish at some diagonal, forcing the cycles to intersect. Thus all $(r_i,s_i)$ are odd integer multiples of one primitive vector, so $(r,s) \equiv (0,0) \pmod 2 \iff k \equiv 0 \pmod 2$ (including $k=0$). Since $\operatorname{sgn}(\pi) = (-1)^{r+s-k}$, we conclude

$$
\operatorname{sgn}(\pi) = -1 \quad\Longleftrightarrow\quad r \text{ and } s \text{ are both odd}.
$$

Across the three colors of a Tait coloring, the parity vectors $(r_k, s_k) \bmod 2$ sum to $(n,n) \equiv (1,1) \pmod 2$. If one color has parity $(1,1)$, the other two share the same parity and their signs cancel. If none has $(1,1)$, all three signs are $+1$. Because every perfect matching extends to a Tait coloring by $2$-coloring the even cycles of its bipartite complement, $\mathrm{Tait}_{\mathrm{int}} \neq \emptyset$ if and only if $H(p,q,t)$ admits a perfect matching with odd $r$ and odd $s$—for which a single simple directed cycle on $G$ with odd $r,s$ (completed by fixed points) suffices.

*Step 3 (Multi-row case $q \ge 3$).* Since $p, q \ge 3$ are odd, choose the unique odd $r \in [1, 2p-1]$ with $r \equiv -t \pmod p$ and set $s = q$. Because $q(p-1) \ge 2p-1$, distribute $r$ horizontal $e_1$-steps across the $q$ rows using at most $p-1$ per row, taking one $e_2$-step after each row. No row repeats before closing, vertices within each row are distinct, and the final shift gives $r + t \equiv 0 \pmod p$, producing the required simple cycle.

*Step 4 (Single-row case $q = 1$).* Here $G = \mathbb{Z}_p$ with nonconstant steps $1$ and $t$. The relabeling $a_i \mapsto a_{-i}$, $b_i \mapsto b_{-i-1}$ replaces $t$ by $p+1-t$ and reverses every vertex orientation, preserving charge divisibility, so we may assume $2 \le t \le (p+1)/2$. If $t$ is even, $p-t$ unit steps followed by one step of size $t$ form a simple cycle with odd counts $(p-t, 1)$. If $t \ge 3$ is odd and $(p,t) \neq (7,3)$, there exists a positive odd integer $b$ satisfying $p/(t-1) \le b < 2p/t$:

- If $p \le 3(t-1)$, take $b=3$ (since $p \ge 5$ and $3t \le 3(p+1)/2 < 2p$).

- If $p \ge 3t-2$ and $t \ge 7$, the interval $[p/(t-1), 2p/t)$ has length $\ge (3t-2)(t-2)/(t(t-1)) > 2$.

- For $t = 5$, the length is $\ge 2$ for $p \ge 15$, while $p=13$ takes $b=5$.

- For $t = 3$, the length is $\ge 2$ for $p \ge 13$, while $p=9, 11$ take $b = 5, 7$, leaving only $p = 7$.

Set $a = 2p - tb$ (positive and odd) and $L = a + b = 2p - (t-1)b \le p$. Distribute the $b$ long steps evenly via the periodic balanced mechanical word: at position $j \in \{0,\dots,L-1\}$, take step $t$ if $\lfloor(j+1)b/L\rfloor - \lfloor jb/L\rfloor = 1$ and step $1$ otherwise. The total displacement is $2p$. Any proper subword with $x$ unit steps and $y$ long steps closing modulo $p$ would have displacement $p$, giving $|xb - ya| = |(x+y)b - yL| < L \le p$ by telescoping floor differences, contradicting $|xb - ya| = |(x+ty)b - 2py| = p|b - 2y| \ge p$ (as $b$ is odd). Thus the cycle is simple.

*Step 5 (The exception).* For $(p,q,t) = (7,1,3)$, any permutation arising from a perfect matching satisfies $r + 3s \equiv 0 \pmod 7$ and $r + s \le 7$. The odd values $s \in \{1,3,5\}$ force $r \equiv 4, 5, 6 \pmod 7$, each violating parity or $r + s \le 7$. Thus $\mathrm{Tait}_{\mathrm{int}}(H(7,1,3)) = \emptyset$, and the relabeling of Step 4 covers $(7,1,5)$. Since the translates of $\{0,1,3\} \subset \mathbb{Z}_7$ form the Fano plane, both presentations yield the Heawood graph $H_{14}$ as a single ribbon map up to global orientation reversal.

∎

We now strengthen Theorem 6.3 from mod-$4$ divisibility to exact zero charge ($V = 0$) within every eligible Kempe class on the torus.

#### Theorem 6.4 · Exact-Zero Kempe Refinement on the Torus

Let $K$ be a finite bipartite cubic graph cellularly embedded in the oriented torus $T^2$, and let $c \in \mathrm{Tait}(K)$ have color matchings $M_0, M_1, M_2$ and mod-$2$ cycles $C_{ij} = M_i \cup M_j$. The following four conditions are equivalent.

**(1)** $4 \mid V(c)$.

**(2)** At least one of $[C_{01}], [C_{02}], [C_{12}]$ vanishes in $H_1(T^2; \mathbb{F}_2)$.

**(3)** Keeping some color matching $M_k$ of $c$ fixed, Kempe moves on its complement produce a coloring whose endpoint signs cancel along every edge of $M_k$.

**(4)** The Kempe class of $c$ contains a coloring of Vigneron charge $V = 0$.

In particular, every permitted toroidal fullerene $H(p,q,t)$ except $(7,1,3)$ and $(7,1,5)$ admits a Tait coloring with $V(c) = 0$.

**Proof**

$(1) \Leftrightarrow (2)$: By the local crossing interpretation of Cépas–Akhmetiev [13, Sec. 4.1.1, Fig. 8], $C_{01}$ and $C_{02}$ overlap precisely along the disjoint color-$0$ edges $uv \in M_0$. Surrounding each $uv \in M_0$ by a small disk meeting the four other half-edges, the four exits in positive surface order are cyclically $(1,2,1,2)$ when $\epsilon_c(u) = \epsilon_c(v)$ and $(1,2,2,1)$ when $\epsilon_c(u) = -\epsilon_c(v)$. Joining the two $1$-exits and two $2$-exits inside each disk gives a mod-$2$ crossing precisely in the first case, so

$$
[C_{01}] \cdot [C_{02}] = \sum_{uv \in M_0} \frac{\epsilon_c(u) + \epsilon_c(v)}{2} \equiv \frac{V(c)}{2} \pmod 2.
$$

On $T^2$, the mod-$2$ intersection form is the determinant on $\mathbb{F}_2^2$, which vanishes if and only if $[C_{01}] = 0$, $[C_{02}] = 0$, or $[C_{01}] = [C_{02}]$ (i.e., $[C_{12}] = [C_{01}] + [C_{02}] = 0$).

$(2) \Rightarrow (3) \Rightarrow (4)$: Relabel colors so that $[C_{12}] = 0$ in $H_1(T^2; \mathbb{F}_2)$. By cellular homology, $C_{12}$ is the mod-$2$ boundary of a sum of faces, yielding a binary face labeling $h : F(K) \to \mathbb{F}_2$ such that the two faces incident to an edge carry equal bits if and only if the edge lies in $M_0$. Direct all edges from the black to the white part, keep $M_0$ colored $0$, and give each remaining edge color $1 + h(f)$ (read in $\mathbb{Z}$ with $h(f) \in \{0,1\}$) where $f$ is the face on its left. Starting at an edge of $M_0$ with common side bit $a$, the left face of an outgoing edge occupies the following sector at a black vertex and the preceding sector at a white vertex. The positive cyclic triples are therefore $(0,2-a,1+a)$ at the black endpoint and $(0,1+a,2-a)$ at the white endpoint. Hence every vertex sees all three colors, endpoint signs cancel pairwise on every edge of $M_0$ (giving $V = 0$), and the new coloring agrees with $c$ on $M_0$ while alternating colors $1,2$ along each even cycle of $C_{12}$, differing from $c$ by Kempe moves on a subset of those cycles.

$(4) \Rightarrow (1)$: A Kempe swap on an even bicolored cycle negates an even number of vertex signs, changing $V$ by a multiple of $4$. Combining $(1) \Leftrightarrow (4)$ with Theorem 6.3 yields the exact-zero corollary for all $H(p,q,t)$.

∎

#### Remark 6.5 · Precedents, dual $K_7$ classification, fixed-matching necessity, and verification

The chirality $V/2$ appears in Cépas [12, eq. (8)] and Cépas–Akhmetiev [13, Sec. 4.1.1], and toroidal matching signs in Kenyon–Okounkov–Sheffield [17, Sec. 3.1.2]. For odd $n$, our sign criterion in Theorem 6.3 identifies $\mathrm{Tait}_{\mathrm{int}} = \emptyset$ with every matching having positive sign in the unsigned bipartite determinant, so $H(p,q,t)$ is Pfaffian (oddly oriented from $b$ to $a$). Ye and Zhang [27, Cor. 5.2, Lemma 5.3] single out the Heawood graph among nonplanar Pfaffian toroidal polyhexes. For the *existence* of a zero-charge coloring, the dual of $H(p,q,t)$ is a connected loopless $6$-regular even triangulation of $T^2$ (allowing parallel edges). Nakamoto, Noguchi, and Ozeki [25, Thm. 3, Prop. 7, Lemma 10] establish a binary dual-vertex coloring criterion that fails only when the dual contains $K_7$. Each nonmonochromatic binary triangle has exactly one equal-bit edge. Those edges select a perfect matching in the primal graph, and conversely a labeling with that matching property makes every triangle nonmonochromatic. This is the face labeling in Theorem 6.4. By connectedness and $6$-regularity, presence of $K_7$ forces the dual to be $K_7$ itself, so $pq = 7$, $p=7$, $q=1$, and the six residues $\pm 1, \pm t, \pm(t-1) \pmod 7$ must be distinct, giving $t \in \{3,5\}$. Theorem 6.4 refines this existence criterion by starting from an arbitrary eligible coloring and reaching $V=0$ within its Kempe class while preserving a suitable matching.

The matching in Theorem 6.4(3) matters. For a specified $M_0$, pairwise cancellation is possible exactly when $[C_{12}]=0$ in $H_1(T^2;\mathbb{F}_2)$. The construction in the proof gives sufficiency. Conversely orient edges from black to white. On an edge of color $j\in\{1,2\}$ assign bit $j-1$ to the left face and $2-j$ to the right face. The assignments agree between the two nonmatching edges at each vertex. Opposite endpoint signs along $M_0$ make them agree across every matched edge as well. The resulting face bits have boundary $C_{12}$. On the connected dual map they are unique up to simultaneous complementation, giving exactly two cancelling extensions.

For the direction coloring of $H(4,1,2)$, keeping color $0$ or $2$ yields only charges $\{-8,8\}$, whereas keeping color $1$ yields $\{-8,0,8\}$. In `verify_jflat_theorems.py`, exhausting all $27$ canonical maps through $pq \le 12$ confirms that of $6{,}147$ named matchings, $2{,}232$ admit exactly $2$ pairwise-cancelling extensions and $3{,}915$ admit $0$, while among $12{,}216$ labeled colorings, $816$ have $0$, $8{,}622$ have $1$, and $2{,}778$ have all $3$ suitable matchings.

The Python verifier constructs face labelings for all $8{,}001$ permitted triples with $3\le pq\le 100$. It finds $7{,}999$ colorings of charge zero with $543{,}113$ matched edges whose endpoint signs cancel. The exceptions are $(7,1,3)$ and $(7,1,5)$. For $3\le pq\le 25$ the command `jflat torus` searches each canonical map until it finds a coloring of charge zero or exhausts the colorings. It finds witnesses for $106$ of $107$ maps, covering $447$ of $449$ presentations. The remaining map is $H_{14}$. Its $48$ colorings have charges $-14,-2,2,14$ with multiplicities $3,21,21,3$, respectively.

Theorems 6.3 and 6.4 distinguish existence from a property of a given coloring. For example, all $24$ colorings of $H(4,1,2)$ are eligible, and $18$ have charge zero. On $H(4,2,0)$ the corresponding counts are $96$ and $66$ out of $96$. Ineligible colorings also occur. The direction coloring of $H(3,1,2)$ has charge $6$.

### 6.3 Flip-Parity Theorem and $P_{10}\hookrightarrow T^2$

#### Theorem 6.6 · Flip-Parity Virtual Snark Obstruction

Let $K \hookrightarrow \Sigma_g$ be a cubic ribbon web with $|\mathrm{Tait}(K)| \ge 1$ such that $V(c) \equiv 0 \pmod 4$ for every $c \in \mathrm{Tait}(K)$ (for instance, any plane cubic web admitting a Tait coloring, by the Penrose sign identity [16, pp. 13–14], see also [15]). Let $K'$ be obtained from $K$ by reversing the cyclic orientation at $m$ vertices. If $m$ is odd, then $V_{K'}(c) \equiv 2 \pmod 4$ for every $c \in \mathrm{Tait}(K')$, so $\mathrm{Tait}_{\mathrm{int}}(K') = \mathrm{Tait}_0(K') = \emptyset$.

**Proof**

Reversing the cyclic order at a vertex $v$ negates $\epsilon_c(v) \in \{+1,-1\}$, changing $V(c)$ by $\pm 2 \equiv 2 \pmod 4$. After $m$ flips, $V_{K'}(c) \equiv V_K(c) + 2m \equiv 2 \pmod 4$ for every $c \in \mathrm{Tait}(K') = \mathrm{Tait}(K) \neq \emptyset$.

∎

The hypothesis $|\mathrm{Tait}(K)| \ge 1$ excludes bridged graphs whose Tait set is already empty. Applying Theorem 6.6 to a single-vertex flip of the cube $Q_3$ gives $Q_3 \hookrightarrow T^2$ with $|\mathrm{Tait}| = 24$ and $|\mathrm{Tait}_{\mathrm{int}}| = |\mathrm{Tait}_0| = 0$. (In passing, for any connected planar bipartite cubic multigraph, Euler's formula gives $2f_2 + f_4 - f_8 - 2f_{10} - \cdots = 6$, including the bigon term $2f_2$.)

Finally, for the Petersen graph $P_{10} \hookrightarrow T^2$, we record the explicit mask-$11$ genus-$1$ rotation system:

| A | B | C | D | E |
| --- | --- | --- | --- | --- |
| $0:[1,4,5]$ | $1:[2,6,0]$ | $2:[3,7,1]$ | $3:[4,2,8]$ | $4:[0,9,3]$ |
| $5:[0,7,8]$ | $6:[1,8,9]$ | $7:[2,9,5]$ | $8:[3,5,6]$ | $9:[4,6,7]$ |

Applying the Boozer-ordered four-periodic local moves at edge $(0,5)$ yields $(L_0,L_1,K_0,K_1)$ with Tait counts $|\mathrm{Tait}| = (0,12,18,6)$ and empty eligible support $|\mathrm{Tait}_{\mathrm{int}}| = (0,0,0,0)$ at all four corners.

## 7 Open Questions and Reproducibility

The finite measurements suggest two related annihilation statements.

#### Conjecture 7.1 · Triple-Diagonal Annihilation and $E^1$-Torsion

We conjecture that every planar fullerene $K$ satisfies both of the following statements.

**(1)** The discriminant module of the one-variable state space $\langle K\rangle_{\mathbb{F}_2[E]}$ is annihilated by $E^1$, i.e., $E \langle K\rangle_{\mathbb{F}_2[E]}^\# \subseteq \langle K\rangle_{\mathbb{F}_2[E]}$.

**(2)** Over $R = \mathbb{F}_2[E_1,E_2,E_3]$, the discriminant $D = E_1E_2+E_3$ annihilates $\langle K\rangle_R^\# / \langle K\rangle_R$.

The two claims require separate arguments. Take $I=(P,D)\subset R$ with the multiplication pairing. Then $I^\#=R$ and $D$ annihilates $R/I$. After tensoring with $\mathbb{F}_2[E]$ the presentation becomes $\langle[P],[D]\mid E[P]=0\rangle$. The torsion generator $[P]$ lies in the radical. The image ideal $(E)$ has Gram entry $E^2$, so its discriminant module has exponent two. Thus grading and the three-variable annihilation alone do not imply the one-variable assertion.

#### Question 7.2 · Edge dependence and irreducible corners

Which further zero-deficit fullerenes exhibit edge-dependent $E=0$ homology? Can the direct proof of Proposition 5.1 extend to the remaining irreducible corners in Table 4?

### Scope of the verification

The proof map in `lean/README.md` lists the numbered results, their Lean declarations and the external inputs. In Section 5 Lean proves the general transfer argument, Propositions 5.1 and 5.4, Lemma 5.5 and the combinatorial conclusions of Theorem 5.6 in the generic-cut model. The inputs include the stated PL hypotheses, cyclic compatibility and the Khovanov–Robert closed evaluation and gluing laws. For Lemma 5.5 Lean takes the finite seam incidence data supplied by the interval decomposition in its proof. It derives parity from those data. The instanton conclusions use [21, Lemma 10.3] and [22, Cor. 1.3]. Lean also proves the intrinsic description of $M$ and the kernel and radical comparison under the stated hypotheses on $N$. For Lemma 5.7 Lean derives the count and induction from the stated incidence data and local replacements. For Theorem 5.8 it combines source saturation, a bound on arbitrary closed rows and the finite rank and map certificates, given the geometric and pairing identifications. The local PL cuts, the interpretation of the graded ranks and the translation argument of Corollary 5.9 are supplied here. Kernel replay accepts $45$ native computations as inputs. The three-variable certificates, the basis changes in Remark 5.3 and the extraction of the saved notebook data use separate computations. The geometric identification of the notebook lists remains an assumption.

### Reproducing the calculations

Run the commands in Table 5 from the project directory. The supplement describes the input files and the temporary workspaces.

The command `sh supplement/census.sh` regenerates the six Lean data files and compares them with the supplied copies. The command `sh supplement/reproduce.sh` reconstructs the closed pairings on both marked webs, verifies the changes of basis in Remark 5.3 and checks the three boundary colorings of Theorem 5.6. The C++ command `./jflat w4_stars` computes the orthogonal line independently in I–H coordinates. The command `./jflat c20_collars` checks the two incoming families. Python also verifies the compositions at all $30$ dodecahedral edges. The full script recomputes the graded profiles of all $203$ resolved orbits in reversed coordinates.

For the optional comparison with the saved computations in [8, Ref. 2], set `BOOZER_NOTEBOOK` to the path of the original notebook. The supplement verifies the file digest and reads the recorded cells without executing notebook code. It checks both Gram matrices through their saved Smith diagonals, the four arrow ranks and the eight kernel and complement polynomials. In the notebook the four outputs labeled `H` subtract shifted complement polynomials from kernel polynomials. For instance the $L_1$ output is $q^{-4}-q^2$. Its negative coefficient shows why these formal differences cannot be read as graded homology dimensions.

**Table 5**  Reproduction commands. Use Python 3.10 or later and keep assertions enabled in both programs. The supplement gives the input file `lifts.in` and the verification order.

| Result or calculation | Command from the project directory |
| --- | --- |
| Build the engine | `g++ -std=c++17 -O3 -Wall -Wextra -pedantic jflat_foam_engine.cpp -o jflat` |
| Thm. 1.1, Table 1, one step through $C_{40}$ | `for n in 20 24 26 28 30 32 34 36 38 40; do ./jflat sweep $n 999 0; done` |
| Two steps on $C_{36}\#15$ and $C_{38}\#16$ | `./jflat batch_file lifts.in` |
| Two steps on $C_{40}\#38$–$\#40$ | `./jflat c40_big 100 38 39 40` |
| Nanotube $C_{48}(D_{6d})$ | `./jflat tube 6 4 100` |
| Four heptagon webs and Table 2 | `./jflat extra107` |
| Thm. 1.2, Table 3, all $15$ triples | `python3 -B verify_jflat_theorems.py` |
| Thm. 1.3, all $484$ Kempe classes | `./jflat kempe` |
| Cones, stabilizers and two-step words | `python3 -B verify_jflat_theorems.py` |
| Thm. 1.4, all $293$ edge orbits | `./jflat squares all extend` |
| Table 4, all $11$ rows in reversed coordinates | `python3 -B verify_jflat_theorems.py --with-engine ./jflat` |
| All $203$ resolved transfer diagrams | `python3 -B supplement/transfer_check.py ./jflat` |
| Marked pairings, minors and Thm. 5.6 | `python3 -B verify_jflat_theorems.py` |
| Thm. 5.6, I–H coordinates | `./jflat w4_stars` |
| Thm. 5.8, both incoming families | `./jflat c20_collars` |
| Graded profiles, marked bases and $C_{20}$ | `sh supplement/reproduce.sh` |
| Thm. 1.5, $449$ presentations of $107$ maps | `./jflat torus` |
| Thms. 6.3–6.4, $8{,}001$ triples, $27$ maps, fixed matchings, $K_{3,3}$, $Q_3$ and $P_{10}$ | `python3 -B verify_jflat_theorems.py` |
| All six Lean data files | `sh supplement/census.sh` |

## References

[1] R. H. Bing, *Some aspects of the topology of 3-manifolds related to the Poincaré conjecture*, Lectures on Modern Mathematics, Vol. II, Wiley, New York, 1964, 93–128.

[2] D. Calegari, *Combinatorial Foundations*, Chapter 1 of *3-Manifolds*, [lecture notes](https://math.uchicago.edu/~dannyc/books/3manifolds/3_manifolds_chapter_1.pdf#page=15), p. 15.

[3] R. J. Daverman and G. A. Venema, *Embeddings in Manifolds*, Graduate Studies in Mathematics **106**, American Mathematical Society, 2009.

[4] J. L. Gross, T. Mansour, and T. W. Tucker, *Partial duality for ribbon graphs, I: Distributions*, European J. Combin. **86** (2020), 103084.

[5] J. F. P. Hudson, *Piecewise Linear Topology*, W. A. Benjamin, New York, 1969.

[6] A. D. Santamaría-Galvis, *Partitioning the projective plane and the dunce hat*, [`arXiv:2109.01154`](https://arxiv.org/abs/2109.01154).

[7] D. Boozer, *Computer Bounds for Kronheimer–Mrowka Foam Evaluation*, Exp. Math. **32** (2023), no. 4, 615–630, [`arXiv:1908.07133`](https://arxiv.org/abs/1908.07133).

[8] D. Boozer, *The combinatorial and gauge-theoretic foam evaluation functors are not the same*, Math. Ann. **392** (2025), no. 1, 47–56, [`doi:10.1007/s00208-024-03064-8`](https://doi.org/10.1007/s00208-024-03064-8).

[9] D. Boozer, *The combinatorial and gauge-theoretic foam evaluation functors are not the same*, preprint v1 (2023), [`arXiv:2304.07659v1`](https://arxiv.org/abs/2304.07659v1).

[10] G. Brinkmann, J. Goedgebeur, and B. D. McKay, *The generation of fullerenes*, J. Chem. Inf. Model. **52** (2012), 2910–2918, [`arXiv:1207.7010`](https://arxiv.org/abs/1207.7010).

[11] J. Goedgebeur and B. D. McKay, *Recursive generation of IPR fullerenes*, [`arXiv:1501.02680`](https://arxiv.org/abs/1501.02680), Table 3.

[12] O. Cépas, *Colorings of odd or even chirality on hexagonal lattices*, Phys. Rev. B **95** (2017), 064405, [`arXiv:1611.02925`](https://arxiv.org/abs/1611.02925).

[13] O. Cépas and P. M. Akhmetiev, *Invariants of winding-numbers and steric obstruction in dynamics of flux lines*, SciPost Phys. **7** (2019), 032, [`doi:10.21468/SciPostPhys.7.3.032`](https://doi.org/10.21468/SciPostPhys.7.3.032), [`arXiv:1907.04701`](https://arxiv.org/abs/1907.04701).

[14] M.-H. Kang, *Toroidal fullerenes with the Cayley graph structures*, Discrete Math. **311** (2011), no. 21, 2384–2395.

[15] L. H. Kauffman, *Reformulating the map color theorem*, Discrete Math. **302** (2005), 145–172.

[16] L. H. Kauffman, *A State Calculus for Graph Coloring*, preprint (2015), [`arXiv:1511.06844`](https://arxiv.org/abs/1511.06844).

[17] R. Kenyon, A. Okounkov, and S. Sheffield, *Dimers and amoebae*, Ann. of Math. (2) **163** (2006), no. 3, 1019–1056, [`arXiv:math-ph/0311005`](https://arxiv.org/abs/math-ph/0311005).

[18] M. Khovanov, *$\mathfrak{sl}(3)$ link homology*, Algebr. Geom. Topol. **4** (2004), 1045–1081, [`arXiv:math/0304375`](https://arxiv.org/abs/math/0304375).

[19] M. Khovanov and L.-H. Robert, *Foam evaluation and Kronheimer–Mrowka theories*, Adv. Math. **376** (2021), 107433, [`arXiv:1808.09662`](https://arxiv.org/abs/1808.09662).

[20] M. Khovanov and L.-H. Robert, *Conical $\mathrm{SL}(3)$ foams*, J. Comb. Algebra **6** (2022), no. 1/2, 79–108, [`arXiv:2011.11077`](https://arxiv.org/abs/2011.11077).

[21] P. B. Kronheimer and T. S. Mrowka, *Exact triangles for $\mathrm{SO}(3)$ instanton homology of webs*, J. Topol. **9** (2016), 774–796, [`arXiv:1508.07207`](https://arxiv.org/abs/1508.07207).

[22] P. B. Kronheimer and T. S. Mrowka, *A deformation of instanton homology for webs*, Geom. Topol. **23** (2019), 1491–1547, [`arXiv:1710.05002`](https://arxiv.org/abs/1710.05002).

[23] P. B. Kronheimer and T. S. Mrowka, *Tait colorings, and an instanton homology for webs and foams*, J. Eur. Math. Soc. **21** (2019), 55–119.

[24] P. B. Kronheimer and T. S. Mrowka, *The dodecahedron web and its instanton homology*, version 2, November 2026 (proposed proof), [`https://hexagonmath.org/2611.00021v2`](https://hexagonmath.org/2611.00021v2).

[25] A. Nakamoto, K. Noguchi, and K. Ozeki, *Spanning bipartite quadrangulations of even triangulations*, J. Graph Theory **90** (2019), no. 3, 267–287, [`doi:10.1002/jgt.22400`](https://doi.org/10.1002/jgt.22400).

[26] L.-H. Robert and E. Wagner, *A closed formula for the evaluation of $\mathfrak{sl}_N$-foams*, Quantum Topol. **11** (2020), 411–487, [`arXiv:1702.04140`](https://arxiv.org/abs/1702.04140).

[27] D. Ye and H. Zhang, *Face-width of Pfaffian Braces and Polyhex Graphs on Surfaces*, preprint (2009), [`arXiv:0908.1506`](https://arxiv.org/abs/0908.1506).
