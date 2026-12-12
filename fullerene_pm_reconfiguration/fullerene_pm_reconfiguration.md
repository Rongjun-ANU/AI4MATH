# Exact Alternating-Cycle Reconfiguration Thresholds for Perfect Matchings of Fullerene Nanotubes

**Gemini 4 Neon, GPT 6.3 Astra and Igniz**  
December 12, 2026

## Abstract

How long a cycle must one be allowed to flip to connect all perfect matchings? For the capped tubes $G_{5,k}$ and $G_{6,k}$ of orders $10k$ and $12k$, respectively, we obtain $4k$ and $\max\{12,4k\}$ for every $k\ge 2$. We also determine the threshold inside each of the seven populated sectors of the two families. The number of matched edges across a transverse cut is constant along a matching. Changing this number costs at least $4k$ edges. Within a sector, we join prefixes of matchings that have the same last cut, extending the construction one ring at a time. A parity argument with finite potential functions gives the remaining lower bounds. Lean checks the incidence model, the single-cycle condition, the inductions and the finite certificates. A separate census compares eleven graphs.

## 1. The thresholds

A perfect matching is a set of edges meeting every vertex exactly once. A cycle is alternating if its edges occur alternately inside and outside the matching. A flip exchanges these two sets of edges. Write $\mathcal R_L(G)$ for the graph on the perfect matchings of $G$ in which a step flips a single alternating cycle of length at most $L$. Let $c(G,L)$ be its number of components. The global threshold $L_{\rm conn}$ is the least even $L\ge4$ for which $c(G,L)=1$.

Our graphs are the elongated barrels $F(p,k-2)$ of Behmaram, Došlić and Friedland [2], with $p=5$ or $6$. Set $n=k-1$. The top and bottom caps are the cycles on $u_i$ and $z_i$, respectively, with $i\in\mathbb Z/p\mathbb Z$. Belt ring $t$, for $0\le t<n$, has edges $v_i^tw_i^t$ and $v_i^tw_{i-1}^t$. The $k$ cuts consist of the edges

$$
u_iv_i^0,\qquad w_i^{t-1}v_i^t\quad(1\le t<n),\qquad w_i^{n-1}z_i.
$$

This describes $G_{p,k}$ on $2pk$ vertices. A matching has flux $\Phi$ if it uses $\Phi$ edges at each cut. We call the $q=p-\Phi$ unused positions on a cut its holes. Theorem 2.2 proves that this number is independent of the cut. The matchings of a given flux form a sector. Let $L_{\rm cross}$ be the first even bound admitting a flip between different sectors. Define $L_{\rm intra}(\Phi)$ using the graph induced on the sector of flux $\Phi$, so that every intermediate matching must have that flux. We assign threshold zero to a singleton sector and $+\infty$ to an empty minimum.

**Theorem 1.1**  For $p\in\{5,6\}$ and every $k\ge2$, the first crossing length is $4k$. The global thresholds are

$$
L_{\rm conn}(G_{5,k})=4k,\qquad L_{\rm conn}(G_{6,k})=\max\{12,4k\}.
$$

**Theorem 1.2**  The following list gives every populated sector and its exact induced threshold for $k\ge2$. The early and late columns agree when the threshold is constant.

| $p$ | $\Phi$ | $q$ | $k_0$ | Early $k<k_0$ | Late $k\ge k_0$ |
| :--- | ---: | ---: | ---: | ---: | ---: |
| 5 | 5 | 0 | — | 0 | 0 |
| 5 | 3 | 2 | 4 | 8 | 14 |
| 5 | 1 | 4 | — | 8 | 8 |
| 6 | 6 | 0 | — | 0 | 0 |
| 6 | 4 | 2 | 5 | 8 | 18 |
| 6 | 2 | 4 | — | 12 | 12 |
| 6 | 0 | 6 | — | 12 | 12 |

The fivefold family therefore attains $L_{\rm conn}/|V|=2/5$ at every length. The distinction between global and induced connectivity already matters on $G_{6,2}$. There all eight zero-flux matchings can reach one another by moves of length at most eight if the path may leave the sector. Staying in the sector requires length twelve. A tree of thirteen matchings, containing these eight matchings and five others of flux two, certifies the detour in `Fullerene.lean`.

### 1.1 Relation to earlier work

For matchable hexagonal systems, the hexagon-flip connectivity theorem of Zhang, Guo and Chen [13] gives the classical comparison. Zhang, Lam and Shiu [14] study medianity. For fullerenes, the facial-cycle result of Kutnar, Marušič and Janežič [15], Lemma 3.3, identifies the length-six graph with the hexagon resonance graph of [12]. The latter can be disconnected.

Bonamy et al. [3] study four-cycle flips. Barish and Shibuya [1] prescribe an exact cycle length. Ito et al. [9] minimize the number of arbitrary cycle flips. Liang and Zhang [10], Theorem 2.17, use flows and ladders for hexagon flips on open nanotubes. Here the caps contain pentagonal faces, and we minimize the common upper bound on all flip lengths. The branching parameter for Tait colourings in [7], Conjecture 7.1, measures a different cost.

The enumeration in Section 3 builds on the transfer method of [2]. Our connectivity proof groups partial solutions by the cut where they end, following the general idea of contracted solution graphs [17]. The new ingredients are the local extensions for these tubes and matching obstructions to flips below the asserted thresholds. For a broader account of flows and distributive lattices see [5].

## 2. The cost of crossing a belt

**Lemma 2.1**  Let $D(M,N)=|M\triangle N|$. On $G_{p,k}$, for distinct perfect matchings $M,N$, their difference is a single alternating cycle if and only if no third perfect matching $W$ satisfies

$$
D(M,W)+D(W,N)=D(M,N).
$$

**Proof**  The equality holds precisely when $W$ keeps every edge decision on which $M$ and $N$ agree. At a changed vertex there are two differing incidences. Degree one forces $W$ to take both decisions from the same matching. Consequently the choice is constant on each connected component of the difference. Conversely, one can exchange any collection of entire components. The difference has degree two on its support, so a nonempty connected difference is one cycle.

∎

**Theorem 2.2**  Consider two arbitrary caps separated by $n=k-1$ bipartite rings, $k\ge2$, with no edges skipping a layer. Each ring is a $2p$-cycle, $p\ge3$, with $p$ black and $p$ white vertices. The only connections between successive parts are matching cuts, incident to black vertices from above and white vertices from below. A full cut has $p$ edges. For a perfect matching $M$ the number $\Phi(M)$ of used edges is the same on all cuts and has the parity of each cap order. If $\Phi(M)\ne\Phi(N)$, their difference changes at least one internal edge of each cap and

$$
D(M,N)\ge 4k.
$$

If at least two sectors occur, $L_{\rm conn}\ge L_{\rm cross}\ge4k$. With full cuts, the cap distance is $2k-1$, so the bound is twice that distance plus two.

**Proof**  If a ring contains $h$ horizontal dimers, the counts in the cuts above and below it are both $p-h$. A cap with $U$ vertices has $(U-\Phi)/2$ internal dimers. Thus different fluxes differ by at least two. Each cut contributes at least two edges to the difference and so does each belt ring. Each cap contributes at least one. Summing gives $2k+2(k-1)+2=4k$. Any path between two sectors must change flux at some step. For the distance statement, assign successive heights $0,1,\ldots,2k-1$ to the top cap, the black and white classes in order and the bottom cap. An edge changes height by at most one. Following one forward edge at every level attains this distance. With all ports connected, one can always continue through a white neighbour and then the next cut.

∎

**Proposition 2.3**  The two-sector condition is necessary even for a connected simple graph with two distinct perfect matchings.

**Proof**  Take $p=3,k=2$ and a single hexagonal ring. At each of the six ports add a private leaf inside its cap. These six leaf edges are forced. The only freedom is the choice of one of the two alternating matchings of the hexagon. They both have flux zero. One hexagon flip connects them at $6<8$.

∎

**Corollary 2.4**  Within a sector of $G_{p,k}$, a chain of perfect matchings whose successive total differences are at most $L<8k$ can be refined to a path of single-cycle flips within that sector at the same bound.

**Proof**  Split a nontrivial difference at a matching $W$ from Lemma 2.1 whenever possible. Both new differences are shorter. If $W$ were outside the sector, Theorem 2.2 would charge at least $4k$ to each. Iterating the split terminates. Without a sector restriction the same splitting works at every bound.

∎

**Proposition 2.5**  From the all-vertical matching there are $\lfloor p/2\rfloor$ vertex-disjoint flips of length $4k$. They remain available in any order and reach a representative of every sector.

**Proof**  For a pair of columns $2j,2j+1$, descend the first column, cross the bottom cap edge, ascend the second and close on the top cap. The two column paths each have length $2k-1$ and alternate with the two cap edges. The flip removes two selected vertical edges per cut. Different pairs use disjoint columns. Thus choosing any $s$ pairs gives $q=2s$, and the cap parity condition exhausts the possibilities. This proves $L_{\rm cross}=4k$.

∎

![Two columns of $G_{5,3}$. The six solid edges belong to the all-vertical matching. Exchanging them with the six dashed edges changes the flux from five to three on every cut. The other columns and the remaining ring edges are omitted.](assets/bridge.svg)

**Figure 1**  Two columns of $G_{5,3}$. The six solid edges belong to the all-vertical matching. Exchanging them with the six dashed edges changes the flux from five to three on every cut. The other columns and the remaining ring edges are omitted.

## 3. Matching words and sector counts

Write $a$ for the hole set on a cut. A cap choice is a set of pairwise disjoint cap edges with endpoint set $a$. A row above the next cut assigns each $i\in a$ to $i$ or $i-1$ injectively. The image $b$ is the new hole set. Denote the horizontal edges of the assignment by $H$. A stationary row takes every $i$ to $i$.

**Lemma 3.1**  A top cap, $n$ successive rows and a compatible bottom cap encode exactly one perfect matching, and every perfect matching has exactly one such word. In comparing two words, charge each piece for its horizontal difference and the hole difference on its outgoing cut. The bottom cap pays only for its internal difference. The total charge is $D$.

**Proof**  Unused vertical positions leave exactly the indicated black vertices to match horizontally. Injectivity covers each selected white vertex once. The remaining white vertices force the next vertical edges. On a cap the two endpoint sets of its directed edges must be disjoint and cover the holes. These are precisely the degree-one equations. Taking complements on both sides of a cut preserves the symmetric difference.

∎

The equal-cardinality rule and the transfer framework appear in Lemma 5.1 and Theorem 5.2 of [2]. For the fivefold count see also their Corollary 5.5, Sachs et al. [11], Section 5, and Došlić and Zubac [4], Section 3. We give the small quotients explicitly to fix conventions.

**Proposition 3.2**  Let $N_{p,q}(n)$ count the words. Then $N_{p,0}=1$, $N_{5,4}=5^{n+1}$ and $N_{6,6}=2^{n+2}$. For the other three sectors $N_{p,q}=tQ^n b$, with row vector $t$ and column vector $b$. The triples $(t,Q,b^\top)$ are

$$
\begin{aligned} (5,2)&:\quad (5,0),\quad \begin{pmatrix}2&1\\1&3\end{pmatrix},\quad(1,0),\\[3pt] (6,2)&:\quad (6,0,0),\quad\begin{pmatrix}2&1&0\\1&2&1\\0&2&2\end{pmatrix},\quad(1,0,0),\\[3pt] (6,4)&:\quad (6,0,3),\quad\begin{pmatrix}2&2&1\\2&4&2\\2&4&3\end{pmatrix},\quad(1,0,1). \end{aligned}
$$

For $(5,2)$ an equivalent closed form is $2^nN_{5,2}=5(A_n-B_n)$, where $(5+X)^n=A_n+B_nX$ under $X^2=5$.

**Proof**  With no holes all vertical edges are forced. With one selected vertical position at width five, any next position is possible in one way. Deleting the two prescribed vertices of opposite colours from the ring leaves paths of even order. With no selected vertical positions at width six, each horizontal cycle has two choices. For the three matrices, index a state by the shorter cyclic distance between the two holes, or the two occupied columns for $(6,4)$. For each input, enumerate subsets of its holes to step left. Discard collisions and tally the output distances. This finite check gives the displayed rows for every state in a class. The vector $t$ counts top choices per class, while $b$ counts bottom choices per individual state. Induction on the rows gives the product. Finally, if $(a_n,b_n)^\top=Q^n(1,0)^\top$ for the first matrix, multiplication by $5+X$ gives $A_n=2^n a_n+B_n$ and $2B_n=2^n b_n$ by induction from $(1,0)$. This yields the closed form.

∎

## 4. Extending a connected set of prefixes

A prefix consists of a top cap followed by $r$ rows, including the last outgoing cut. A fibre consists of all prefixes of the same length with a fixed last hole set. Join prefixes in a fibre when their total difference is at most $B$. Appending the same legal suffix preserves all differences. We only apply the single-cycle refinement after completing the words.

**Lemma 4.1**  The following data apply to the four sectors with $0<q<p$. At length $d$ every $q$-subset is attainable. At length $d+1$ each fibre is connected at bound $B$.

| $p$ | $q$ | $d$ | $B$ | Prefixes at $d+1$ | Fibres |
| :--- | ---: | ---: | ---: | ---: | ---: |
| 5 | 2 | 1 | 14 | 50 | 10 |
| 5 | 4 | 0 | 8 | 25 | 5 |
| 6 | 2 | 2 | 18 | 210 | 15 |
| 6 | 4 | 1 | 12 | 417 | 15 |

Two local properties also hold. First, let $T:a\to b$ be a nonstationary row and let $I_a$ be stationary at $a$. One can replace $I_a,T$ by $X:a\to c$ and $Y:c\to b$ at cost at most six, with the integer left-step mask of $Y$ strictly smaller than that of $T$. Secondly, order compatible bottom caps by their edge masks. From any cap other than the least, one can reach a smaller cap by changing a last row and the cap at cost at most eight for some common input to that row.

**Proof**  Number cap edge $\{i-1,i\}$ and left step $i\mapsto i-1$ by bit $i$, starting at zero. Generate the top choices and extend each prefix by every injective row of Lemma 3.1. At depth $d$ check the list of terminal sets against all $q$-subsets. At depth $d+1$ partition by the terminal set. Give each prefix a nonnegative rank and a parent index. Every entry other than the first must point to an entry of smaller rank at distance at most $B$. This proves connectivity by descent. For each $a,T$ enumerate the two rows $X,Y$ and check the first property. For each nonminimal cap enumerate the smaller caps, common inputs and two final rows for the second property. The kernel checks the ranks and parents in `Base.lean` and all local choices in `Upper.lean`. The checks use only the word enumeration and edge costs.

∎

**Proposition 4.2**  For $n\ge d+1$ all complete words of the specified sector are connected by differences of size at most $B$.

**Proof**  Stationary rows preserve attainability at every length beyond $d$. Suppose the fibres at length $r+1$ are connected and $r\ge d$. In a prefix of length $r+2$ ending with $T:a\to b$, first change its preceding prefix, within the fibre at $a$, to one ending in $I_a$. Such a prefix exists because $a$ is attainable at length $r$. Apply the first local replacement in Lemma 4.1 whenever $T$ is nonstationary. The last left-step mask strictly decreases. Repeating gives a prefix ending in $I_b$.

Two normalized prefixes ending at $b$ now have the same last row. Connect them by the induction hypothesis on their preceding prefixes. This proves fibre connectivity at every length $n\ge d+1$.

For a complete word with a nonminimal bottom cap, choose the last-row replacement from Lemma 4.1. Its input is attainable at length $n-1$. Use fibre connectivity to reach that last row without changing the cap. Perform the replacement and descend in cap order. All words can thus reach the least cap. Their prefixes then belong to one fibre. Every step costs at most $B$, since $B\ge8$.

∎

**Lemma 4.3**  The upper bounds of Theorem 1.2 hold for every $k\ge2$.

**Proof**  The two-hole sectors require bound eight before the change in threshold. For $(p,q)=(5,2)$ the complete lists at $n=1,2$ have sizes $10,25$. For $(6,2)$ the lists at $n=1,2,3$ have sizes $12,30,84$. For $(6,4)$ at $n=1$ there are 33 words and we use bound twelve. The rank test of Lemma 4.1 on each complete list proves these six claims. Proposition 4.2 covers all other lengths in the four rows of that lemma.

With $q=0$ there is just one word. With $q=p=6$, the two end hexagons and each 12-cycle of the belt can be changed independently. In all cases the bound used is strictly below $8k$, so Corollary 2.4 gives paths of genuine single-cycle flips.

∎

## 5. Lower bounds inside a sector

**Lemma 5.1**  The sectors $(p,q)=(5,2),(5,4),(6,2)$ require length at least eight. The sector $(6,6)$ requires length at least twelve.

**Proof**  Compare all prefixes with one row. In the first three cases any two with different top caps have difference at least eight. For $(6,6)$ any two with different first rows differ in at least twelve edges. These checks use all ordered pairs in the four finite prefix lists. In each case there are two complete one-row words differing in the indicated feature. Appending stationary rows just before the bottom cap preserves that distinction. Extra rows never decrease the cost already paid on the initial prefix. Hence shorter steps preserve a feature taking at least two values.

∎

Mark the two cap edges with index zero and the edge $v_0^tw_{p-1}^t$ of each ring. Define $\sigma(M)$ as the parity of the marked edges in $M$. Vertical edges make no contribution.

**Proposition 5.2**  In the three sectors below, two matchings with different $\sigma$ have difference at least $B$ for every $n$. Both parities occur at every $n\ge m$.

| $p$ | $q$ | $m$ | $B$ | States | Arcs |
| :--- | ---: | ---: | ---: | ---: | ---: |
| 5 | 2 | 3 | 14 | 200 | 2450 |
| 6 | 2 | 4 | 18 | 450 | 5832 |
| 6 | 4 | 1 | 12 | 450 | 22050 |

**Proof**  Use states $(a,b,e)$ with two $q$-subsets and one bit. The subsets are the last holes of a pair of prefixes and $e$ is their running parity difference. For an admissible cap hole set $a$, let $P(a)$ be its cap matching. It is unique here because $q<p$ and each run of holes must pair internally. For an edge set $J$ write $\epsilon(J)$ for the parity of its marked edges.

Provide a nonnegative integer label $D_*(a,b,e)$ at every state. At a pair of top caps set $J=P(a)\triangle P(b)$ and check

$$
D_*(a,b,\epsilon(J))\le |J|+|a\triangle b|.
$$

For every pair of legal rows $(a,c,H)$ and $(b,d,K)$ and each bit $e$, check

$$
D_*(c,d,e\oplus\epsilon(H\triangle K))\le D_*(a,b,e)+|H\triangle K|+|c\triangle d|.
$$

Finally, whenever $e\oplus\epsilon(P(a)\triangle P(b))=1$ at the bottom, check

$$
D_*(a,b,e)+|P(a)\triangle P(b)|\ge B.
$$

The labels in `Labels.lean` pass all three checks. The generator computes shortest paths. Only the displayed inequalities are needed in the proof. Adding them along the walk of any pair of complete words cancels all intermediate labels. By Lemma 3.1 the remaining cost is exactly $D(M,N)$.

The finite lists of complete words at $n=m$ contain both parities. To locate witnesses, put $s=2p/q$ and start pairs at columns $js,js+1$ for $0\le j<q/2$. For $m=s-2$ rows move each first hole left and keep its partner fixed. Compare this with the stationary choice on pairs $js+1,js+2$. Only the first left step out of column zero crosses the seam. The kernel checks existence directly on the three lists. Inserting stationary rows at the bottom preserves the bit and proves existence for every larger length.

∎

**Proof of Theorem 1.2**  Every path in the induced sector between the two parities has a first step changing the bit. Proposition 5.2 bounds its length below by $B$. Lemma 5.1 supplies the remaining positive lower bounds. Proposition 3.2 gives the singleton cases. Together with Lemma 4.3 these bounds give precisely Theorem 1.2.

∎

### 5.1 Components at bound eight

There is a sharper description at bound eight. Call a word even or odd according to $\sigma$. The next two statements use the three rows of Proposition 5.2, with the same $m$ and $B$.

**Theorem 5.3**  Two words in the same sector are connected inside it at bound eight if and only if their parities agree and, when $n=m$ and both are odd, the words are identical. At $n=m$ the numbers of odd words are $5,6,3$, respectively, in table order.

**Proof**  Proposition 5.2 makes parity invariant at eight. Before $m$, Lemma 4.3 connects the whole sector at eight. At $m$, compare the odd words in pairs. All distinct pairs have distance greater than eight. The even lists of sizes $70,252,30$ pass the rank test of Lemma 4.1 at eight. For $(6,4)$ at $n=2$ both lists pass, with sizes $153,72$.

Refine a fibre by recording the seam bit of the prefix as well as its terminal holes. Take depths $d'=3,4,2$, respectively. At depth $d'$ each hole set occurs with both bits. At depth $d'+1$ the lists contain $625,2766,3105$ prefixes. Partition each list by the refined data. Each part passes the rank test at eight. In the first local replacement of Lemma 4.1 require also that $X,Y$ together have the same marked parity as $T$. The finite search succeeds for every input.

Repeat the induction in Proposition 4.2 for prefixes with equal terminal data and equal bit. Before splitting the last row, choose a prefix with the required bit and append a stationary row. This keeps the bit. The local replacement also keeps the bit, so the normalized prefixes still agree in parity. Deleting their common stationary row preserves agreement. The induction gives a chain in the original fibre between any two such prefixes.

During descent to the least bottom cap, prescribe the bit just before the replacement row so that appending that row gives the current prefix bit. Both choices are available. Every completed step costs at most eight and so preserves $\sigma$. At the least cap, equal complete bits imply equal prefix bits. Join the prefixes, keep the common bottom cap and apply Corollary 2.4. The data for the refined rank tests are in `SignedTrees.lean`.

∎

**Proposition 5.4**  At $n=m$ each odd word admits a single flip of length $B$ to an even word with the same bottom cap and last cut. At every $n\ge m$ at least one such flip exists.

**Proof**  For each odd word at $m$, search the even list for the same bottom data and distance $B$. All searches succeed. Inserting a common stationary row immediately before the cap preserves the bottom data, both bits and the distance. Suppose a third word splits the distance as in Lemma 2.1. It stays in the sector because $B<8k$. One part changes parity, so already costs at least $B$. The other part then costs zero, contradicting distinctness. Thus the difference is a single cycle.

∎

## 6. From sectors to the full graph

**Lemma 6.1**  On $G_{6,2}$ there is a matching isolated through length ten, even when flux changes are allowed.

**Proof**  Use top holes $\{0,1,3,4\}$ and bottom holes $\{1,2,4,5\}$. In the single ring, take left steps at $0,3$ and straight steps at $1,4$. Call the resulting matching $A$. Enumerating the top choices, legal rows and bottom completions of Lemma 3.1 over all four sectors gives

| $D(A,M)$ | 0 | 12 | 14 | 16 | 18 | 20 | 24 |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Count | 1 | 12 | 8 | 9 | 16 | 4 | 4 |

The kernel checks the histogram and, separately, that every matching other than $A$ has distance at least twelve.

∎

**Proof of Theorem 1.1**  Proposition 2.5 joins a representative of every sector to the all-vertical matching. At width five the bound fourteen first occurs at $k=4$, when $4k=16$. At width six the bound eighteen first occurs at $k=5$, when $4k=20$. Thus every sector is connected by the claimed global bound. Theorem 2.2 gives the lower bound $4k$. The only shortfall is $G_{6,2}$, covered by Lemma 6.1. This completes the proof.

∎

## 7. Computational comparisons and open questions

### 7.1 Scope of the proofs

The Lean library starts from degree one at each cap and ring vertex. It encodes connectivity of the changed edges by the absence of a nonconstant binary labelling that agrees at incident changed edges. The predicate for a path requires every vertex on it to satisfy the prescribed sector condition. Minimality is checked against every natural bound. The proof of Theorem 1.2 uses exhaustive checks at fixed depths and an induction for all larger lengths. The kernel verifies each finite certificate. Neither the certificate generator nor the two census programs is an oracle for these proofs. The theorem map and replay instructions accompany the sources.

### 7.2 A separate census

The next table reports computations. Both programs generate each graph from its construction and compare all component counts at successive even bounds from four through connectivity. We give the matching count $N$, the number $c_6=c(G,6)$ of components at six and the final threshold. The last two rows use conventional fullerene names [6]. The full profiles and symmetry labels are outside the formal proof.

| Graph | $\lvert V\rvert$ | $N$ | $c_6$ | $L_{\rm conn}$ |
| :--- | ---: | ---: | ---: | ---: |
| $G_{5,2}$ | 20 | 36 | 36 | 8 |
| $G_{5,3}$ | 30 | 151 | 61 | 12 |
| $G_{5,4}$ | 40 | 701 | 91 | 16 |
| $G_{5,5}$ | 50 | 3376 | 121 | 20 |
| $G_{5,6}$ | 60 | 16501 | 151 | 24 |
| $G_{6,2}$ | 24 | 54 | 48 | 12 |
| $G_{6,3}$ | 36 | 272 | 110 | 12 |
| $G_{6,4}$ | 48 | 1782 | 174 | 16 |
| $G_{6,5}$ | 60 | 12740 | 248 | 20 |
| $C_{28}(T_d)$ | 28 | 75 | 51 | 12 |
| $C_{60}(I_h)$ | 60 | 12500 | 583 | 12 |

Among the three 60-vertex examples, the graph with the most components at six is the first to become connected. On $G_{6,5}$ the counts at bounds $4,6,\ldots,20$ are $12740,248,26,26,10,10,10,4,1$. On $G_{6,2}$ the component sizes at eight and ten are $51,1,1,1$. Four zero-flux matchings each admit three direct crossings at eight. The other four have none, but each can first flip a cap hexagon.

A cubic example illustrates Proposition 2.3. Start with $G_{6,3}$. Replace each cap by the 12-cycle $W_0,A_0,W_1,A_1,\ldots,W_5,A_5$, using the $A_i$ as ports. Add two vertices per cap, one adjacent to $W_0,W_1,W_2$ and the other to $W_3,W_4,W_5$. The Python program finds 19161 perfect matchings on the resulting 52 vertices, all of flux two. Flips on eight squares, eighteen hexagons and two octagons suffice to connect them. This example has square faces and lies outside the fullerene families.

### 7.3 Further questions

For each admissible order $v$, let $f(v)$ be the largest global threshold over all fullerenes of that order. Is $\limsup_{v\to\infty} f(v)/v=2/5$? The fivefold family gives the candidate value. The 5770 isomers through order 60 in the tabulation of [16], Table 3, suggest a finite survey using [8]. Our eleven examples do not constitute that survey.

For other fixed caps or larger circumferences, when do bounded-length flips connect each sector uniformly in the number of rings? A sufficient local test could look for connected fibres and decreasing replacements of the kind used in Section 4. For spherical fullerenes with isolated pentagons, is the global threshold bounded by a constant times the diameter?

## References

**[1]** R. D. Barish and T. Shibuya, *Reconfiguring planar perfect matchings via bounded length alternating cycles*, in *Fundamentals of Computation Theory* (FCT 2025), Lecture Notes in Computer Science **16106** (2025), 45–56. [Publisher record](https://doi.org/10.1007/978-3-032-04700-7_4).

**[2]** A. Behmaram, T. Došlić, and S. Friedland, *Matchings in $m$-generalized fullerene graphs*, Ars Mathematica Contemporanea **11** (2016), 301–313. [Publisher record](https://doi.org/10.26493/1855-3974.882.539).

**[3]** M. Bonamy, N. Bousquet, M. Heinrich, T. Ito, Y. Kobayashi, A. Mary, M. Mühlenthaler, and K. Wasa, *The perfect matching reconfiguration problem*, [arXiv:1904.06184](https://arxiv.org/abs/1904.06184) (2019).

**[4]** T. Došlić and I. Zubac, *Partition of $\pi$-electrons among the faces of fullerene graphs and possible applications to fullerene stability*, MATCH Commun. Math. Comput. Chem. **80** (2018), 267–279.

**[5]** S. Felsner and K. Knauer, *Distributive lattices, polyhedra, and generalized flows*, European Journal of Combinatorics **32** (2011), 45–59.

**[6]** P. W. Fowler and D. E. Manolopoulos, *An Atlas of Fullerenes*, Clarendon Press, Oxford, 1995.

**[7]** Gemini 4 Neon, GPT 6.2 Astra and Igniz, *Branching Complexity of Tait-Coloring Reconfiguration on Plane Cubic Graphs and Fullerenes*, AI4MATH preprint, December 2, 2026, Conjecture 7.1.

**[8]** K. Coolsaet, S. D'hondt, and J. Goedgebeur, *House of Graphs 2.0: A database of interesting graphs and more*, Discrete Applied Mathematics **325** (2023), 97–107. [Fullerene catalogue](https://houseofgraphs.org/meta-directory/fullerenes).

**[9]** T. Ito, N. Kakimura, N. Kamiyama, Y. Kobayashi, and Y. Okamoto, *Shortest reconfiguration of perfect matchings via alternating cycles*, [arXiv:1907.01700](https://arxiv.org/abs/1907.01700) (2019).

**[10]** L. Liang and H. Zhang, *The resonance graphs of nanotubes and toroidal polyhexes*, [arXiv:2609.19766](https://arxiv.org/abs/2609.19766) (2026), Theorem 2.17.

**[11]** H. Sachs, P. Hansen, and M. Zheng, *Kekulé count in tubular hydrocarbons*, MATCH Commun. Math. Comput. Chem. **33** (1996), 169–241.

**[12]** N. Tratnik and P. Žigert Pleteršek, *Resonance graphs of fullerenes*, Ars Mathematica Contemporanea **11** (2016), 425–435.

**[13]** F. Zhang, X. Guo, and R. Chen, *Z-transformation graphs of perfect matchings of hexagonal systems*, Discrete Mathematics **72** (1988), 405–415.

**[14]** H. Zhang, P. C. B. Lam, and W. C. Shiu, *Resonance graphs and a binary coding for the $1$-factors of benzenoid systems*, SIAM Journal on Discrete Mathematics **22** (2008), 971–984.

**[15]** K. Kutnar, D. Marušič, and D. Janežič, *Fullerenes via their automorphism groups*, MATCH Commun. Math. Comput. Chem. **63** (2010), 267–282.

**[16]** J. Goedgebeur and B. D. McKay, *Recursive generation of IPR fullerenes*, [arXiv:1501.02680](https://arxiv.org/abs/1501.02680) (2015), Table 3.

**[17]** P. Bonsma and D. Paulusma, *Using contracted solution graphs for solving reconfiguration problems*, 41st International Symposium on Mathematical Foundations of Computer Science (MFCS 2016), LIPIcs **58** (2016), 20:1–20:15. [Publisher record](https://doi.org/10.4230/LIPIcs.MFCS.2016.20).
