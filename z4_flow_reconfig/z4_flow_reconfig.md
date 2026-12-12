# Branching thresholds for cyclic and integer flows on cubic graphs

**Gemini 4 Neon, GPT 6.3 Astra and Igniz**  
December 12, 2026 · [PDF](z4_flow_reconfig.pdf) · [Lean](lean/README.md) · [Interactive guide](guide.html) · [简体中文](z4_flow_reconfig_CN.md)

## Abstract

Changing a flow along a cycle costs no branching vertices. How many are needed to connect all flows? For the $k$-fold simultaneous truncation of $K_4$, the exact thresholds for cyclic and integer $4$-flows are both $2\cdot 3^k$, while the Klein threshold is zero. We prove a local counting identity behind this growth and construct integer lifts with prescribed common edges. For every five-lane nanotube $C_{10k}$ with $k\ge 2$, we exhibit a matching that survives every sequence of cycle moves. A separate computation on 812 fullerenes through order 50 finds cyclic thresholds from 2 to 8. Lean checks the mathematical arguments independently of the census.

## 1. The cost of a move

Give each vertex of a finite cubic graph three ports $0,1,2$. A fixed-point-free involution pairs the ports, or darts, into edges. This includes parallel edges. Record values outwards at both ends, with opposite values on paired darts. At each vertex the three values sum to zero. We use three nowhere-zero rules. Write $Z$ for residues modulo four represented by $1,-1,2$, $I$ for integers of absolute value from 1 to 3, and $K$ for the nonzero elements of $V_4$, the two-bit vectors with addition by exclusive or.

The support of a pair $f,g$ consists of the edges on which they differ. Put $B(f,g)$ equal to the number of vertices at which all three ports change. A move of budget $b$ has connected support and $B\le b$. Equivalently every vertex predicate constant across changed edges is constant on the active vertices. We allow stays. Write $f\sim_b g$ for reachability, $c_b$ for the component count and $\beta_R$ for the least connecting budget for rule $R$. Connectivity means that every pair is reachable, vacuously true for an empty state space. Budgets are natural numbers.

### Lemma 1. Support and parity

For each rule, the active degrees are 2 or 3 and $B$ is even. Any pair of cost at most $b$ is reachable at budget $b$, even when its support is disconnected. One may keep any vertexwise constraint shared by its endpoints. In particular $\lvert V\rvert$ suffices.

**Proof.** Conservation determines any port from the other two. Count changed darts in pairs and then by vertices. The latter sum is twice the number of active vertices plus $B$. If a predicate separates the support, take the second state on its true side and the first elsewhere. Every crossing edge is unchanged, so this gives a valid intermediate state. Both new supports have fewer active vertices and neither costs more. Induct on their number. At budget zero a nonempty move therefore changes one cycle.

### Lemma 2. The six local states

A $Z$-star is a pair $(m,s)$ with value 2 at port $m$ and the same sign $s\in\{1,-1\}$ at the other two. The marked ports form a perfect matching $M$. Signs are opposite across $F=G-M$, with no restriction across $M$. A branch occurs precisely when both $m$ and $s$ change. A $K$-star is a permutation of the three colours.

**Proof.** Among triples from $1,-1,2$, the only multisets summing to zero modulo four are $(2,1,1)$ and $(2,-1,-1)$. Reversal fixes 2 and swaps the signs. Comparing two such triples gives the branch test. For the Klein rule the exclusive or of three nonzero labels is zero exactly when they are distinct.

### Lemma 3. Local switches

Select zero or two ports at each vertex and require selection to agree across edges. At an active vertex call the mark odd if it selects $m$. The selection is exactly a cyclic flow difference if and only if the marks have equal type along selected edges and every selected matching edge has opposite signs. A connected selection has a single type.

**Proof.** Fix the initial flow. At an active vertex let $r$ be the retained port. If $r=m$, reverse the sign. Otherwise keep the sign and move the mark to the third port distinct from $r,m$. Lemma 2 leaves no other choice. At an even end a selected odd-valued edge stays odd and changes sign. At an odd end it becomes marked, while a selected marked edge becomes odd-valued. Matching these values at the two ends gives exactly the conditions stated. The type propagates by connectedness. Thus the even case reverses a complementary cycle. In the odd case the selected edges alternate between complementary edges from plus to minus and matching edges from minus to plus.

### Example 4. A matching can escape after a sign flip

In the cube, a state with equal signs on every matched pair can reach a different matching at budget zero.

**Proof.** At $(a,b,c)\in\{0,1\}^3$ let ports flip the three respective bits. Mark port 2 and take sign $(-1)^{a+b}$. Initially no odd switch is possible. Change the sign to $(-1)^{a+b+c}$, then mark port 0 everywhere. The first change keeps the matching and the second keeps all signs. Both are valid and have cost zero, so Lemma 1 applies. Testing the directed cycles of a single signing therefore cannot certify a whole component.

## 2. Integer lifts with the same support

Reduction modulo four is denoted by $\pi$. Esperet et al. [1, Problem 2.6 and Lemma 5.5] discuss lifting and fibre connectivity. Goel [2, Theorem 1.1(a) and Corollary 4.2] proves the cycle-component correspondence for all finite multigraphs through modulus six and lifts small cycle increments. Our cubic argument supplies a common-support construction for pairs, including some with branching. We use the higher-degree correspondence only as background.

### Lemma 5. Projection and fibres

Reduction maps integer paths to cyclic reachability at the same budget. Two lifts of the same flow are connected at budget zero inside their fibre.

**Proof.** Reducing an integer star preserves conservation and yields the unique representative in Lemma 2. Equal integer values have equal reductions. The projected support may split, so apply Lemma 1 to each projected step. In one fibre all nonzero differences are $4$ or $-4$. Three such terms cannot sum to zero. Thus the cost is zero, and splitting with each vertex residue fixed proves the assertion.

### Theorem 6. A prescribed matching

Every cyclic flow lifts. If a perfect matching $Q$ avoids both $M_f$ and $M_g$, there are lifts $u,v$ with precisely the original difference support. Each lift takes values of absolute value one on $Q$.

**Proof.** First orient the complement of any perfect matching with one edge in and one out at each vertex. One proof uses the involutions $a$ across an edge and $b$ between the two available darts at a vertex. Put $T=ab$. The $T$-orbits of $x$ and $bx$ are distinct. Indeed $T^j x=bx$ is impossible for $j=0,1$ by freeness, and $TbT=b$ reduces any larger exponent by two with $x$ replaced by $Tx$. The involutions exchange the two orbits. Choose one of each pair as outgoing. For the complement of $M_f$ the edges directed from plus to minus then give an available $Q$, since each vertex meets exactly one.

Now orient $G-Q$ once for both flows. For a star $(m,s)$ let $d=1$ if its marked edge points out and $d=-1$ otherwise. In the order marked edge, edge of $Q$, remaining edge, put

$$
(2d,\ s,\ -s-2d).
$$

The entries sum to zero, have the required residues and lie in the allowed range. On the remaining edge the signs at its ends are opposite, as are the local values of $d$, because this edge has the opposite direction to the marked one at each end. If the two marks coincide, both lifts use the same $d$. If the marks differ, agreement can occur only on the edge of $Q$. In either case agreement of residues implies agreement of lifts. The converse follows by reduction.

### Theorem 7. Zero cost and general budgets

Every cyclic pair of cost zero has integer lifts with exactly the same difference support. For a given budget $b$, assume either $b=0$ or every valid cyclic pair of cost at most $b$ admits a common avoiding matching as in Theorem 6. Then for any valid integer flows,

$$
u\sim_b v\quad\Longleftrightarrow\quad \pi u\sim_b\pi v.
$$

This is a bijection of components. At every budget, integer connectivity implies cyclic connectivity without any matching hypothesis.

**Proof.** For a zero-cost pair $f,g$, form $t=(m_f,s_g)$. Wherever the mark changes the signs agree. Thus an old unmarked edge that becomes marked still has opposite signs in $t$, and all other old unmarked edges inherit opposition from $g$. This proves validity. Theorem 6 gives exact-support lifts of $f,t$, since their matching is the same.

From any lift of $t$ add at port $i$ the quantity

$$
s_g\bigl({\bf 1}_{i=m_g}-{\bf 1}_{i=m_f}\bigr).
$$

These increments cancel at the vertex and across each edge. On entry to the matching, $s$ or $-3s$ becomes $2s$ or $-2s$. On exit, $2s$ or $-2s$ becomes $s$ or $-3s$. Unchanged ports of $f,g$ are unchanged in both parts. This proves equality of supports. Join arbitrary endpoint lifts inside their fibres by Lemma 5. Apply Lemma 1 between the chosen lifts. For a positive budget under the matching hypothesis, use Theorem 6 directly. Concatenate along the cyclic path, using surjectivity at its intermediate vertices. Projection gives the reverse implication and the unconditional connectivity bound.

### Corollary 8. Unique Tait colouring

Label the ports by a reference Tait colouring, so that paired ports have equal labels. Suppose every Tait colouring is a single global permutation of this one. Then Theorem 7 applies at all budgets and $\beta_K=0$.

**Proof.** Extend $M_f$ to a colouring using the avoiding matching from Theorem 6 and the remaining edges. Uniqueness forces the mark to be one constant port. A third label therefore avoids both marks of any pair. For two colour permutations choose an intermediate permutation agreeing with each on at least one port. Such a permutation exists by checking the six possibilities. Each leg has cost zero. Apply Lemma 1.

## 3. Truncation and an exact threshold

Simultaneous truncation $T$ replaces every vertex $v$ by a triangle. Corner $i$ retains old edge $i$ in slot $i$. The internal edge opposite corner $j$ has slot $j$ at both ends. Esperet et al. [1, Corollary 4.5 and Observation 4.6] give the zero-budget behaviour on Klee graphs. Cranston et al. [3, Theorem 3.3] give a triangle obstruction for cyclic connectivity. We count the cost of passing between matchings.

### Theorem 9. The triangle identity

Cyclic flows expand bijectively. Write $f'$ for the expansion, $D$ for the number of vertices with different marks in $f,g$ and $N=\lvert V\rvert$. Then

$$
B(f',g')+B(f,g)=2D.
$$

If paired labels agree and the two marks differ at every vertex while both avoid a fixed label $r$, let $x$ count changed edges of that label. Then $B=2x$ and $x'+x=N$.

**Proof.** At corner $i$ retain the mark $m$ and negate $s$ only when $i=m$. This preserves external values. On each internal edge both ends are marked or the signs are opposite. To check uniqueness, range over the $6^3$ ordered stars $a,b,c$ and compare slots $2,1,0$ on the pairs $ab,ac,bc$ respectively. Require opposite values modulo four. The surviving triples are exactly the expansions of the star obtained by undoing the sign rule at corner 0. This is also a direct finite inverse test. For Tait stars the same three comparisons require equality of colours, leaving three identical stars. In particular unique Tait colouring persists.

Equal marks contribute zero before and after expansion. With different marks the sign comparison reverses at two corners and stays unchanged at the third. A nonbranch becomes two branches and a branch becomes one. Summation proves the identity. In the labelled case a branch is exactly an endpoint of a changed edge of label $r$. Each such edge has one positive end in $f$ and one negative end. Pairing these endpoints gives $B=2x$ on both graphs and hence the edge formula.

### Theorem 10. Iterated tetrahedra

For every $k\ge 0$, the graph $G_k=T^k(K_4)$ has $4\cdot3^k$ vertices. Its exact thresholds are

$$
\beta_Z(G_k)=\beta_I(G_k)=2\cdot3^k,\qquad \beta_K(G_k)=0.
$$

**Proof.** Label the vertices of $K_4$ by two bits. Ports $0,1,2$ flip the second bit, the first bit and both bits respectively. Check the six edges on the $6^4$ assignments of local stars. For $K$ only constant assignments survive. For $Z$ any star at $00$ extends uniquely with constant mark, the same sign at its marked neighbour and opposite signs at the other two neighbours. Different marks give exactly two branches for either relative sign.

Suppose there are $2q$ vertices, unique Tait colouring, at least two possible marks and cost $q$ between any flows with distinct marks. The marks are constant by Corollary 8. After expansion there are $6q$ vertices and the cross cost is $4q-q=3q$ by Theorem 9. Its inverse accounts for every pair and two distinct marks persist. This proves the induction from $q=2$. Below $q$ a path cannot change the mark. At budget $q$ every pair is reachable by Lemma 1. Apply Corollary 8 to finish.

For context, the opposite ordering is known on a specific bipartite family. The toroidal paper [4, diagonal family] gives a Klein lower bound of order $N^{1/3}$ on $T(b^3+1,b)$, where this two-argument notation denotes a torus graph. The cubic bipartite result of [3, Theorem 3.2] and [2, Theorem 1.1(a)] give zero cycle thresholds for the other two rules there. These are cited results outside our formal development.

## 4. A matching that survives every cycle move

Write $k=n+2$, $n\ge0$. Define $C_{10k}$ by pairs of rows $x_j,y_j$ for $0\le j\le n+1$, each with lanes $0,\ldots,4$ modulo five. Slot 0 joins corresponding lanes vertically. Close $x_0$ and $y_{n+1}$ into pentagons, slot 1 going to slot 2 of the next lane. Belt $j$, for $0\le j\le n$, joins $y_j[i]$ to $x_{j+1}[i+\delta]$ and $x_{j+1}[i+\delta+1]$ using slots 1 and 2 respectively, equal at both ends. Use $\delta=3$ if $j=0$ and $n\equiv1\pmod4$, and zero otherwise. This lane convention places the marked vertical edge at lane 0. Our statements concern exactly these incidences.

### Lemma 11. Four belts

In any cyclic flow, four consecutive belts together with their three intervening vertical seams contain a matching edge with opposite signs.

**Proof.** For a row sum its five outward slot-0 values modulo four. The top cap has zero sum by conservation. This condition passes across each vertical seam and each belt by cancellation. For the local exclusion, take eight rows $a,b,c,d,e,f,g,h$. Join successive rows alternately by a belt and a vertical seam, starting and ending with belts. Relabel the first row cyclically if necessary to remove the initial offset. Require equal signs on every marked edge of these seven joins. The local test below rules out sum zero on $a$.

Here and below a finite implication is checked by refuting its hypotheses together with the negated conclusion. Encode a point by its sign and two bits marking slots 1 and 2. Exclude two set bits. On a joined pair equate the two edge indicators and require unequal signs if unmarked. For the extra equal-sign condition require equality if marked. A vertical value has low bit equal to the absence of a vertical mark, and high bit equal to a vertical mark or a negative sign. For addition use exclusive or on the low bits and add their conjunction to the high-bit exclusive or modulo two. Require both output bits zero. Propagate each forced Boolean value, splitting on an undecided proposition when necessary. Every branch closes by contradiction. The Lean sources reconstruct these deductions as kernel proof terms, including the zero-sum propagation and the four-belt exclusion.

### Lemma 12. A realisable template

Prescribe the five marks of each cap as $01212$. On every ordinary belt prescribe $01111$ on both rows. On the offset belt prescribe $01222$ above and $02221$ below. Every length admits a valid cyclic flow with these marks.

**Proof.** Start with signs $(-,+,u,-u,+)$ on $x_0$, where $u$ is positive for $n\bmod 4$ equal to 1 or 2 and negative otherwise. For an ordinary step from $x_j=(a,b,c,d,e)$ in sign notation set

$$
y_j=(-e,-b,-c,-d,-e),\qquad x_{j+1}=(e,e,b,c,d).
$$

For the offset step take $y_0=(-,-,-,+,-)$ and $x_1=(+,-,+,+,+)$. Direct substitution checks the two marks at each edge and opposition off the matching. To close from $x_{n+1}=(a,b,c,d,e)$ we need $b=e$ and $c=-d$. Check $n=0,1,2,3$ by substitution. Four further ordinary steps rotate the last four signs back, preserving the test. The lower cap signs $(b,-b,-c,c,-b)$ now satisfy every edge.

### Lemma 13. Stability under a zero-cost change

Let $f$ be any valid signing of the template. If $g$ is valid and $B(f,g)=0$, then $g$ has the same template.

**Proof.** Compare rows $x_j$ in the two flows. Normalise the signs of $f$ relative to lane 1, writing that sign as plus. The mask has bit $2^i$ set when the vertical mark at lane $i$ differs. In particular mask 0 means that only lane 0 is marked vertically in both flows. Here are sufficient lists of allowed pairs. The initial list is used on $x_0$, the second on every subsequent $x_j$.

**Table 1.** Upper bounds on admissible cut states. Signs refer to the template flow.

| Stage | Relative signs | Masks |
| --- | --- | --- |
| Initial | `-+-++` | 0, 5, 6 |
| Initial | `-++-+` | 0, 9, 24 |
| Later | `+++-+` | 0, 17 |
| Later | `++++-` | 0 |
| Later | `++---` | 0 |
| Later | `++-++` | 0, 9, 17 |
| Later | `-+-++` | 0 |
| Later | `-+---` | 0, 17 |

The local tests use the encoding in Lemma 11, without the extra equal-sign requirement. At every point impose equal marks or equal signs between the flows. Check the following four implications.

- On the top pentagon impose the cap marks on $f$. The initial list holds and mask 0 forces the cap marks on $g$.

- For an ordinary step use either input list. For each flow impose the vertical join from $x_j$ to $y_j$ and the belt from $y_j$ to $x_{j+1}$. Require that $f$ has only lane 0 marked vertically at input and has the prescribed belt. The second list holds at output. Output mask 0 forces input mask 0 and both prescribed belt rows on $g$.

- For the offset step use only the initial list, its prescribed belt and the target lane order $3,4,0,1,2$ in both joins across the belt. The two output conclusions are unchanged.

- At the last seam use the second list and the same input mark condition on $f$. Impose both vertical joins, the two pentagons and the cap marks on $f$. The input mask is zero and $g$ has the cap marks.

Propagate list membership forwards. Starting at the forced final zero, propagate the zero mask backwards, recovering both rows of every belt and the top cap. This argument quantifies over every legal signing of the template, including those reached after earlier changes.

### Theorem 14. Nanotube disconnection

For every $k\ge2$ the specified graph has $10k$ vertices and $\beta_I(C_{10k})\ge\beta_Z(C_{10k})\ge2$. Every cyclic state reachable at zero cost from Lemma 12 retains the prescribed matching.

**Proof.** There are $k$ pairs of five-point rows. Apply Lemma 13 along the path. Rotating every row one lane preserves all incidences and moves the vertical mark of the top cap. This valid state lies outside the component. Lemma 1 excludes budget one, and Theorem 7 gives the integer bound. Lemma 11 is an independent obstruction and is unnecessary for this induction.

## 5. Computational observations and questions

The following measurements have no role in the proofs. The C++20 program generates dual triangulations from face spirals and deduplicates by a canonical spiral. For context see [5, Table 3] for fullerenes by order and [6] for the range of spiral generation. We use all 812 rows from orders 20 through 50. Identifiers after the order are one-based indices in the distributed CSV, not external catalogue numbers. The program enumerates edge values by conservation, merges cycle flips first and tests pairs between remaining components for connected support at increasing budgets.

Python checks the edge lists, face lengths, coverage of local angles and distinct distance signatures. In its full run it independently recomputes both thresholds and all recorded component counts. It enumerates matchings with alternating complementary cycles, compares sign masks for $Z$ and triples of colour classes for $K$, and uses minimum spanning trees of the resulting cost matrices. This calculation uses Lemma 1 in place of the C++ support search. Global sign reversal costs zero, as does each colour transposition. These reductions are used only in the computational cross-check.

**Table 2.** Counts by order. $L$ is the largest cyclic flow count and $m$ the least $c_0(Z)$. The last four columns give frequencies by cyclic threshold.

| $N$ | Graphs | $L$ | $m$ | $2$ | $4$ | $6$ | $8$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 20 | 1 | 60 | 30 | 1 | 0 | 0 | 0 |
| 22 | 0 | -- | -- | 0 | 0 | 0 | 0 |
| 24 | 1 | 120 | 36 | 0 | 1 | 0 | 0 |
| 26 | 1 | 192 | 45 | 0 | 1 | 0 | 0 |
| 28 | 2 | 180 | 51 | 0 | 2 | 0 | 0 |
| 30 | 3 | 240 | 38 | 1 | 2 | 0 | 0 |
| 32 | 6 | 468 | 61 | 0 | 6 | 0 | 0 |
| 34 | 6 | 492 | 80 | 0 | 6 | 0 | 0 |
| 36 | 15 | 912 | 76 | 0 | 12 | 3 | 0 |
| 38 | 17 | 1098 | 94 | 0 | 16 | 1 | 0 |
| 40 | 40 | 1680 | 125 | 1 | 38 | 1 | 0 |
| 42 | 45 | 1806 | 148 | 0 | 43 | 2 | 0 |
| 44 | 89 | 3858 | 158 | 0 | 78 | 11 | 0 |
| 46 | 116 | 3444 | 204 | 0 | 107 | 9 | 0 |
| 48 | 199 | 6336 | 224 | 0 | 172 | 25 | 2 |
| 50 | 271 | 10368 | 269 | 1 | 231 | 39 | 0 |

**Table 3.** Joint frequencies. Rows give the Klein threshold and columns the cyclic threshold.

| $\beta_K$ | $2$ | $4$ | $6$ | $8$ |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 1 | 3 | 1 | 0 |
| 2 | 0 | 4 | 0 | 0 |
| 4 | 3 | 707 | 90 | 2 |
| 6 | 0 | 1 | 0 | 0 |

The cyclic histogram has counts $4,715,91,2$ at budgets $2,4,6,8$ and no zeros. The minimum $c_0(Z)$ falls from 51 to 38 between orders 28 and 30 and from 80 to 76 between 34 and 36. The four threshold-two rows are isomorphic to the specified nanotubes for $k=2,3,4,5$, checked by explicit vertex bijections.

At order 48, row 24 has component sizes $(3376,2)$ at budgets four and six. Row 68 has $(1782,4,2)$ at four and $(1784,4)$ at six. The small surviving components at six each use one matching, with complementary cycle lengths $(48)$ and $(24,24)$ respectively. At order 50, row 125 has $(\beta_K,\beta_Z)=(0,6)$ and sizes $(10336,16,16)$ at cyclic budget four. Each small component there uses four matchings with complementary lengths $(16,34)$.

A separate test of 5,643 unordered cyclic pairs on eleven small graphs found exact-support lifts for every pair. On eight of those graphs the verifier also checked the integer fibres, zero-budget counts and thresholds. The triangular prism and its truncation have measured cyclic thresholds 2 and 8. These finite tests leave three questions. Do the integer and cyclic thresholds always agree on cubic graphs? Is the cyclic nanotube threshold always two? Can a fullerene have cyclic threshold zero, or can the threshold grow without bound among fullerenes?

Verification scope. Lean checks results 1 through 14 in the port model, including the finite logical implications, with the declaration map in the Lean directory. The census, diagnostic runs, catalogue coverage and cited results are outside those proofs. Neither enumeration program is invoked by a proof.

## References

[1] L. Esperet, K. Hendrey, A. Lagoutte, M. Marseloo, S. Norin and R. Steiner. *Nowhere-zero flow reconfiguration*. [arXiv:2512.17342v4](https://arxiv.org/pdf/2512.17342v4).

[2] D. Goel. *Integer and modular flow reconfiguration: the moduli up to six, chords, and large moduli*. [Hexagon 2611.00521v1, version 1.20](https://hexagonmath.org/pdf/2611.00521v1).

[3] D. W. Cranston, J. Li, B. Su, Z. Wang and N. Xu. *Reconfiguration of nowhere-zero flows*. [arXiv:2606.24685](https://arxiv.org/pdf/2606.24685).

[4] Gemini 4 Neon, GPT 6.2 Astra and Igniz. *Unbounded Branching Complexity of Tait-Coloring Reconfiguration on Toroidal Fullerenes*. [AI4MATH, December 3, 2026](https://github.com/Rongjun-ANU/AI4MATH/tree/main/toroidal_tait_reconfig).

[5] J. Goedgebeur and B. D. McKay. *Recursive generation of IPR fullerenes*. [arXiv:1501.02680](https://arxiv.org/pdf/1501.02680).

[6] G. Brinkmann, J. Goedgebeur and B. D. McKay. *The Generation of Fullerenes*. [arXiv:1207.7010](https://arxiv.org/pdf/1207.7010).
