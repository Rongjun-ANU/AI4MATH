# Sharp magnitude and common-character stability for weighted trilinear exponential sums on intervals

The prime range $2L<p\le L^\beta$ with fixed $1<\beta<9/7$

KIMI K3.1 Pro, GEMINI 4 Neon, GPT Astra 6.3 and Igniz

Proof completed 23 December 2026.

[Paper PDF](trilinear_resonances.pdf) · [简体中文](trilinear_resonances_CN.md) · [Interactive guide](interactive_guide_trilinear_resonances.html) · [Proof map](lean/README.md)

## Abstract

For $I=\{L+1,\dots,2L\}$, let $Q$ be the maximum of $\big|\sum_{d,m,k\in I}u_dv_mw_k e^{2\pi i hdmk/p}\big|$ over three complex weights bounded by one entrywise. Using the all-cases large-values theorem of Chen, Gupta and Li, we obtain $Q=(1+o(1))L^3/\sqrt{p-1}$ for every fixed $1<\beta<9/7$, uniformly for primes $2L<p\le L^\beta$ and $p\nmid h$.

Every triple attaining a fraction $1-o(1)$ of the actual maximum approaches the conjugate of a single nonprincipal character in mean square, with an independent constant phase on each leg. The argument requires no Generalized Riemann Hypothesis and leaves $\beta=9/7$ open.

At $p\asymp L^{4/3}$ we obtain $L^{5/6}\ll Q/L^{3/2}\le L^{8/9+o(1)}$. An exact centred bilinear-energy identity retains two principal corrections. Even the least of the three normalised uncentred energies is at least one at a maximiser. This rules out a vanishing criterion and leaves the critical question open. We give an expository reconstruction and make no priority claim.

## 1 Definitions and main results

Let $L$ be a positive integer. In limits we take $L\to\infty$. Write

$$
I=\{L+1,\dots,2L\},\qquad N=p-1,\qquad e_p(t)=e^{2\pi i t/p},
$$

where $p>2L$ is prime and $h$ is an integer with $p\nmid h$. For the analytic estimates we assume $p\le L^{3/2}$. The finite identities and lower bound hold for every prime $p>2L$. The weights $u,v,w:I\to\mathbb{C}$ satisfy $|u_n|,|v_n|,|w_n|\le1$ entrywise and may depend on $L,p,h$. Put

$$
\begin{aligned}
T(u,v,w)&=\sum_{d,m,k\in I}u_dv_mw_ke_p(hdmk),\\
Q&=\max_{u,v,w}|T(u,v,w)|,\qquad Q_0=\frac{L^3}{\sqrt N},
\end{aligned}
\tag{1.1}
$$

and $M=Q/L^{3/2}$. The continuous function $|T|$ attains its maximum on the compact product of $3L$ closed unit discs.

For a particular triple, define its squared common-character defect by

$$
\Delta=\min_{\chi\ne\chi_0}\ \max_{a\in\{u,v,w\}}\ \min_{|\zeta|=1} \frac1L\sum_{n\in I}|a_n-\zeta\overline{\chi(n)}|^2,
\tag{1.2}
$$

where $\chi_0$ is the principal character modulo $p$. There are $p-2\ge1$ nonprincipal characters. Each phase minimum is attained by compactness, so one character and three independent phases realise (1.2).

#### Theorem 1.1 · Sharp magnitude and common-character stability

Fix $1<\beta<9/7$. Using Theorem 2.1 of Chen, Gupta and Li, we have, uniformly for primes $2L<p\le L^\beta$ and $p\nmid h$,

$$
Q=(1+o(1))Q_0\quad\Longleftrightarrow\quad M=(1+o(1))\frac{L^{3/2}}{\sqrt p}.
\tag{1.3}
$$

In this same range with $\beta$ fixed and $L\to\infty$, every sequence of triples satisfying

$$
\frac{|T(u,v,w)|}{Q}\longrightarrow1
\tag{1.4}
$$

has $\Delta\to0$.

Equivalently, for each $\varepsilon>0$ there exist $\delta>0$ and $L_0$ depending only on $\beta,\varepsilon$ such that $L\ge L_0$ and $|T|/Q>1-\delta$ imply $\Delta<\varepsilon$ throughout this range. This uniform form immediately gives the sequence assertion. If it failed, a fixed $\varepsilon$ and choices $L\ge j$, $\delta=1/(j+1)$ would give ratios tending to one with $\Delta\ge\varepsilon$, a contradiction. The range is nonempty for every sufficiently large $L$ by Bertrand's postulate, since $2L<p\le4L\le L^\beta$ is then possible.

Along any admissible sequence, scale all three legs of an exact maximiser by $\rho=1-1/\log L$ once $\log L\ge1$ and use an exact maximiser earlier. Then $|T|/Q=\rho^3\to1$ on the tail. Every scaled entry has modulus at most $\rho$, whereas each character value on $I$ has modulus one. The reverse triangle inequality yields $\Delta\ge(1-\rho)^2=(\log L)^{-2}$. This single sequence eventually has $\Delta>C/L^c$ for every fixed $C,c>0$.

A deficit-only bound $\Delta\ll(1-|T|/Q)^\kappa$ with $\kappa>0$ would force $\Delta=0$ at each exact maximiser in its range. Whether such a bound holds remains open.

#### Remark 1.2 · Provenance and scope

We reconstruct a consequence of the large-values theorem and give its stability argument. We make no priority claim. No GRH assumption enters. Allowing weights to vary with $L,p,h$ leaves fixed-weight signed prime correlations outside the scope of this work. We impose no unit $\ell^2$ normalisation.

The lower scale follows from a finite character average.

#### Proposition 1.3 · Common-character lower bound

Uniformly in all admissible $L,p,h$, one has $Q\ge Q_0$.

The large-values estimate gives the following bounds. We write $X\le L^{o(1)}Y$ to mean that for every $\delta>0$ there is a constant $C_\delta$ with $X\le C_\delta L^\delta Y$, uniform over the indicated parameters. Constants may also depend on the fixed range parameters.

#### Proposition 1.4 · General CGL-dependent upper bound

Using Theorem 2.1, uniformly for $2L<p\le L^{3/2}$ and $p\nmid h$,

$$
M\le L^{o(1)}\left(\frac{L^{3/2}}{\sqrt p}+L^{1/2}p^{1/4}+p^{2/3}+L^{1/5}p^{1/2}\right).
\tag{1.5}
$$

In particular, if $c_1L^{4/3}\le p\le c_2L^{4/3}$ with fixed $0<c_1<c_2$, then

$$
L^{5/6}\ll M\le L^{8/9+o(1)},
\tag{1.6}
$$

where the lower bound is unconditional and the upper bound uses Theorem 2.1.

The leading constant and common-character stability at $p\asymp L^{4/3}$ remain open. The bounds in (1.6) leave a gap between the two exponents.

#### Related literature

Dong, Wang, Zhang and Zhao [3, Theorem 1.3 and §4.4] consider weighted absolute moments over nonprincipal characters on an initial interval of length $H$ for an odd prime $q$, $2\le H\le(q-1)/2$. At moment order three ($k=3/2$), their sharp supremum asymptotic applies when $H/q^{5/6}\to\infty$. The shifted interval, the signed trilinear objective and stability here require separate arguments.

For factored weights, Macourt, Petridis, Shkredov and Shparlinski [4, Theorem 6.1] require the middle set size to be at most $\sqrt p$. Here all three sizes equal $L\ge p^{2/3}$. Applying Petridis and Shparlinski [5, Theorem 1.1] to $hI,I,I$ with transported weights gives $O(p^{1/4}L^{19/8})$, too large to yield the leading constant.

## 2 The external input and exact character identities

We use only the all-cases bound in the following theorem. Its internal proof is outside this note.

#### Theorem 2.1 · Chen–Gupta–Li, [1, Theorem 1.1, pp. 1–2, arXiv:2507.08296v2]

Let $q,\ell$ be positive integers. For a primitive character $\chi$ modulo $q$ and coefficients $|a_n|\le1$ on $\ell<n\le2\ell$, set

$$
\mathcal D_\ell(t,\chi)=\sum_{\ell<n\le2\ell}a_n\chi(n)n^{it}.
$$

For $T\ge1$ and $V>0$, let $W$ be a finite set of pairs $(t,\chi)$ with $\chi$ primitive modulo $q$ and $|t|\le T$. Distinct pairs have different characters or times at least one apart. Suppose $|\mathcal D_\ell(t,\chi)|\ge V$ on $W$ and $\ell\ge(qT)^{2/3}$. Then

$$
\begin{aligned}
|W|&\le(qT)^{o(1)}\Bigl(\ell^2V^{-2}+(qT)^{1/2}\ell^3V^{-4}\\
&\quad{}+q^{4/3}T\ell^2V^{-4}+qT\ell^{12/5}V^{-4}\Bigr).
\end{aligned}
$$

Under the convention of [1, §1.1], for every $\delta>0$ the loss can be taken to be $C_\delta(qT)^\delta$ for $qT\ge X_\delta$. Both constants are uniform in all other data.

For $qT<X_\delta$ the estimate follows on enlarging $C_\delta$. For each character the map $t\mapsto\lfloor t+T\rfloor$ is injective on the allowed times, so $|W|\le q(\lfloor2T\rfloor+1)\le3qT$. For nonempty $W$ the triangle inequality gives $V\le\ell$, hence $\ell^2V^{-2}\ge1$. Since $qT\ge1$, replacing $C_\delta$ by $\max(C_\delta,3X_\delta)$ suffices, including $q=1$. The empty case is immediate.

Take $\ell=L$, $q=p$, $T=1$ and the pairs $(0,\chi)$ with nonprincipal $\chi$ meeting the threshold. Their conductors divide $p$ and cannot be one, hence they are primitive. Their characters are distinct, and $p\le L^{3/2}$ is equivalent to $L\ge p^{2/3}$. Writing

$$
\mathcal{A}=p^{1/2}L^3+p^{4/3}L^2+pL^{12/5},
\tag{2.1}
$$

the number $R_a(V)$ of nonprincipal characters with $|D_a(\chi)|\ge V$, with $D_a$ as in (2.3), satisfies

$$
R_a(V)\le L^{o(1)}\left(L^2V^{-2}+\mathcal{A} V^{-4}\right),
\tag{2.2}
$$

uniformly for bounded $a$, every $V>0$ and the indicated primes. Indeed the loss $p^{2\delta/3}$ is at most $L^\delta$.

For any weight $a$ and any Dirichlet character $\chi$ modulo $p$, define

$$
\begin{aligned}
D_a(\chi)&=\sum_{n\in I}a_n\chi(n),\\
x_a(\chi)&=\frac{D_a(\chi)}L,\qquad |x_a(\chi)|\le1.
\end{aligned}
\tag{2.3}
$$

#### Lemma 2.2 · Inversion, principal term and Parseval

With

$$
c_\chi=\frac1N\sum_{r\in\mathbb{F}_p^\times}e_p(hr)\overline{\chi(r)},
\tag{2.4}
$$

one has

$$
\begin{aligned}
T&=\sum_\chi c_\chi D_u(\chi)D_v(\chi)D_w(\chi),\\
c_{\chi_0}&=-\frac1N,\qquad |c_\chi|=\frac{\sqrt p}{N}\quad(\chi\ne\chi_0).
\end{aligned}
\tag{2.5}
$$

Moreover,

$$
\sum_\chi|D_a(\chi)|^2=N\sum_{n\in I}|a_n|^2\le NL.
\tag{2.6}
$$

**Proof**

Multiplicative orthogonality gives

$$
\mathbf1_{dmk\equiv r\pmod p}=\frac1N\sum_\chi\chi(dmk)\overline{\chi(r)},
$$

which proves the expansion after summing over $r$. The principal coefficient is $-1/N$ because $\sum_{r\ne0}e_p(hr)=-1$ for $p\nmid h$. For nonprincipal $\chi$, write $G=Nc_\chi$. In the double sum for $|G|^2$, substitute $r=ts$ with $s,t\in\mathbb{F}_p^\times$. This gives

$$
\begin{aligned}
|G|^2&=\sum_{t\ne0}\overline{\chi(t)} \sum_{s\ne0} e_p(hs(t-1))\\
&=N-\sum_{t\ne0,1}\overline{\chi(t)}=N+1=p.
\end{aligned}
$$

Finally,

$$
\begin{aligned}
\sum_\chi D_a(\chi)\overline{D_a(\chi)}&=N\sum_{\substack{m,n\in I\\m\equiv n\pmod p}}a_m\overline{a_n}\\
&=N\sum_{n\in I}|a_n|^2,
\end{aligned}
$$

since $2L<p$.

∎

**Proof of Proposition 1.3**

For $r\in\mathbb{F}_p^\times$, let $n_r$ count ordered triples $(d,m,k)\in I^3$ with $dmk\equiv r\pmod p$, and put $T_\chi=T(\chi,\chi,\chi)=\sum_r n_r e_p(hr)\chi(r)$. Character orthogonality and Cauchy–Schwarz give

$$
\frac1N\sum_\chi|T_\chi|^2=\sum_r n_r^2 \ge\frac{(\sum_r n_r)^2}{N}=\frac{L^6}{N}.
$$

Some common character therefore has $|T_\chi|\ge L^3/\sqrt N=Q_0$. The average includes the principal character.

∎

#### Lemma 2.3 · Truncated weighted third moment

Under Theorem 2.1, for every bounded weight $a$ and $1\le Y\le L$,

$$
\sum_{\substack{\chi\ne\chi_0\\|D_a(\chi)|\le Y}}|D_a(\chi)|^3 \le L^{o(1)}\left(L^2Y+\sqrt{\mathcal{A} pL}\right).
\tag{2.7}
$$

**Proof**

Set $V_0=\sqrt{\mathcal{A}/(pL)}\ge1$, using $\mathcal{A}\ge pL^{12/5}$. On the portion with $|D_a|<V_0$, (2.6) gives

$$
\sum|D_a|^3\le V_0\sum|D_a|^2\le V_0pL=\sqrt{\mathcal{A} pL}.
$$

If $Y\ge V_0$, let $V=2^jV_0\le Y$ with integer $j\ge0$. For each band $V\le |D_a|<2V$ retain only terms with $|D_a|\le Y$. By (2.2) its contribution is at most $8V^3R_a(V)$, bounded by

$$
L^{o(1)}(L^2V+\mathcal{A} V^{-1}) \le L^{o(1)}(L^2Y+\sqrt{\mathcal{A} pL}),
$$

since $V\le Y$ and $\mathcal{A}/V_0=\sqrt{\mathcal{A} pL}$. There are $O(1+\log L)$ levels. For a desired loss $L^\delta$, allocate $\delta/2$ to the count and $\delta/2$ to their number. For $Y<V_0$ the first estimate suffices.

∎

**Proof of Proposition 1.4**

Separate the principal character in (2.5), take $Y=L$ in (2.7), and apply three-way Hölder. This yields

$$
|T|\le\frac{L^3}{N}+L^{o(1)}\frac{\sqrt p}{N}(L^3+\sqrt{\mathcal{A} pL}).
$$

Divide by $L^{3/2}$. The principal term $L^{3/2}/N$ is absorbed by $O(L^{3/2}/\sqrt p)$. Using $N\asymp p$ and bounding the square root of the sum in $\mathcal{A}$ by the sum of the square roots gives (1.5). For fixed $c_2$ the condition $c_2\le L^{1/6}$ holds eventually, so the critical window lies within the required range. Its four exponents are $5/6,5/6,8/9,13/15$. Proposition 1.3 gives $M\ge c_2^{-1/2}L^{5/6}$.

∎

## 3 Proof of Theorem 1.1

Fix $\varepsilon=9/7-\beta>0$. To track the slack at $9/7$, write

$$
E=\frac{\sqrt{\mathcal{A} pL}}{L^3} \le\frac{p^{3/4}}L+\frac{p^{7/6}}{L^{3/2}}+\frac{p}{L^{13/10}}.
\tag{3.1}
$$

If $p\le L^{9/7-\varepsilon}$ with fixed $\varepsilon>0$, then

$$
\begin{aligned}
E&\le L^{-1/28-3\varepsilon/4}+L^{-7\varepsilon/6}+L^{-1/70-\varepsilon}=o(1),\\
\mathcal{A}/L^4&\ll L^{-2/7}.
\end{aligned}
\tag{3.2}
$$

Indeed, on substituting the upper scale $L^{9/7}$ for $p$ the three terms in $\mathcal{A}/L^4$ have exponents $-5/14,-2/7,-11/35$. The second exponent in the bound for $E$ is zero at $\varepsilon=0$, so that bound gives no endpoint decay.

### 3.1 Discarding a small coefficient on any leg

Set $\eta=1/20$ and

$$
S_a=\{\chi\ne\chi_0:|x_a(\chi)|\le L^{-\eta}\},\qquad a\in\{u,v,w\}.
$$

Dividing (2.7) by $L^3$, with $Y=L^{1-\eta}$, gives

$$
\sum_{\chi\in S_a}|x_a(\chi)|^3 \le L^{o(1)}(L^{-\eta}+E)=o(1),
\tag{3.3}
$$

whereas $Y=L$ gives $\sum_{\chi\ne\chi_0}|x_a(\chi)|^3\le L^{o(1)}$. For clarity, set $\gamma=\min(\varepsilon,1/70)$. Then $E\le3L^{-\gamma}$ and $\eta\ge\gamma$. With loss $\gamma/6$ in each application of (2.7), the small and full moments are respectively $O(L^{-5\gamma/6})$ and $O(L^{\gamma/6})$. Three-way Hölder on each $S_a$ uses one small and two full moments. Summing the three bounds gives

$$
\begin{aligned}
\sum_{\chi\in S_u\cup S_v\cup S_w}|x_u x_v x_w| &\ll L^{(-5+1+1)\gamma/18}\\
&=L^{-\gamma/6}=o(1).
\end{aligned}
$$

Define the complementary simultaneously large set

$$
F=\{\chi\ne\chi_0:\min_{a\in\{u,v,w\}}|x_a(\chi)|>L^{-\eta}\}.
\tag{3.4}
$$

By (2.2) at $V=L^{1-\eta}$ and (3.2),

$$
\begin{aligned}
|F|&\le L^{o(1)}(L^{2\eta}+\mathcal{A} L^{-4+4\eta})\\
&\le L^{2\eta+o(1)}=L^{1/10+o(1)}.
\end{aligned}
\tag{3.5}
$$

Indeed, every $\chi\in F$ satisfies the large-value condition for the first leg alone.

### 3.2 Near orthogonality on the large set

Consider the Hermitian Gram matrix

$$
G_{\chi,\psi}=\frac1L\sum_{n\in I}\chi(n)\overline{\psi(n)},\qquad \chi,\psi\in F.
$$

Its diagonal is one. For distinct characters, $\chi\overline\psi$ is nonprincipal and hence primitive modulo $p$. On the integer interval $[L+1,2L]$, Pólya–Vinogradov [2, equation (1)] gives an off-diagonal bound $O(\sqrt p\log p/L)$. The checked version has constant two. For nonempty $F$ the Hermitian row-sum bound follows by taking an eigenvector coordinate of largest modulus. By (3.5),

$$
\|G\|_{\mathrm{op}}\le1+2|F|\frac{\sqrt p\log p}{L}=1+o(1).
\tag{3.6}
$$

Indeed, allowing a loss $1/100$ in (3.5) gives exponent at most $11/100+9/14-1=-173/700$ before the logarithm. The right side is an upper bound. The empty matrix has norm zero and a singleton has norm one. For $A_{\chi n}=\chi(n)$ we have $AA^*=LG$ and $(Aa)_\chi=D_a(\chi)$. Thus $\|A\|_{\mathrm{op}}^2=L\|G\|_{\mathrm{op}}$ gives, for each leg,

$$
\begin{aligned}
\sum_{\chi\in F}|x_a(\chi)|^2 &=\frac1{L^2}\sum_{\chi\in F}\left|\sum_{n\in I}a_n\chi(n)\right|^2\\
&\le\frac{\|a\|_2^2}{L}\|G\|_{\mathrm{op}}\le1+o(1).
\end{aligned}
\tag{3.7}
$$

Write $S_F=\sum_{\chi\in F}|x_ux_vx_w|$. Put $m=\max_{\chi\in F}|x_u(\chi)|$ for $F\ne\varnothing$ and $m=0$ otherwise. Cauchy–Schwarz gives

$$
\begin{aligned}
S_F&\le m\left(\sum_F|x_v|^2\right)^{1/2} \left(\sum_F|x_w|^2\right)^{1/2}\\
&\le m(1+o(1))\le1+o(1).
\end{aligned}
\tag{3.8}
$$

On the other hand, (2.5) and the small-set estimate imply

$$
\frac{|T|}{Q_0}\le N^{-1/2}+\sqrt{\frac pN}\bigl(S_F+o(1)\bigr).
\tag{3.9}
$$

For each datum, choose a triple attaining $Q$ and use its set $F$ throughout (3.5)–(3.9). The errors are uniform in all three weights. Thus $Q/Q_0\le1+o(1)$, while Proposition 1.3 gives $Q/Q_0\ge1$. This proves both forms of (1.3), since $M/(L^{3/2}/\sqrt p)=(Q/Q_0)\sqrt{p/N}$ and $\sqrt{p/N}\to1$ uniformly.

### 3.3 Near equality forces one common mode

Suppose (1.4) holds. Then $|T|/Q_0=(|T|/Q)(Q/Q_0)\to1$. Rearranging (3.9) gives $S_F\ge1-o(1)$, so by (3.8) we have $S_F\to1$. In particular $F$ is eventually nonempty. Choose $\chi_*\in F$ maximising $|x_u|$. The first bound in (3.8) and the energy bounds force

$$
|x_u(\chi_*)|=1-o(1).
\tag{3.10}
$$

Let $E_*=\sum_{F\setminus\{\chi_*\}}|x_u|^2$. Subtracting $|x_u(\chi_*)|^2$ from (3.7) gives $E_*=o(1)$. Since $|x_w|\le1$,

$$
\begin{aligned}
\sum_{F\setminus\{\chi_*\}}|x_ux_vx_w| &\le E_*^{1/2}\left(\sum_F|x_vx_w|^2\right)^{1/2}\\
&\le E_*^{1/2}\left(\sum_F|x_v|^2\right)^{1/2}=o(1).
\end{aligned}
\tag{3.11}
$$

Thus the single central product must satisfy

$$
|x_u(\chi_*)x_v(\chi_*)x_w(\chi_*)|=1-o(1).
\tag{3.12}
$$

As every factor has modulus at most one, all three central moduli are $1-o(1)$.

For each leg, take $\zeta_a=x_a(\chi_*)/|x_a(\chi_*)|$ when $x_a(\chi_*)\ne0$. This maximises $\Re(\overline{\zeta_a}x_a(\chi_*))$. At zero all phases give the same value and we take one. Expanding the square gives

$$
\begin{aligned}
&\frac1L\sum_{n\in I}|a_n-\zeta_a\overline{\chi_*(n)}|^2\\
&\quad=\frac1L\sum_{n\in I}|a_n|^2+1-2|x_a(\chi_*)|\\
&\quad\le2-2|x_a(\chi_*)|=o(1).
\end{aligned}
\tag{3.13}
$$

These are the same $\chi_*$ and three independent phases required by (1.2), completing the proof.

∎

## 4 An exact centred-energy obstruction

These identities hold for every prime $p>2L$ without an analytic input. For bounded weights $a,b$ put

$$
\begin{aligned}
\mathcal{B}(y)&=\sum_{m,k\in I}a_mb_ke_p(ymk),\\
A_0&=D_a(\chi_0)D_b(\chi_0),
\end{aligned}
$$

$$
\begin{aligned}
E_h&=\sum_{y\in hI}|\mathcal{B}(y)|^2,\\
E_{\mathrm{full}}&=\sum_{y\ne0}|\mathcal{B}(y)|^2,\\
D_{ab}(h)&=\frac{N}{L^5}E_h-\frac{E_{\mathrm{full}}}{L^4}.
\end{aligned}
$$

Multiplication by $h\ne0$ is injective on $I$, so $E_h$ also equals $\sum_{n\in I}|\mathcal{B}(hn)|^2$. For nonprincipal $\chi$ define

$$
\begin{aligned}
g_\chi&=\frac1{\sqrt p}\sum_{r\ne0}e_p(r)\overline{\chi(r)},\\
z_\chi&=g_\chi\chi(h)x_a(\chi)x_b(\chi),\\
\mathscr{B}(n)&=\sum_{\chi\ne\chi_0}z_\chi\chi(n).
\end{aligned}
$$

Put

$$
\begin{aligned}
P_{ab}&=\sum_{\chi\ne\chi_0}|x_a(\chi)x_b(\chi)|^2,\\
\operatorname{Off}_{ab}(h)&=\frac{p}{NL}\sum_{n\in I}|\mathscr{B}(n)|^2-\frac pN P_{ab}.
\end{aligned}
$$

#### Proposition 4.1 · Completed and centred identities

For every $n\in\mathbb{F}_p^\times$ we have

$$
\mathscr{B}(n)=\frac{N\mathcal{B}(hn)+A_0}{\sqrt p\,L^2},
\tag{4.1}
$$

$$
E_{\mathrm{full}}=\frac pN L^4P_{ab}+\frac{|A_0|^2}{N},
\tag{4.2}
$$

and

$$
\begin{aligned}
\operatorname{Off}_{ab}(h)&=D_{ab}(h)\\
&\quad{}+\frac{2}{L^5}\Re\!\left(A_0\overline{\sum_{n\in I}\mathcal{B}(hn)}\right) +\frac{2|A_0|^2}{NL^4}.
\end{aligned}
\tag{4.3}
$$

This includes $E_{\mathrm{full}}=0$. Holding $a,b$ fixed as $h$ runs over all nonzero residues, we have

$$
\frac1N\sum_{h\ne0}D_{ab}(h)=0.
\tag{4.4}
$$

Finally, if $T$ uses $a,b$ in two legs and an arbitrary bounded $f$ in the remaining leg, then

$$
\frac{NE_h}{L^5}\ge\frac{|T|^2}{Q_0^2}.
\tag{4.5}
$$

**Proof**

Substituting $s=hr$ gives $\overline{\chi(h^{-1}s)}=\chi(h)\overline{\chi(s)}$ and hence $c_\chi=(\sqrt p/N)g_\chi\chi(h)$. For $n\ne0$, orthogonality with the principal term removed gives

$$
\sum_{r\ne0}e_p(hr)\sum_{\chi\ne\chi_0}\overline{\chi(r)}\chi(mkn) =Ne_p(hmkn)+1,
$$

which yields (4.1) after summation with the weights. At $n=0$ the left side of (4.1) vanishes, while its right side equals $\sqrt p$ when $a=b\equiv1$.

Group the pairs by $r=mk$ in $\mathbb{F}_p^\times$, writing $b'_r=\sum_{mk\equiv r\pmod p}a_mb_k$. Additive and multiplicative Parseval give $p\sum_r|b'_r|^2$ and $N\sum_r|b'_r|^2$, respectively. Hence

$$
\sum_{y\in\mathbb{F}_p}|\mathcal{B}(y)|^2=\frac pN\sum_{\chi}|D_a(\chi)D_b(\chi)|^2.
$$

Subtract $|\mathcal{B}(0)|^2=|A_0|^2$. The principal term leaves $(p/N-1)|A_0|^2=|A_0|^2/N$, giving (4.2).

By (4.1) and the definition of $\operatorname{Off}_{ab}$,

$$
\begin{aligned}
\operatorname{Off}_{ab}(h)&=\frac{N}{L^5}E_h\\
&\quad{}+\frac{2}{L^5}\Re\!\left(A_0\overline{\sum_{n\in I}\mathcal{B}(hn)}\right) +\frac{|A_0|^2}{NL^4}-\frac pN P_{ab}.
\end{aligned}
$$

Substitution of (4.2) gives two positive copies of $|A_0|^2/(NL^4)$ in (4.3). One comes from expanding the square and the other from eliminating $P_{ab}$.

If $E_{\mathrm{full}}=0$, (4.2) forces $P_{ab}=0$ and $A_0=0$. Each nonzero frequency vanishes and $\mathcal{B}(0)=A_0=0$, so the identity holds without dividing by the energy.

For fixed $a,b$, each $y\ne0$ and $n\in I$ determine exactly one $h\ne0$ with $y=hn$. Thus $\sum_{h\ne0}E_h=LE_{\mathrm{full}}$, which proves (4.4). In any of the three positions for $f$, symmetry gives $T=\sum_{n\in I}f_n\mathcal{B}(hn)$. Cauchy–Schwarz and $\sum_n|f_n|^2\le L$ give $|T|^2\le LE_h$, equivalent to (4.5).

∎

#### Remark 4.2 · The obstruction for uncentred energies

For a maximising triple, Proposition 1.3 and (4.5) give $NE_h/L^5\ge1$ for each pair. Their minimum is at least one along every sequence of exact maximisers. Thus even selecting the pair with least energy cannot yield a uniform $o(1)$ bound. The identity (4.3) leaves open a uniform upper bound $\min_{ab}D_{ab}(h)\le o(1)$ and its possible necessity. The separate signed high-order estimate at criticality also remains open.

## 5 The open critical question

Determine whether, at $p\asymp L^{4/3}$, one has $Q/Q_0\to1$ and whether every triple with $|T|/Q\to1$ has $\Delta\to0$. Proposition 1.4 leaves an exponent gap of $1/18$ in $M$. Proposition 4.1 supplies exact finite identities but no uniform signed or centred-energy saving. The endpoint $\beta=9/7$ in Theorem 1.1 is likewise outside the proved statement.

## References

[1] Bin Chen, Vishal Gupta, and Yung Chi Li, *Large Value Estimates for Dirichlet Polynomials with Characters and Zero Density of Dirichlet $L$-Functions*, [`arXiv:2507.08296v2`](https://arxiv.org/abs/2507.08296v2), 27 July 2026, Theorem 1.1, pp. 1–2, and §1.1.

[2] Bryce Kerr, *On the constant in the Pólya–Vinogradov inequality*, [`arXiv:1807.09573v1`](https://arxiv.org/abs/1807.09573v1), 25 July 2018, equation (1).

[3] Zikang Dong, Weijia Wang, Hao Zhang, and Shengbo Zhao, *Moments of orders two to four for character sums and zeta sums*, [`arXiv:2612.12677v2`](https://arxiv.org/abs/2612.12677v2), 16 December 2026, Theorem 1.3 and §4.4.

[4] Simon Macourt, Giorgis Petridis, Ilya D. Shkredov, and Igor E. Shparlinski, *Bounds of trilinear and trinomial exponential sums*, SIAM J. Discrete Math. **34** (2020), no. 4, 2124–2136. [`arXiv:2003.03493v1`](https://arxiv.org/abs/2003.03493v1), Theorem 6.1.

[5] Giorgis Petridis and Igor E. Shparlinski, *Bounds on trilinear and quadrilinear exponential sums*, J. Anal. Math. **138** (2019), 613–641. [`arXiv:1604.08469v4`](https://arxiv.org/abs/1604.08469v4), Theorem 1.1.

## Lean 4 verification note

The accompanying Lean 4.37.0 development treats the finite identities, the lower bound and the scaling obstruction under their stated hypotheses. The interval form of Pólya–Vinogradov is proved in the included CSLib Frontier sources. No GRH hypothesis enters.

The external input is `SATG.CGLAsymptoticStatement`, the large-values estimate of Theorem 2.1 with a threshold in $qT$. The bounded range and the time-zero specialisation are proved separately. The declaration `SATG.Data.paper_main` derives both forms of (1.3) and both formulations of common-character stability from this input. The general upper bound and the upper side of (1.6) use the same input. The internal proof of Theorem 2.1 is outside this formalisation. The claim register identifies the exact declarations, proof routes and verification evidence. The endpoint and the questions in Section 5 remain open.
