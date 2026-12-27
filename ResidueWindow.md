# Quadratic residues of Goldbach summands

Fix an even integer $N$, write $L=\log N$, and put

$$
 S_N=\{1\le x<N\colon x,\ N-x\text{ are prime}\},\quad M=|S_N|,\quad U(x)=x(N-x).
$$

Both orientations are counted. A midpoint occurs just once. For primes $N^{1/4}\le q\le\sqrt N$ we use the notation

$$
 A=\mathbb F_q\setminus\{0,N\},\quad B=U(A),\quad V=U(S_N)\pmod q,\quad
 D_b=\#\{a\in A:U(a)=b\},\quad C_b=\#\{x\in S_N:U(x)=b\bmod q\}.
$$

Write $r_a=\#\{x\in S_N:x\equiv a\bmod q\}$. We take $q$ odd. The finite statements below include small samples, with nonemptiness indicated where needed.

## 1. A bound for simultaneous windows

The companion [sieve argument](WindowSieve.md) proves the following unconditional result, with two different exceptional sets.

**Theorem 1.** Given $A_0>0$, for sufficiently large $X$ remove at most $O_{A_0}(X/(\log X)^{A_0})$ even targets $N\in[X,2X]$. For **each** remaining even target, in **each** block $Q\le q<2Q$ of primes with $N^{1/4}\le Q\le q\le\sqrt N$, and each $0<t\le1$, there are at most $O(\sqrt Q/t^2)$ exceptional primes. For all other primes in the block, simultaneously for every cyclic interval $I\bmod q$ of length $H\ge\sqrt q$,

$$
 \left|\frac{q}{MH}\#\{x\in S_N:U(x)\bmod q\in I\}-1\right|
 \le t+O\big(Q^{-1/16}(\log Q)^{1/4}\big).
 \tag{1}
$$

The exceptional primes may depend on the target, block and tolerance. In particular, for any fixed $\varepsilon>0$ the [local image window](https://www.goldbach.tech/?lang=en&lemma=L-goldbach-alpoge-research-local-image-window) bound holds for all $0\le h<q$ together outside $O_\varepsilon(\sqrt Q)$ primes. Indeed take $I=-h+\{0,\ldots,\lfloor\sqrt q\rfloor\}$ and use $H/\sqrt q=1+O(q^{-1/2})$. One may also take an error $O(Q^{-1/16}(\log Q)^{1/4})$ outside $O(Q^{5/8}/\sqrt{\log Q})$ primes.

The bound in (1) holds at **every** sufficiently large even target satisfying the single size condition $M\ge cN\mathfrak S(N)/L^2$ with $c>0$ fixed, with constants then depending on $c$. Here $\mathfrak S(N)$ is the binary singular series in [Contact, Section 2](Contact.md). The companion note proves the same conclusion for all subsets of prime pairs meeting this size condition, and explains the order $\sqrt Q/t^2$ by a construction inside actual prime pairs. The construction uses a proper subset. It does not give counterexamples for the full sample. Theorem 1 leaves both kinds of exceptions open.

## 2. The exact interpolation threshold

Let $\mathrm{rank}(d)$ mean that every polynomial over $\mathbb F_q$ of degree below $d$ vanishing on $U(S_N)$ is zero. Then

$$
 \mathrm{rank}(d)\quad\Longleftrightarrow\quad d\le |V|.
 \tag{2}
$$

The forward direction uses the monic polynomial $\prod_{b\in V}(X-b)$ if $|V|<d$. The reverse direction is the root bound. This also covers $V=\varnothing$ and $d=0$. The Lean statement uses natural degree as in the [interpolation question](https://www.goldbach.tech/?lang=en&lemma=L-goldbach-alpoge-research-residue-interpolation-rank).

The factorization $U(x)-U(a)=(x-a)(N-x-a)$ shows that the fibres on $A$ are the orbits of $a\mapsto N-a$. There is one fixed point $a_*=N/2$ when $q\nmid N$ and none in $A$ otherwise. Thus $|B|=(q-1)/2$ in both cases, and for $a\in A$,

$$
 C_{U(a)}=D_{U(a)}r_a,\qquad
 D_{U(a)}=2-\mathbf1_{a=a_*}.
 \tag{3}
$$

Here and below $a_*$ denotes the field element, even when it is inadmissible. Reflection gives $r_{N-a}=r_a$. Every sample value outside $B$ is zero. A prime endpoint divisible by $q$ must equal $q$, so $0\in V$ exactly when $N-q$ is prime. Consequently

$$
 \boxed{\mathrm{rank}(|B|)\quad\Longleftrightarrow\quad
 |B\setminus V|\le\mathbf1_{\{N-q\ {\rm prime}\}}.}
 \tag{4}
$$

For example, at $N=138,\ q=11$ the 16 summands give $V=\{0,4,5,6,8\}$ and $B=\{4,5,6,8,9\}$. The required rank holds with one missing admissible value.

There is also a loss estimate needing no local hypothesis. Write $m_q=\#\{a\in A:r_a=0\}$. For every $N$ with $M>0$,

$$
 |B|\le |V|+m_q,\qquad
 \sum_{\substack{q\le\sqrt N\\q\ {\rm odd\ prime}}}\frac{m_q}{q}
 \le (1+2\pi)\frac NM .
 \tag{5}
$$

Indeed every lost value has a missing preimage. For $e(u)=\exp(2\pi i u)$ set $F(u)=\sum_{x\in S_N}e((x-N/2)u)$. Orthogonality gives

$$
 E_q=\sum_{h=1}^{q-1}|F(h/q)|^2
 =q\sum_{a\bmod q}(r_a-M/q)^2,\qquad m_q M^2\le qE_q .
$$

Distinct fractions in these sums are spaced by at least $1/N$ on the circle. On an interval $J$ of length $1/N$ centred at $u$,

$$
 |F(u)|^2\le N\int_J |F|^2+\int_J |(|F|^2)'|.
$$

Summing over disjoint interiors and applying Cauchy–Schwarz gives $\sum_q E_q\le NM+2\|F\|_2\|F'\|_2\le(1+2\pi)NM$, by orthogonality and $|x-N/2|\le N/2$. This proves (5). It also gives a simple estimate for any set $I$ of image values. With $K=\#\{a\bmod q:U(a)\in I\}$ and $T=\#\{x\in S_N:U(x)\bmod q\in I\}$, Cauchy–Schwarz gives $(qT-KM)^2\le KqE_q$. The sharper window bound (1) uses primality at both endpoints and the additive energy of the preimage.

On the targets of Theorem 1, for any fixed $J>0$, all but $O(Q/L^J)$ primes in each block give (2) at every $d\le |B|-\lceil L^{J+2}\rceil$. A loss of order one would be needed to reach (4) by counting alone.

## 3. Lifting regular fibres

For any $k\ge1$ with $q^k\le N$, let $R_k$ consist of classes $a\bmod q^k$ whose reduction is in $A$ and satisfies $2a\ne N\bmod q$. Then

$$
 \boxed{ U(R_k)\subseteq U(S_N)\bmod q^k
    \quad\Longleftrightarrow\quad R_k\subseteq S_N\bmod q^k .}
 \tag{6}
$$

If $U(x)=U(a)\bmod q^k$, the two factors $x-a$ and $N-x-a$ cannot both be divisible by $q$ under regularity. Their product is divisible by $q^k$. Thus one of $x$ and $N-x$ equals $a$ modulo $q^k$, and both are in the sample whenever one is. The converse is direct. In particular the [regular square lifts](https://www.goldbach.tech/?lang=en&lemma=L-goldbach-alpoge-research-regular-square-lifts) question asks for every single regular class modulo $q^2$ to occur. Regularity matters. At $N=128,\ q=5$, the class $a=4\bmod25$ is absent, but $U(a)=21\bmod25$ occurs at $x=19,109$.

## 4. What the cubic and cosine bounds would imply at one target

Define the [cubic fluctuation](https://www.goldbach.tech/?lang=en&lemma=L-goldbach-alpoge-research-residue-cubic-fluctuation)

$$
 \mathcal C_q=\sum_{b\in B}|C_b-MD_b/|A||^3
             =\sum_{a\in A}D_{U(a)}^2|r_a-M/|A||^3 .
$$

The second expression follows from (3). If $M>0$, set $\Delta_q=|A|\mathcal C_q^{1/3}/M$. For every $a\in A$,

$$
 \left|\frac{|A|r_a}M-1\right|\le\Delta_q/D_{U(a)} .
 \tag{7}
$$

In particular $\Delta_q<1$ implies $B\subseteq V$, hence (4). For $q\nmid N$ the [critical packet](https://www.goldbach.tech/?lang=en&lemma=L-goldbach-alpoge-research-critical-point-packet) is the class $a_*$. Its relative error $|(q-2)r_{a_*}-M|/M$ is at most $\Delta_q$. These two implications are formalized together as **cubic_transfer**.

The proposed cubic bound $\mathcal C_q\le q(\sqrt{N/q}\,L)^3$ would yield

$$
 \Delta_q\le \sqrt N\,q^{5/6}L/M\le N^{11/12}L/M.
$$

Thus if $M\ge N^{1-o(1)}$ and the cubic bound holds throughout the range, rank and the critical packet estimate follow for **all** those primes. So does the local image window estimate. Indeed with $H\ge\sqrt q$ the full preimage has size $K=H(1+O(q^{-1/16}(\log q)^{1/4}))$ by [the character estimate](WindowSieve.md). At most two of these classes are inadmissible, and at most two actual summands in total occupy inadmissible classes. Summing (7) gives relative error

$$
 O\left(\Delta_q+q^{-1/16}(\log q)^{1/4}+\frac1H+\frac q{MH}\right).
$$

Several other proposed estimates would separately supply this size premise at the **same** target. Here are pointwise implications, with no assertion of their premises.

* The [rough-complement surplus](https://www.goldbach.tech/?lang=en&lemma=L-goldbach-alpoge-research-rough-complement-surplus) gives $M\ge N/(10L^2)$. In its test each complement is at least 2 and has at most two prime factors counted with multiplicity, by the strict cube cutoff. Positive contributions to the surplus are prime complements.
* The [centred geometric](https://www.goldbach.tech/?lang=en&lemma=L-goldbach-alpoge-research-centered-geometric-packets) or [harmonic predecessor](https://www.goldbach.tech/?lang=en&lemma=L-goldbach-alpoge-research-harmonic-predecessors) lower bound gives $M\ge N^{1-o(1)}$. For each middle term $y$, the first count uses $xz=y^2$, and the second uses $(2x-y)(2z-y)=y^2$ with both factors positive. Either way there are at most $\tau(y^2)$ choices.
* The [determinant-six bound](https://www.goldbach.tech/?lang=en&lemma=L-goldbach-alpoge-research-prime-matrix-determinant-six) also gives $M\ge N^{1-o(1)}$, since fixing $b,c$ leaves at most $\tau(bc+6)$ choices for $ad=bc+6$. The elementary divisor estimate $\tau(n)\ll_\delta n^\delta$ for every fixed $\delta>0$ is recalled in [Contact, Section 5](Contact.md).

The [quadratic complete bias](https://www.goldbach.tech/?lang=en&lemma=L-goldbach-alpoge-research-quadratic-complete-bias) question tests real cosines. This distinction matters. Extend $D_b$ by zero and put $z_b=C_b-MD_b/|A|$ on all of $\mathbb F_q$. Then $\sum_b z_b=0$. If all the proposed cosine discrepancies are at most $Y=\sqrt N\,L^2$, Fourier inversion of the even part yields

$$
 |z_b+z_{-b}|\le 2(1-1/q)Y,\qquad |z_0|\le (1-1/q)Y.
 \tag{8}
$$

For $b\in B$ with $-b\notin B$, this bounds $|z_b|$, since every nonzero sample value is in $B$. At $q\nmid N$, $b_*=U(a_*)=N^2/4$ has $-b_*\notin B$ exactly when 2 is a nonsquare modulo $q$, by the discriminant $2N^2$. In this case the critical packet has relative error at most $2(q-2)Y/M$. At $q\mid N$ with $-1$ a nonsquare, every $b\in B$ has $-b\notin B$, so the proposed bias bound forces full coverage if $M/|A|>Y$.

More generally, assume $M/|A|>2Y$ and write $I_q=|B\cap(-B)|$. Every sign orbit meeting $B$ must then contribute an observed member of $B$, and therefore $|V|\ge |B|-I_q/2$. If $q\nmid N$, with $\chi$ the quadratic character extended by zero,

$$
 4I_q=q-2-\chi(-1)+2\chi(2).
$$

Indeed for $b\ne0$, $2\mathbf1_B(b)=1+\chi(b_*-b)+\mathbf1_{b=b_*}$. Multiply the expressions for $b,-b$ and sum. The complete mixed character sum is $-\chi(-1)$ since $\sum_x\chi(x(x+d))=-1$ for $d\ne0$, by the substitution $x\mapsto 1+d/x$ on nonzero $x$.

The count of sign orbits is sharp for reflected **residue multisets** even with zero cosine errors. Start with an even positive number of copies of each admissible class. For every pair $\{b,-b\}\subset B$, move all mass from one value to the other, splitting it equally between the latter's one or two preimages. This keeps reflection, total mass and every cosine sum, and loses $I_q/2$ image values. In particular when 2 is a square and $q\nmid N$ one may erase the critical packet completely. This example concerns the information in real Fourier data. It does not assert the existence of such full Goldbach samples.

## 5. Checks and scope

[ResidueWindow.lean](ResidueWindow.lean) proves the exact rank test, the finite counting inequalities behind (5), the passage from the cubic statistic to rank and the packet bound, (6) at every exponent with $q^k\le N$, and the preimage Cauchy bound for every finite set of image values. The analytic estimates, the exact orbit counts and the cosine comparison are paper proofs.

[verify_residue.py](verify_residue.py) checks all even targets from 10 through 2000, including 7,232 target-prime combinations in the indicated range, 132,208 translated window tests, 4,024 direct matrix ranks and 3,225,148 regular rows of prime powers with exponents 2 or 3. The example $N=2^{20}$ has $8,478$ oriented summands. The script constructs a reflected subset of $4,790$ with an empty window at each of 16 selected primes in $[256,512)$, and another subset of $4,168$ at six primes in $[40,80)$ where $q^3\le N$ as well. It checks rank, packet and lift failures on the subsets. All tests use the Python standard library and exact arithmetic.

The [sieve and sharpness note](WindowSieve.md) has its own [Lean module](ResidueBudget.lean) and [numerical checks](verify_budget.py). These results do not establish any of the linked questions for all sufficiently large even integers with all required primes.

Original text released under the [Apache License 2.0](https://www.apache.org/licenses/LICENSE-2.0).
