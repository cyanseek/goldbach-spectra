# A sharp boundary for a prime omission and records at fixed indices

Let $p=p_0<p_1<p_2<\cdots$ be consecutive primes,
$P(x)=\prod_{\ell\le x}\ell$ over primes, and
$Y_{p,j}=P(p_j)/p$. A totient record is an integer $n$ with
$\varphi(u)>\varphi(n)$ for every $u>n$. The family and two prime
windows $E(2),E(3)$ are defined by
[Das, Eyyunni and Patil, Definition 1.7](https://arxiv.org/pdf/1907.09923#page=3).
Their [Questions 6 and 7](https://arxiv.org/pdf/1907.09923#page=20)
ask about $\{p_1p_2/p\}$, all starts of $E(2)$ from $11$, and infinitely
many starts of $E(3)$.

Section 1 proves an unconditional sufficient condition with a sharp
equality test. Section 2 resolves all indices at the two fixed starts
$11,13$. In particular the same start $13$ defeats every index $j\ge4$.
Sections 3–5 give computations up to two stated endpoints using external
prime-gap tables. The ordinary limit in Question 6 and the all-primes
claim in Question 7 remain open here.

## 1. Replacing the square by a product

For an integer $r\ge1$ let $P_r(x)=\prod_{r<\ell\le x}\ell$ over primes,
let $B_r$ consist of positive integers with all prime factors greater
than $r$, and write
$$
 S_r(n)=n\prod_{\ell\mid n}(1-r/\ell)\qquad(n\in B_r).
$$
The record condition on $B_r$ is that $S_r(u)>S_r(n)$ for all $u\in B_r$
with $u>n$. This is [Defant's definition](https://math.colgate.edu/~integers/p18/p18.pdf)
and $r=1$ recovers Euler's totient.

**Theorem.** Suppose $r<p<v$ with $p,v$ primes. Let $l$ be the largest
prime below $v$ and $D=v-p$. Assume $D<p-r$.

* If $D(l-p)<2(p-r)$, then $P_r(v)/p$ is a record.
* If $D(l-p)=2(p-r)$, then $P_r(v)/p$ fails to be a record **if and only
  if** $l+D+2$ is prime.

Thus for $j\ge2$, $r=1$ we may use
$$
 (p_j-p)(p_{j-1}-p)<2(p-1)                                \tag{1}
$$
alone since $p_{j-1}-p\ge2$ for odd $p$. This improves the sufficient
condition $(p_j-p)^2<2(p-1)$, especially when the last gap is large.
For $j=1$ the product is zero. The case $j=1$, $r=1$, $D<p-1$
is already covered by [Masser and Shiu, Theorem 1](https://msp.org/pjm/1986/121-2/pjm-v121-n2-p11-s.pdf).

**Proof.** Put $P=P_r(l)$, $n=Pv/p$ and
$\rho(t)=S_r(t)/t$. If $u>n$ with $S_r(u)\le S_r(n)$, we have
$$
 \frac{S_r(u)}{S_r(P)}\le1+\frac D{p-r}<2,\qquad
 \frac{\rho(u)}{\rho(P)}
 <\frac{\rho(n)}{\rho(P)}=1+\frac{rD}{v(p-r)}
 <\frac{l}{l-r}.
$$
Having fewer prime factors than $P$ would contradict the density bound,
since the density is minimized by the least eligible primes. Having
more would give $S_r(u)/S_r(P)\ge v-r>2$, and repetition at the same
number of distinct primes would cost a factor at least two. Thus $u$ is
squarefree with the same support size. When $r=1$, the prime $2$ cannot
be missing, as replacing it alone costs at least $v-1$ in shifted ratio.

Pair each extra prime $e\ge v$ of $u$ with a missing prime $b\le l$ of
$P$, and put $C=\sum(e-b)$. This is even, as is $D$. On one side
$$
 1-C/v\le\prod b/e=P/u<P/n=1-D/v,
$$
using $\prod(1-\xi_i)\ge1-\sum\xi_i$ with $\xi_i=(e-b)/e$.
On the other side
$$
 1+C/(l-r)\le\prod\left(1+\frac{e-b}{b-r}\right)
 = S_r(u)/S_r(P)\le1+D/(p-r).
$$
Hence
$$
 D+2\le C\le D+\frac{D(l-p)}{p-r}.
$$
This is impossible under the strict inequality of the theorem.
At equality every estimate in the shifted product must be sharp,
so there is exactly one pair and its missing prime is $l$. The only
possible extra prime is $q=l+D+2$. Conversely, if this is prime,
$u=Pq/l$ works because
$$
 pq-vl=2p-D(l-p)=2r,\qquad (p-r)(q-r)=(v-r)(l-r).
$$
This proves both statements. $\square$

For an actual equality case take $r=1$, $p=97$, $l=109$, $v=113$.
Then $D(l-p)=16\cdot12=192$, and $q=127$ is prime. Thus $Y_{97,5}$
has a strictly larger competitor with the same totient. The equality
case cannot be included without a qualification.

## 2. Two starts, all indices

**Theorem.** For every positive integer $j$,
$$
 \begin{aligned}
 Y_{11,j}\text{ is a record} &\ \Longleftrightarrow\ j\le4,\\
 Y_{13,j}\text{ is a record} &\ \Longleftrightarrow\ j\le3 .
 \end{aligned}                                               \tag{2}
$$
In both cases every failure has a squarefree competitor with exactly
the same number of distinct prime factors. The proof of (2) is
independent of any large table of prime gaps.

**Proof of the failures.** For $v\ge31$ prime, $3P(v)/31$ beats
$P(v)/11$, since $33>31$ and $3(11-1)=31-1$. Similarly $3P(v)/37$
beats $P(v)/13$ for $v\ge37$. For the remaining failures we give the
following witnesses, written as $P(v)t/(qv)$.

| $p$ | $v$ | $q$ | $t$ |
| --- | --- | --- | --- |
| 11 | 29 | 23 | 61 |
| 13 | 29 | 19 | 43 |
| 13 | 31 | 17 | 41 |

In each case $pt>qv$ and $(p-1)(t-1)\le(q-1)(v-1)$.

**Proof of the positive cases.** For $p=11$ the primes $v=13,17$
pass the strict test of Section 1. For $p=13$, $v=17$ passes that
test and $v=19$ passes its equality test because $17+6+2=25$.

It remains to check $(p,v)=(11,19),(11,23),(13,23)$. The elementary
support reduction of Section 5 applies since
$(l-1)(v-p)<v(p-1)$ in each case. The only possible repeated multiplier
is $2$ at $(11,23)$. It gives $2P(19)<Y_{11,4}$ with no exchange, and
even the cheapest exchange would cost $2\cdot22/18>22/10$ in totient
ratio. For a single exchange without repetition, the removed prime
$q$ must satisfy $p<q<v$, and the inserted prime $t$ must lie in
$$
 I_q(v)=\left(\frac{qv}{p},\,1+\frac{(q-1)(v-1)}{p-1}\right].    \tag{3}
$$
For the three cases the possible removed primes are respectively
$\{13,17\},\{13,17,19\},\{17,19\}$. The unions of (3) contain
respectively no integers, only $36,40$, and only $34$. None is prime.
For at least two exchanges the cheapest shifted product ratio is already
too large in the first and third cases. In the second case only removing
$17,19$ and inserting $23,29$ has low enough totient, and
$11\cdot29<17\cdot19$ excludes it by size. This proves (2).

**Squarefree witnesses for all failures.** In fact for either start
$p=11,13$ and every prime $v\ge29$ there exist primes $p<q<v<t$ with
$t\in I_q(v)$. Then $P(v)t/(qv)$ gives the claimed competitor.
For $v\ge273$ take in order the $24$ primes $q\in[127,251]$.
For each let $z$ be the next member of this list, with $z=254$ for
the final member. Direct integer comparisons give
$$
 A_q=p(q-1)-(p-1)z>0,\qquad 273 A_q\ge p(q-p).
$$
Hence $1+(q-1)(v-1)/(p-1)\ge zv/p$. The intervals (3) therefore cover
$(127v/p,254v/p]$. Bertrand's postulate applied to
$\lfloor127v/p\rfloor$ supplies a prime in this interval. For the
$49$ prime tops $29\le v<273$ the small loop in
[the checker](verify_gap_endpoints.py) tests (3) by trial division.
It also checks the $24$ inequalities above for each start.

To relate this to the original windows, extend their prime-tuple
condition to $j\ge2$ by forbidding a competitor
$P(p)\prod_{i=1}^{j-1} t_i$ with distinct primes $t_i>p$. The conditions
at $j=2,3$ agree with the original $E(2),E(3)$. This extension for
$j\ge4$ is our definition. The squarefree competitors above have this
form, so every such higher window fails at the single start $p=13$.

## 3. Finite results and their inputs

The following conclusions use a cap $G$ on consecutive prime gaps
with both endpoints below $H$. Two choices are distinguished.

* $H=4\cdot10^{18}$ and $G=1476$ use the
  [original gap computation and top-gap table of Oliveira e Silva,
  Herzog and Pardi](https://sweet.ua.pt/tos/gaps.html), from their
  [Goldbach verification project](https://sweet.ua.pt/tos/bib/4.12.html).
* The further extension to $H=10^{20}$ uses the community
  [Prime Gap Searches coverage report](https://primegap-list-project.github.io/fully-analyzed/)
  and [maximal-gap records](https://primegap-list-project.github.io/lists/prime-gaps-high-watermarks/).
  We take the conservative cap $G=1854$. See also the compilation in
  [Sulaiman, p. 2](https://nihalsulaiman.com/downloads/science/n-prime/Prime-Gaps-Paper-v2.1.pdf#page=2).
  The record of size $1854$ in that compilation starts above $10^{20}$.
  It is used as an upper bound. This second input has a different
  provenance from the first.

The [local program](verify_gap_endpoints.py) reproduces the small-range
sieve, the reduction to these gap caps and all ancillary checks. It does
not repeat either external large computation.

**Finite conclusions.** For prime starts $p\le H$, the maximum of
$\{p_1p_2/p\}$ is exactly $60/61$, attained only at $p=61$. The only
primes with $(p_1-p)(p_2-p)\ge p$ are
$$
 2,3,5,7,11,13,19,23,31,47,83,89,113,199,1327 .
$$
For $11\le p\le H$, both original conditions $E(2)$ and $E(3)$ hold.
For the same starts the complete list of failures of the actual record
property of $Y_{p,j}$ for $2\le j\le6$ is as follows.

| $j$ | Starts $p$ for which $Y_{p,j}$ fails |
| --- | --- |
| 2 | none |
| 3 | none |
| 4 | $13,17,19,29$ |
| 5 | $11,13,17,19,29,41,43,53,67,97,131$ |
| 6 | $11,13,17,19,29,31,37,41,43,53,73,131,239,397,601$ |

For example $Y_{13,4}=P(29)/13$ is beaten by $P(23)\cdot43/19$,
because $13\cdot43>29\cdot19$ and $12\cdot42=28\cdot18$. Thus the
first assertion about $Y_{p,4}$ already has a witness independently
of the gap tables.

## 4. Reducing the long range and handling the endpoints

Put $Z=52000000$. For each $H$, the script verifies a prime just
below $H$ and six distinct primes above $H$. Their offsets are

| $H$ | Offsets from $H$ |
| --- | --- |
| $4\cdot10^{18}$ | $-117,273,351,567,979,1017,1131$ |
| $10^{20}$ | $-59,757,801,993,1243,1323,1663$ |

For each claimed prime $N$ the script supplies a full factorization of
$N-1$, checked by multiplication and trial division of the factors, and
an integer whose multiplicative order modulo $N$ is $N-1$. The order is
checked by raising it to $N-1$ and to $(N-1)/q$ for every distinct prime
factor $q$ of $N-1$. An element of order $N-1$ forces $\varphi(N)=N-1$,
hence primality. The entire span of the seven witnesses is smaller than
the corresponding cap $G$. Therefore all six successive gaps relevant to
a start $p\le H$ are at most $G$, including any that cross $H$ or lie
just beyond it.

For $Z<p\le H$ and $2\le j\le6$ we have
$$
 (p_j-p)(p_{j-1}-p)\le30G^2<2(Z-1),
$$
so (1) applies. Also $(p_1-p)(p_2-p)/p\le2G^2/Z<60/61$.
The fractional part is the fractional part of this last ratio because
$p_1p_2/p=p+(p_1-p)+(p_2-p)+(p_1-p)(p_2-p)/p$.

A failure of $E(2)$ would give a prime $q$ with
$pq>p_1p_2$ and $(p-1)(q-1)\le(p_1-1)(p_2-1)$. Then $P(p)q$
would defeat $Y_{p,2}$. A failure of $E(3)$ similarly gives primes
$p<q<t$ with $pqt>p_1p_2p_3$ and
$(p-1)(q-1)(t-1)\le(p_1-1)(p_2-1)(p_3-1)$. Then $P(p)qt$ defeats
$Y_{p,3}$. Thus the actual record conclusions imply the two window
conditions with their original closed upper endpoints.

## 5. Small starts and exact competitors

Run `python -B verify_gap_endpoints.py` with assertions enabled.
A segmented sieve tests all $3113843$ prime starts through $Z$ and
extends far enough for six successors. It compares the fractional
parts by integer remainders. The thirty-three starts $p\ge11$ for
which $(p_3-p)^2\ge2(p-1)$ also receive direct checks of $E(2),E(3)$
using the open lower and closed upper endpoints.

The cases left by (1) for $j=2,3,4,5,6$ number $5,18,42,80,132$,
respectively. To check the record property itself, put $v=p_j$,
$l=p_{j-1}$, $P=P(l)$ and $Q=(v-1)/(p-1)$. A competitor cannot
have more than $\omega(P)$ distinct primes, since $v-1>Q$.
For the same number of prime factors any competitor has the form
$$
 u=dP\prod_{e\in E}e\bigg/\prod_{b\in M}b,\qquad |E|=|M|,
$$
where $E$ consists of extra primes starting at $v$, $M$ of missing
primes through $l$, and $d=u/\operatorname{rad}(u)$. Its shifted product
bound is $d\prod(e-1)/\prod(b-1)\le Q$. This forces $d\le Q$ and
each $e\le1+(l-1)Q$. A missing prime $b\le p$ would force the single
exchange $p\mapsto v$ with $d=1$, giving the original integer. Thus
$M\subseteq\{p_1,\ldots,p_{j-1}\}$. The script checks $\lfloor Q\rfloor<p$
in every searched case, so any allowed $d$ uses only retained primes.

For each $d$, sets of a given cardinality can be discarded when the
largest available missing primes and the smallest possible extras
already cost too much. Increasing the cardinality only increases
this minimum. Otherwise the script checks all pairs of sets by
cross-multiplication. It prints a witness for each failed start.
For every remaining case it verifies
$$
 (l-1)(v-p)<v(p-1),
$$
which excludes all smaller support sizes by the same density comparison
as in Section 1. The failures themselves require only the displayed
witness inequalities, regardless of other possible competitors.

## 6. What Lean proves

For Euler's totient, [`PrimeBoundary.boundary`](PrimeBoundary.lean)
proves the full equivalence under the weak product inequality, for
$p\ge5$ and $v-p<p-1$. The hypotheses specify $l$ by primality and
maximality among primes below $v$. The forward implication forces the
only possible missing prime and the only possible replacement. The
reverse implication constructs a larger integer with equal totient.
`equality_fails` proves the collision at $97,109,113$, and
`equality_works` proves the record at $13,17,19$. This formal proof
does not import any computed prime-gap table. The higher orders,
classifications by fixed start, external tables and finite search are
separate from that theorem.
