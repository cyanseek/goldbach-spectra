# Prescribing several omissions from a primorial

A record for Euler's totient is an integer $n$ such that $\varphi(u)>\varphi(n)$
for every integer $u>n$. We give a simultaneous criterion for deleting several
specified primes from a primorial. In particular the same square-root scale
works for one **or two** deletions. The proof also applies to all orders of
the Schemmel totient. Section 5 gives two exceptional-set bounds for questions
of Das, Eyyunni and Patil. The ordinary limit in their Question 6 and the
first part of Question 7 remain open here.

## 1. A finite criterion

Use the definitions of [Defant, *INTEGERS* 15 (2015), A18](https://math.colgate.edu/~integers/p18/p18.pdf).
Let $r\ge1$ be an integer and $B_r$ the positive integers all of whose prime
factors exceed $r$. For $n\in B_r$ put
$$
 S_r(n)=n\prod_{p\mid n}(1-r/p),\qquad \rho(n)=S_r(n)/n,
 \qquad P_r(v)=\prod_{r<p\le v}p
$$
with products over primes. We call $n\in B_r$ a record if $S_r(u)>S_r(n)$ for
every $u\in B_r$ with $u>n$. The case $r=1$ gives the usual totient.

Let $H$ be any set of $h\ge1$ primes in $(r,v]$ and set
$$
 n=P_r(v)/\prod_{p\in H}p,\qquad k=\omega(n),\qquad
 w=\text{the $(k+1)$st prime greater than $r$},\qquad P=P_r(w-1).
$$
Thus $P$ consists of the $k$ least eligible primes. For a squarefree $b\in B_r$
with $k$ prime factors write
$$
 C(b)=\sum_{p\mid b}p-\sum_{p\mid P}p.
$$
This is the sum of distances to $w$ over primes belonging to exactly one
support. Equivalently $D=C(n)$ is the sum of the last $h$ primes of $P_r(v)$
minus the sum of $H$. Put
$$
 y=w-r,\quad t=y-D,\quad m=2\lceil h/2\rceil .
$$

**Theorem 1.** Assume $k\ge1$. If $D=0$ then $n=P$ is a record. For
$D>0$ it suffices that
$y>2$ and
$$
 \boxed{\displaystyle
 D^{\ell+1}<2^{\ell-1}(\ell-1)!(\ell+1)t
 \qquad(1\le\ell<m).}                                      \tag{1}
$$
In particular the respective tests are

| Omissions | Inequalities in addition to $y>2$ |
| --- | --- |
| $1,2$ | $D^2<2t$ |
| $3,4$ | $D^2<2t,\ D^3<6t,\ D^4<32t$ |

For one omission $p$ with $v$ a retained prime, $w=v$ and the criterion
becomes $(v-p)^2<2(p-r)$. For two omissions take $w$ to be the penultimate
prime through $v$. For each fixed $h$ the scale of the sufficient bound
for $D$ is $(w-r)^{1/(2\lceil h/2\rceil)}$.

The earlier approach via equality of enough power sums to identify the
support outright uses a polynomial of degree $2h+1$. Here we use the
direction of the two inequalities defining a competing integer. This
allows us to stop after degree $2\lceil h/2\rceil-1$. The key is the
following elementary comparison, independent of integrality.

## 2. Comparing two products after a common shift

**Lemma 2.** Let $m$ be positive and even. Let $a_1,\ldots,a_J$ be real
numbers of which at most $m$ are nonnegative. Suppose $b_1,\ldots,b_J$
are nonnegative and
$$
 \sum_i a_i^\ell=\sum_i b_i^\ell\qquad(1\le\ell<m).
$$
If $0<x\le x'$ and $b_i x'<1$ for every $i$, then
$$
 \prod_i(1-a_ix)>\prod_i(1-b_ix)
 \quad\Longrightarrow\quad
 \prod_i(1-a_ix')>\prod_i(1-b_ix').                         \tag{2}
$$

**Proof.** Write $e_i(a)$ and $e_i(b)$ for elementary symmetric functions,
including $e_0=1$. By Newton's identities $e_i(a)=e_i(b)\ge0$ for $i<m$.
When $J<m$ the two polynomials are identical. Otherwise define
$$
 U(z)=\sum_{i=m}^J(-1)^i e_i(a)z^{i-m},\qquad
 V(z)=\sum_{i=m}^J(-1)^i e_i(b)z^{i-m}.
$$
The difference between the two products in (2) is $z^m(U(z)-V(z))$.

The polynomial $\prod_i(1+a_i z)$ has at least $J-m$ positive roots counted
with multiplicity. Its coefficient list must therefore have at least
$J-m$ sign changes, ignoring zeros, by Descartes' rule of signs. The first
$m$ entries are nonnegative and begin with $1$. We claim that in $U$ no
positive coefficient can be followed by a negative coefficient.

Indeed, suppose $m\le i<j\le J$ and
$(-1)^i e_i(a)>0$, $(-1)^j e_j(a)<0$. Up to and including index $i$ the
original list has at most $i-m+1$ changes. Their number has the parity of
$i$, since the starting sign is positive and the sign at $i$ is $(-1)^i$.
As $m$ is even this reduces the upper bound to $i-m$. From $i$ through $j$
there are at most $j-i-1$ further changes since the terminal sign differs
from the one given by alternation at every step. At most $J-j$ changes
remain, giving a total at most $J-m-1$, a contradiction. This argument
also allows zero entries and a drop in polynomial degree.

It follows that if $U(x)>0$ and the first positive coefficient of $U$
has degree $d$, then $U(x')\ge (x'/x)^d U(x)\ge U(x)$. Each negative term
is multiplied by at most $(x'/x)^d$ and each positive term by at least
that factor.

For $f(z)=\prod_i(1-b_i z)$ Taylor's integral remainder gives
$$
 V(z)=\frac{1}{(m-1)!}\int_0^1(1-s)^{m-1} f^{(m)}(sz)\,ds .
$$
Every term of $f^{(m)}$ is nonnegative and nonincreasing on $[0,x']$.
Indeed each is a positive constant times a product of remaining factors
$1-b_i z$, or vanishes. Thus $V(x)\ge V(x')\ge0$. The premise in (2)
now gives $U(x')\ge U(x)>V(x)\ge V(x')$ as required. $\square$

## 3. Locating every possible competitor

Suppose $u\in B_r$, $u>n$ and $S_r(u)\le S_r(n)$. Then $\rho(u)<\rho(n)$.
The case $D=0$ is immediate. Having fewer than $k$ distinct prime factors
would force $\rho(u)\ge\rho(P)$, while having at least $k$ forces
$S_r(u)\ge S_r(P)$, with equality for $u>P$ possible only if a new factor
$p-r=1$ were available after the first $k$ primes. For $k\ge1$ this is
impossible. The restriction $k\ge1$ removes the case $P=1$, which fails to
be a record when $r+1$ is prime.

Assume henceforth that $D>0$ and (1) holds. In particular $k\ge1$ and
$D^2<2t$, so $t>D$ by integrality and $y>2$. Pair the primes $e\mid n$,
$e\nmid P$ with the primes $p\mid P$, $p\nmid n$. Each $e\ge w>p$ and
$\sum(e-p)=D$. The inequality $\prod(1-\xi_i)\ge1-\sum\xi_i$ for
$0\le\xi_i\le1$ gives
$$
 \frac{S_r(P)}{S_r(n)}
  =\prod\left(1-\frac{e-p}{e-r}\right)\ge1-\frac D y,\qquad
 \frac{S_r(n)}{S_r(P)}\le1+\frac D t<2 .                 \tag{3}
$$
Also $p-r\ge t$ and hence
$$
 \log\frac{\rho(n)}{\rho(P)}
 =\sum\log\left(1+\frac{r(e-p)}{e(p-r)}\right)
 \le\frac{rD}{wt}<\frac rw .
$$
With fewer than $k$ primes, $\rho(u)/\rho(P)$ would be at least
$(1-r/w)^{-1}$ by taking the smallest eligible primes. With more than
$k$, $S_r(u)/S_r(P)$ would be at least $w-r=y$. If $u$ had exactly $k$
but were not squarefree the ratio would be at least $2$. Thus $u$ is
squarefree with exactly $k$ primes.

For either $b=u,n$, the same pairing gives
$$
 1+\frac{C(b)}y\le\frac{S_r(b)}{S_r(P)}\le1+\frac D t,
 \qquad C(u)\le D+\frac{D^2}{t}<D+2 .
$$
The changed primes for both $b$ are odd. Only $r=1$ needs checking,
and omitting $2$ would contribute a factor $(e-1)/(2-1)\ge y>2$ in (3)
or its analogue for $u$. Thus $C(u)$ and $D$ are even, whence $C(u)\le D$.
In fact
$$
 1-\frac{C(u)}w\le\frac Pu<\frac Pn\le\frac{1}{1+D/w}.
$$
The first inequality uses the product of the factors $p/e$ as in (3),
and the last follows by expanding $\prod(1+(e-p)/p)$. This implies
$C(u)>Dw/(w+D)>D-2$, hence $C(u)=D$.

## 4. Excluding mismatched moments and concluding

Write $M_j(b)=\sum_{p\mid b}(p-w)^j$ and
$\Delta_j=M_j(u)-M_j(n)$. We have $|\Delta_j|\le2D^j$ since both
exchange costs are at most $D$. Suppose $\ell<m$ is the first index with
$\Delta_\ell\ne0$. The two supports have the same size, and after
cancellation all changed primes are odd. Replacing $(p-w)^\ell$ by
$$
 (p-1)(p-3)\cdots(p-(2\ell-1))
 =2^\ell\ell!\binom{(p-1)/2}{\ell}
$$
does not change the difference of the sums. Hence
$|\Delta_\ell|\ge2^\ell\ell!$.

For $Z=w$ and $Z=y$ the logarithms of $u/n$ and $S_r(u)/S_r(n)$,
respectively, are
$$
 \sum_{j\ge\ell}\frac{(-1)^{j+1}\Delta_j}{jZ^j}.
$$
All changed primes are within $D<y$ of $w$. The terms beyond $\ell$
are bounded in absolute sum by
$$
 \frac{2D^{\ell+1}}{(\ell+1)(Z-D)Z^\ell}
 <\frac{2^\ell(\ell-1)!}{Z^\ell},
$$
by (1). The two logarithms have the same strict sign, a contradiction.
Consequently the power sums coincide through degree $m-1$.

Cancel all common prime factors of $u$ and $n$. For the primes $q_i$
left in $u$ put $a_i=v-q_i$, and for the primes $p_i$ left in $n$ put
$b_i=v-p_i$. The two lists have equal lengths and the same power sums
through degree $m-1$ by translation and reflection. All $b_i\ge0$, and
$a_i\ge0$ is possible only when $q_i\in H$, at most $h\le m$ times.
Applying Lemma 2 at $x=1/v$, $x'=1/(v-r)$ proves
$S_r(u)>S_r(n)$ from $u>n$. This contradiction proves Theorem 1.
$\square$

## 5. Quantitative conclusions for the questions on consecutive primes

Let $p_i$ be the $i$th prime after $p=p_0$. Write $L(x)=\log\log x$
for sufficiently large $x$. Take either pair
$$
 (c,\beta)=(1/2,7/100),\qquad (c,\beta)=(9/20,9/50).
$$
**Theorem 3.** For fixed $j\ge1$ and $\varepsilon>0$, apart from
$O_{j,\varepsilon}(X^{\beta+\varepsilon})$ primes $p\le X$,
$$
 p_j-p\le \frac{5p^c}{L(p)^2}.                              \tag{4}
$$
Thus all primorials $P_1(p_i)$ for $1\le i\le j$ simultaneously remain
records after deleting any one or two primes in $[p,p_i]$, with the same
exceptional-set bound. For any fixed $r$ the same holds for $P_r(p_i)$.

Here we invoke an intermediate estimate proved by Olli Järviniemi,
[*On large differences between consecutive primes*](https://arxiv.org/pdf/2212.10965),
[§1.2, p. 6](https://arxiv.org/pdf/2212.10965#page=6),
[Lemma 3.1 and (3.2), pp. 10–11](https://arxiv.org/pdf/2212.10965#page=10)
and the sieve estimates of §§7–8 establishing its premise. The proof there
includes computer-assisted sieve calculations, which we take as an
external input. We spell out the intermediate form because the lower gap
threshold in the paper's headline Theorem 1.1 alone would not imply (4).

Set $\delta=x^{c-1}/L(x)^2$, $T=x\delta$. For any $\nu>0$ and some
fixed $\kappa>0$ the set of $z\in[x,2x]$ satisfying
$$
 \pi(z(1+\delta))-\pi(z)\le\kappa\,z\delta/\log x
$$
has measure $O_\nu(x^{c+\beta+\nu})$. This is the cited (3.2), taking
the positive constant there small enough. If $p\in[x,3x/2]$ and
$p_j-p>4T$, the whole interval $[p,p+T]$ belongs to the exceptional set
for large $x$. Indeed, $z(1+\delta)\le p+3T<p_j$, so at most $j-1$ primes
can be counted. The argument is uniform for
$1\le j\le\kappa T/\log x$. A point $z$ can belong to at most $j$ such
intervals. For the smallest contributing $p$ there are at most $j-1$
other starts through $z$, since $z<p_j$. Integrating this multiplicity
bound gives
$$
 \#\{p\in[x,3x/2]:p_j-p>4T\}
 \ll_\nu j\,x^{\beta+\nu}L(x)^2 .
$$
Taking $\nu<\varepsilon$ and summing over geometric intervals proves (4).
For the conclusion on records note that $w\ge p$ and
$D\le2(p_j-p)$ whenever one or two primes in the indicated interval
are omitted. Then $D^2=o(p)$ along the good starts, so (1) holds.

In [Definition 1.7 of Das, Eyyunni and Patil](https://arxiv.org/pdf/1907.09923#page=3)
and [Questions 6 and 7](https://arxiv.org/pdf/1907.09923#page=20),
$E(2)$ and $E(3)$ are defined by the emptiness of specific prime
intervals. For good starts in (4) with $j\ge3$ we obtain the following.

* With $a=p_1-p$, $b=p_2-p$, the fractional part in Question 6 satisfies
  $$
   \left\{\frac{p_1p_2}p\right\}
   =\frac{ab}p\le\frac{25p^{2c-1}}{L(p)^4}
  $$
  for large $p$. In particular the bound with $c=1/2$ tends to zero
  outside $O_\varepsilon(X^{0.07+\varepsilon})$ exceptions through $X$.
  With $c=0.45$ one gets the additional factor $p^{-0.1}$ outside
  $O_\varepsilon(X^{0.18+\varepsilon})$ exceptions.
* The interval defining $E(2)$ has endpoints $p+a+b+ab/p$ and
  $p+a+b+ab/(p-1)$. For all sufficiently large good starts the latter
  is strictly below $p+a+b+1$, so there is no integer in this interval.
* A failure of $E(3)$ supplies primes $p<q<s$ with
  $pqs>p_1p_2p_3$ and
  $(p-1)(q-1)(s-1)\le(p_1-1)(p_2-1)(p_3-1)$.
  Then $P_1(p)qs$ is larger than $P_1(p_3)/p$ with totient no larger.
  This contradicts Theorem 1.

Thus only $O_\varepsilon(X^{0.07+\varepsilon})$ starts through $X$
can fail either of the two original interval conditions. A sparse
exceptional set still allows infinitely many exceptions.

## 6. Three omissions can defeat the two-omission inequality

Take $r=1$, $v=826957$ and
$$
 A=\{826849,826729,826151\},\qquad B=\{826957,826561,826211\}.
$$
These are six distinct primes. Direct multiplication gives
$$
 \sum A=\sum B=2479729,\qquad
 \prod A-\prod B=24,\qquad
 \prod_{a\in A}(a-1)=\prod_{b\in B}(b-1).
$$
Hence $u=P_1(v)/\prod B$ exceeds $n=P_1(v)/\prod A$ and their totients
are equal. In particular $n$ fails to be a record. The last three primes
through $v$ are $826927,826939,826957$, whence $w=826927$, $D=1094$ and
$$
 D^2=1196836 < 1651664=2(w-1-D).
$$
This refutes the extension of the stated square inequality to three
omissions. It leaves open whether a smaller absolute constant or a
different exponent works.

One way to construct such a test is to use the lists of even distances
from $v$ given by $2(a,b,c)$ and $2(0,u,z)$, with
$u=a+b+e$, $z=c-e$. Their sums agree. If
$d=ab-e(c-a-b-e)>0$, the difference of the two cubic products at a
base $T$ is $4dT-8abc$. Taking $v=\lfloor 2abc/d\rfloor+1$ places a
root in $[v-1,v)$. The example uses $(a,b,c,e,d)=(54,114,403,30,6)$.
Primality can then be checked by trial division.

## 7. Exact checks

Run `python -B verify_gap_rigidity.py` using the
[standard-library checker](verify_gap_rigidity.py). The script checks the
six primes, the last three primes, both product comparisons and the
two numerical inequalities above. It also tests the coefficient signs
in Lemma 2 on lists of distinct integers in $[-8,10]$ of lengths from
$m$ to $7$, for $m=2,4,6$. There are $2817,1292,806$ lists respectively
after imposing the sign and nonnegativity hypotheses, with $2957$
nonidentical matched pairs against lists drawn from $[0,10]$.

For $r\in\{1,2,3,7,19,47,97\}$, $w\le1600$ and $1\le h\le4$, the
script also checks the record property of all candidates satisfying (1)
with the largest prime retained. Omitted terminal primes can be discarded
by lowering the cutoff. For each fixed $(r,w)$, rank and repetition are
ruled out by exact ratios. To test the remaining supports, let $Q$ be
the maximum $S_r(n)/S_r(P)$ of these candidates. If an alternative
support has shifted product ratio at most $Q$, every exchanged pair
must have $(e-r)/(p-r)\le Q$. Therefore the missing primes are at least
$r+(w-r)/Q$, and the extras at most $r+Q(p_k-r)$ where $p_k$ is the
largest prime of $P$. The script exhausts these finite supports without
imposing parity or moment constraints, then takes the largest ordinary
ratio up to each shifted bound. This verifies $8000,11628,172,19$
candidate records respectively in $1677$ rank blocks against $44364$
possible supports. The checks are finite and play no role in the proofs.

[`ThreeGaps.square_test_fails`](ThreeGaps.lean) verifies the entire
example of Section 6, including the prime list at the top, the
inequality, and the failure of the record property.
`ThreeGaps.counterexample` gives the larger integer and equal totient.
The proof cancels the common prime factors symbolically. Its only
large numeral tests concern the small sets of deleted or terminal
primes. The general theorems in Sections 1–5 use the arguments above.
For the stronger one-deletion criterion see [the two-gap
boundary](FixedPrimeWindows.md).
