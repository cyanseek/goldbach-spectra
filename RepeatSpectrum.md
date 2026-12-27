# The joint distribution of repeated prime factors along record sequences

This note describes all subsequential limits of the ordered repeated prime
factors. It also treats the number of distinct primes at each multiplicity.
The limits are taken along chosen sequences of records. No probability
distribution on the records is assumed.

Fix integers $a,b,t\ge1$. Let $\mathcal B$ consist of the positive integers
all of whose prime divisors exceed $b$. Put
$$
 f(v)=1-b/v^t,\qquad
 \rho(n)=\prod_{\ell\mid n}f(\ell),\qquad G(n)=n^a\rho(n),
$$
with products indexed by primes. A record is an $n\in\mathcal B$ for which
$G(m)>G(n)$ for all larger $m\in\mathcal B$. This includes Euler, Schemmel
and Jordan totients. Write
$$
 R=\frac{n}{\operatorname{rad}(n)},\qquad
 X=\log n,\quad U=\log X,\quad V=\log U,
$$
and take $n$ large enough that these logarithms are positive.

## 1. The infinite simplex

List the prime factors of $R$ **with multiplicity** in nonincreasing order
as $s_1,s_2,\ldots$, padding by 1. Thus a prime occurring to exponent $k$
in $n$ occurs $k-1$ times in this list.

**Theorem 1.** The sequences attained as coordinatewise limits of
$(\log s_j/U)_{j\ge1}$ along records tending to infinity are exactly
$$
 \lambda_1\ge\lambda_2\ge\cdots\ge0,\qquad \sum_{j\ge1}\lambda_j\le1.
$$
More precisely, the joint limits
$$
 \frac{\log s_j}{U}\longrightarrow\lambda_j,\qquad
 \frac{\log R}{U}\longrightarrow u,\qquad
 \frac R X\longrightarrow\sigma
$$
are given by
$$
 \sum_j\lambda_j\le u\le1,\qquad 0\le\sigma\le1,\qquad
 \sigma>0\ \Longrightarrow\ u=1. \tag{1}
$$
In fact the exact limiting distance is
$$
 \lim\sum_{j\ge1}\left|\frac{\log s_j}{U}-\lambda_j\right|
 =u-\sum_{j\ge1}\lambda_j .
$$
Convergence in $\ell^1$ holds exactly when $\sum_j\lambda_j=u$.
Every point of the displayed simplex can in particular be attained in
$\ell^1$.

The distinction between $u$ and $\sum_j\lambda_j$ is essential. One can
have $R\sim\log n$ while each fixed coordinate tends to zero.

## 2. Two inputs for the proof

The upper-bound input is
$$
 R\le (1+o(1))X. \tag{2}
$$
Here is the short deduction from the comparisons in
[Sharp limits for the prime factors, §§2–4](PrimeCap.md).
Use the notation of that paper only in this paragraph. There
$Y\sim X$, $T=n/P<Y^2$, $d\in\{0,1\}$ and
$\operatorname{rad}(n)/P\ge Y^d$. For $d=1$ we have $R<Y$. For $d=0$
the density inequality gives $\rho(n)\ge\rho(P)$. Suppose
$T\ge B_0=Y(1+10\varepsilon)$. Choose the largest $J\in\mathcal B$ with
$J\le T/B_0$. With $p_0$ the least allowed prime we have
$B_0\le z'=T/J<p_0B_0$, since $p_0J\in\mathcal B$.
The second construction in §2 of the linked paper gives a comparison
integer $m'=JqV_0$ with $q\le z'$ prime and new to $V_0$.
Equations (3)–(5) there imply
$$
 0\le \frac{Y^t}b\log\frac{\rho(n)}{\rho(P)}
 \le \frac{Y^t}b\log f(q)+O(\varepsilon)
 \le -\left(\frac{Y}{p_0B_0}\right)^t+O(\varepsilon),
$$
a contradiction as $\varepsilon\to0$. Thus $R\le T<B_0$.
This proves (2) using the cited comparison construction.

For the lower bounds we use a family of records. Let $p>b$ be prime,
$P(p)=\prod_{b<\ell\le p}\ell$, and choose any $D\in\mathcal B$ with
$D\le p-b$. Then
$$
 n=D P(p)\quad\text{is a record},\qquad R=D,\qquad X\sim p. \tag{3}
$$
For sufficiently large $p$, the Schemmel case is a special case of
[Defant's construction, Theorem 1](https://math.colgate.edu/~integers/p18/p18.pdf#page=4).
For completeness let $A$ be the prime support of $P(p)$ and $C$ that
of a larger admissible integer $m$. If $|C|\le|A|$, then
$\rho(m)\ge\rho(P(p))$ because $f$ is increasing and lies in $(0,1)$
on the allowed primes. This gives $G(m)>G(n)$. If $|C|>|A|$, pair each
missing prime with a larger new one. The factors $\ell^a f(\ell)$ are
increasing and at least $(\ell-b)^a\ge1$. At least one extra factor
remains, and it is strictly greater than $D^a$. Hence
$$
 G(m)\ge \prod_{\ell\in C}\ell^a f(\ell)
 >D^a\prod_{\ell\in A}\ell^a f(\ell)=G(n).
$$
All prime divisors of $D$ belong to $A$, giving $R=D$. The prime number
theorem and $\log D=O(\log p)$ give $X\sim p$.

## 3. Exact multiplicities and prime counts

For $e\ge1$ let $C_e(n)$ be the set of primes with exponent **exactly**
$e+1$ in $n$. Write $\ell_{e,j}$ for its $j$th largest member, padded by 1.
Put
$$
 A_{e,j}(n)=\frac{e\log\ell_{e,j}}U,\qquad
 m_e(n)=\sum_j A_{e,j}(n),\qquad c_e(n)=\frac{V}{U}|C_e(n)|.
$$
Also set
$$
 H_e(n)=X^{-1/e}\max\big(\{1\}\cup\{\ell\colon \ell^{e+1}\mid n,\ \ell\text{ prime}\}\big).
$$
The last set uses exponent **at least** $e+1$.

**Theorem 2.** Consider simultaneous coordinatewise limits
$A_{e,j},m_e,c_e,h_e$ of these quantities, together with
$u=\lim\log R/U$ and $\sigma=\lim R/X$.

* If every $h_e=0$, the exact conditions are
  $$
  \begin{gathered}
  0\le u,\sigma\le1,\qquad \sigma>0\Longrightarrow u=1,\\
  m_e,c_e\ge0,\quad A_{e,1}\ge A_{e,2}\ge\cdots\ge0,\\
  \sum_{j\ge1}A_{e,j}+e c_e\le m_e\quad(e\ge1),\qquad
  \sum_{e\ge1}m_e\le u .
  \end{gathered} \tag{4}
  $$
* If some $h_e=h>0$, there is just one such index $e$.
  Choose any fixed $D_0\in\mathcal B$ and $h>0$ with
  $\sigma=D_0 h^e\le1$. Then $u=m_e=A_{e,1}=1$.
  All remaining $m_i,A_{i,j},c_i$ vanish.
  These choices give exactly all the limits in this case.

Consequently, for every $e$ the set of limits of $H_e(n)$ is $[0,1]$.
The joint limit set of all the $H_e$ is the union of these coordinate
segments. The distinction between convergence of normalized logarithms
and convergence at the scale $X^{1/e}$ matters even if a row has one
entry equal to 1.

### Necessity

Bound (2) gives $0\le\sigma,u\le1$, and $\sigma>0$ forces $u=1$.
Finite partial sums in the identity
$\sum_e m_e(n)=\log R/U$ give $\sum_e m_e\le u$.

Fix $e$ and $J$. After removing the $J$ largest members of $C_e(n)$ or
all of them if fewer, let $k$ be the remaining number. Their product is
at least $k!$, so
$$
 m_e(n)-\sum_{j\le J} A_{e,j}(n)\ge e\frac{\log(k!)}U.
$$
If $c_e>0$, then $k\sim c_e U/V$ and $\log k\sim V$, so the right
side tends to $e c_e$ by Stirling's formula. If $c_e=0$, nonnegativity
suffices. Let $J\to\infty$ to obtain the row inequalities in (4).

If $H_e(n)\to h>0$, let $\ell$ be the maximizing prime. Then
$\ell\to\infty$ and
$$
 \frac R{\ell^e}=\frac{R/X}{H_e(n)^e}\longrightarrow \sigma/h^e .
$$
The left side is a positive integer in $\mathcal B$. It must eventually
be a fixed $D_0$, and $\sigma=D_0h^e>0$. In particular $\ell$ has exponent
exactly $e+1$ in $n$ for all sufficiently large $n$. All other primes
repeated in $n$ divide the fixed $D_0$. This proves all assertions in
the second case, including $h_i=0$ for $i\ne e$.

### Construction for a positive $h_e$

Choose primes $\ell\to\infty$ and take $p$ to be the first prime exceeding
$(\ell/h)^e+b$. By the prime number theorem, $p\sim(\ell/h)^e$.
Now $D=D_0\ell^e\le(\ell/h)^e<p-b$ is allowed for large $\ell$.
The records (3) realize the desired limits.

### Construction when all $h_e=0$

We use one elementary approximation fact. Let $p_0,p_1$ be two fixed
distinct allowed primes. As a real parameter $Z\to\infty$, there is a
product $B=p_0^i p_1^j\le Z$ of nonnegative powers with $B/Z\to1$.
Indeed, $\log p_1/\log p_0$ is irrational by unique factorization.
Given any $\delta>0$, finitely many nonnegative multiples of $\log p_1$
on the circle of circumference $\log p_0$ have every cyclic gap below
$\delta$, by density of irrational rotations. Choose the last such
multiple before $\log Z$ on the circle. Adding a nonnegative multiple
of $\log p_0$ gives a number in $(\log Z-\delta,\log Z]$ for all
sufficiently large $Z$. This proves the fact, for example by taking the
largest such product at most $Z$.

If $u=0$, all the remaining data in (4) vanish and we can take $D=1$.
Assume now $u>0$. We first approximate the first $k$ rows and the first
$k$ entries of each of them for fixed $k$. Let $p\to\infty$ through
primes, put $T=\log p$, and set the target
$$
 Z_p=
 \begin{cases}
  \min(\sigma p,p-b),&\sigma>0,\\
  p^u/T,&\sigma=0 .
 \end{cases}
$$
Then $Z_p\le p-b$ for large $p$, $Z_p/p\to\sigma$, and
$\log Z_p/T\to u$.

First, for each positive $A_{e,j}$ with $1\le e,j\le k$, choose a prime
in
$$
 \left[\frac{p^{A_{e,j}/e}}{2T^2},\frac{p^{A_{e,j}/e}}{T^2}\right]
$$
and include its $e$th power in $D$. All selected primes can be distinct
by the prime number theorem, even if several intervals coincide. For fixed
$k$, each is larger than $p_0,p_1$ when $p$ is large enough. The cost in
$\log D$ of this entry is $A_{e,j}T-2e\log T+O(e)$ and is at most
$A_{e,j}T-2e\log T$.

For every $e\le k$ put
$$
 d_e=m_e-\sum_{j\le k}A_{e,j}\ge e c_e.
$$
When $d_e=0$ no further primes in that row are needed. Otherwise define
$$
 W_e=
 \begin{cases}
 T^{d_e/(e c_e)}, & c_e>0,\\
 \exp(\sqrt T), & c_e=0 .
 \end{cases}
$$
In the interval $[4^e W_e,2\cdot4^e W_e]$, take consecutive primes
starting with the smallest one there. Include their $e$th powers until
the next would make their **combined** logarithm exceed
$d_e T-2\log T$. For fixed $k$, these intervals are eventually disjoint
from the intervals for positive entries, and from each other. Indeed
different powers of $T$ have ratios tending to zero or infinity, and
equal scales are separated by the factors $4^e$.

There are enough primes. The combined logarithm of all their $e$th powers
in the interval is asymptotic to $e4^e W_e$ by the prime number theorem,
and $W_e\ge T$, $d_e\le1$. The unused part of the budget is at most
$e(\log W_e+O_k(1))=o(T)$. Thus the total added logarithm in row $e$
is $d_e T+o(T)$. When $c_e>0$, each added prime has logarithm
$(d_e/(e c_e))\log T+O_k(1)$, so the number of added primes is
asymptotic to $c_e T/\log T$. When $c_e=0$ their number is
$O_k(\sqrt T)$. Individually these primes have logarithms $o(T)$.

Let $D_*$ be the product just assembled. Its logarithm is at most $uT$
by (4), and at most $uT-2\log T$ whenever any positive component is
used. If no component is used, $D_*=1$. Thus $Z_p/D_*\to\infty$ in all
cases. Apply the approximation fact with this ratio to obtain
$$
 D=D_*p_0^i p_1^j\le Z_p,\qquad D/Z_p\longrightarrow1 .
$$
These last two primes affect each fixed row by at most two entries and
$O_e(1)$ in unnormalized logarithmic weight. This holds even when their
exponents grow, since a particular row records just one exact exponent.

Use (3). As $X\sim p$, we have $U=T+o(1)$ and $V\sim\log T$.
This produces the required $u,\sigma$, all first $k$ row masses and
counts, and all first $k$ entries of those rows. Indeed, the normalized
logarithms prescribed as positive tend to those entries, whereas all
additional primes in the row have normalized logarithms tending to zero.
Sorting preserves the asserted limits, including ties. The largest selected
prime in any fixed row $i\le k$ is either $p^{o(1)}$ or at most
$p^{1/i}/T^2$. For a fixed $e\le k$, any prime relevant to $H_e(n)$
belongs to a row $i\ge e$ or is one of $p_0,p_1$. Consequently
$H_e(n)\to0$. Finally let $k$ increase and at stage $k$ choose $p$ large
enough for all the finitely many errors in that stage to be below $1/k$,
also making the records strictly increase. This proves simultaneous
attainability for the entire array.

## 4. Recovering the ordered list

Necessity in Theorem 1 follows by finite partial sums and (2).
For sufficiency, take $A_{1,j}=\lambda_j$, $m_1=\sum_j\lambda_j$,
and all other rows and all $c_e$ zero in the preceding construction.
The selected primes in the first row occur once in $R$. The only
additional repeated factors needed to reach the total logarithmic weight
are copies of $p_0,p_1$, whose individual normalized logarithms tend to
zero. This realizes (1), even when infinitely many coordinates are
positive.

Finally, the $\ell^1$ norm at finite $n$ is exactly $\log R/U$.
Apply $|x-y|=x+y-2\min(x,y)$ coordinate by coordinate. The minima are
dominated by the summable sequence $(\lambda_j)_j$ and tend to
$\lambda_j$ in each coordinate. Summing and taking the limit proves the
distance formula.

## 5. Scope of verification

The upper bounds use (2). The realization arguments are proved on paper
using the prime number theorem and elementary approximation. No RH input or
largest-prime cube exclusion is needed.

[RepeatBudget.lean](RepeatBudget.lean) proves the finite logarithmic
bounds and their passage to limits. For an arbitrary positive integer
$R$ its rows are the prime factors grouped by their exact exponent in
$R$, so for $R=n/\operatorname{rad}(n)$ they are precisely $C_e(n)$.
The joint finite bound keeps any subset of each row and charges $k\log k-k$
for its $k$ remaining primes. To obtain the row inequality in (4), the
formal proof uses $k\log k-k\ge k\log z-z$ at $z=U/(\log U)^2$.
This also covers $k=0$. The formal limit theorem takes the convergence
of the row masses, counts and finite heads as hypotheses.
The exact limiting $\ell^1$ distance is proved for general nonnegative
summable arrays with coordinatewise limits and convergent masses.
[Audit.lean](Audit.lean) lists the declarations for axiom checks with [recorded output](check.log).
