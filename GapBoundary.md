# Close candidate pairs and a limit for shifted powers

Write $q=2^s$ with $s\ge3$, $K\ge2$ integral, $X=Kq$, $Z=2X$, $x=\log Z$ and
$L=q/2$. As in [LogPeriod](LogPeriod.md), call an odd integer in
$[3,Z)$ a candidate if it has no prime divisor through $Z^{1/8}$.

**Theorem 1.** For all sufficiently large $X$, uniformly in $K$ and $q$,
$$
 \#\{X/2\le n\le3X/4:\ n,\ n+L\text{ are candidates}\}
       \asymp X/x^2 .                                        \tag{1}
$$
Both positions are at most $X$. If $K\le x$, the number of distinct
orbits modulo $L$ under sign and inversion containing such a pair is
also $\asymp X/x^2$. In particular the largest orders in the
[gap-dependent design](LogPeriod.md#3-choosing-the-moment-orders-from-the-actual-gaps)
occur on $\asymp X/x^2$ orbits of the actual mask.
These are counts of candidate pairs. No two-prime lower bound is
implied.

**Theorem 2.** The logarithmic range of $K$ is sharp in a class of
shifted-power arguments. In each instance take one of the pairs in
(1) and put $t_0=\log n$, $u=x-t_0$ and $\Delta=\log(1+L/n)$.
Allow any finite sum
$$
 P(v)=\sum_{j=0}^{J} v^j W_j(x-v)
$$
with a separate entire multiplier for each power, even in its argument,
satisfying
$$
 |W_j(z)|\le A_{x,j} e^{\lambda|\Im z|}\quad(z\in\mathbb C).
$$
Here $\lambda\ge0$ is fixed and $J$ and the $A_{x,j}$ may be
arbitrarily large. Coefficients are absorbed into the multipliers.
Suppose the localization and tail budgets are
$$
 \begin{aligned}
 P(u)&=1,\qquad |P(u-\Delta)|\le\eta<1,\qquad
      \sup_{u-1\le v\le u}|P(v)|\le C,\\
 \sup_{t\in\mathcal T,\ 0\le j\le J}|W_j(t)|(t-x)^j
      &\le e^{C\sqrt x}.
 \end{aligned}                                               \tag{2}
$$
Here $C,\eta$ are independent of $x$, and the tail set is
only the **same discrete progression**
$$
 \mathcal T=\{\log n':n'\ge Z,\ n'\equiv n\bmod L\}.
$$
Then $K=O(x)$.

To see that this covers the squared Fejér localization in
[LogPeriod](LogPeriod.md), take $W(t)=C(t)R(t)$ there and put
$P(v)=Q(v)W(x-v)/W(t_0)$. Indeed the kernel is bounded by one
on the stated interval, $0\le W(x-v)\le W(t_0)$ there, and the adjacent
candidate has kernel weight at most $(4K/m^2)^2$ when $m\ge30\sqrt K$.
The tail bound follows from (4) there, $W(t_0)\ge1$ and the coefficient
bound $7^{2m}$. Fourier transforms of compactly supported finite
measures of bounded bandwidth satisfy the stated entire growth
estimate, regardless of the total masses.

Theorem 2 allows rescaling the individual powers as well as changing
the multipliers. It assumes a bound on each power's
individual contribution on the tail progression. It need
not apply if one exploits cancellation there, discards many tail positions
using further arithmetic facts, or takes a localizing function unbounded
between candidates.

## 1. A lower sieve at exponent one eighth

We give details of the lower bound since a one-dimensional sieve or
a bound on average occupancy would not guarantee a single adjacent pair.
Use odd primes throughout, and put
$$
 V(z)=\prod_{3\le p<z}(1-2/p),\qquad z=\lfloor Z^{1/8}\rfloor+1,\qquad
 Y=Z^{5/12},\qquad z_0=x/100 .
$$
Thus the strict cutoff $p<z$ is exactly the prescribed sieve.
The required elementary prime estimates are
$$
 \sum_{p<v}\frac{(\log p)^j}{p}=\frac{(\log v)^j}{j}
                      +O_j(1+(\log v)^{j-1})\quad(1\le j\le4),
 \qquad V(v)\sim c/(\log v)^2                               \tag{3}
$$
with $c>0$. For completeness $\sum_{d\le v}\Lambda(d)=O(v)$ follows
by summing over dyadic intervals and using
$\sum_{n<d\le2n}\Lambda(d)\le\log\binom{2n}{n}\le2n\log2$.
Insert this in
$\log(\lfloor v\rfloor!)=\sum_{d\le v}\Lambda(d)\lfloor v/d\rfloor$.
Dropping the higher powers whose reciprocal-weighted logarithms have
finite sum gives $\sum_{p<v}(\log p)/p=\log v+O(1)$. Partial summation
gives the remaining powers and
$\sum_{p<v}1/p=\log\log v+c_1+O(1/\log v)$, whence (3).

On the odd integers of $[X/2,3X/4]$ write $H=X/8$ for the main
count and $P(n)=n(n+L)$. For each odd prime exactly two residue
classes have $p\mid P(n)$. The number avoiding all primes $p<z_0$
is
$$
 H V(z_0)+O(3^{\pi(z_0)}).
$$
Indeed expand the exact inclusion-exclusion sum and use the Chinese
remainder theorem with error at most one per odd progression. Now
subtract according to the first further prime $z_0\le p<z$ dividing
$P(n)$. The unsieved main count at level $p$ is $2H/p$.

### A quantitative upper bound on the subtracted sets

For each such $p$ we sieve out all odd primes $r<p$ in these two
progressions modulo $p$. On the squarefree integers $d\le Y$ composed
of these $r$ put
$$
 \kappa(d)=2^{\omega(d)}/d,\qquad
 U(d)=\prod_{r\mid d}(r-2)/2,\qquad
 G_p=\sum_d 1/U(d).
$$
The same square majorant and diagonalization as in
[LogPeriod, (9)](LogPeriod.md#counting-pairs-in-a-common-progression)
give an upper bound for the subtracted count
$$
 \frac{2H}{pG_p}+O(Y^2 x^6).                                \tag{4}
$$
For the remainder, the weights in that argument satisfy the sharper
estimate
$$
 |\eta_d|\le\frac1{\kappa(d)U(d)}
      =\prod_{r\mid d}(1-2/r)^{-1}\le1/V(p)\ll x^2 .
$$
This follows by writing each multiple of $d$ as $d v$ in the weight
sum and majorizing the remaining reciprocal $U(v)$ sum by $G_p$.
The count for $[d,e]\mid P(n)$ in the two progressions has error at
most $2\cdot2^{\omega([d,e])}$. Use
$\sum_{d\le Y}2^{\omega(d)}\le\sum_{d\le Y}\tau(d)\ll Y\log(2Y)$.
This proves (4). The sum of all remainder terms is
$O(3^{\pi(z_0)}+zY^2x^6)=o(X/x^2)$.

We now bound the deficit of $G_p$ from the full Euler product.
Take independent Bernoulli variables $B_r$ with probabilities $2/r$
for the odd primes $r<p$. Then
$$
 G_p V(p)=\Pr\left(\sum_{r<p}B_r\log r\le\log Y\right).
$$
Indeed, the event of selecting exactly the prime factors of $d$ has
probability $V(p)/U(d)$. For $M_j=\sum_{r<p} 2(\log r)^j/r$ the
fourth moment of the sum inside the probability is bounded by
$$
 M_1^4+6M_1^2 M_2+3M_2^2+4M_1 M_3+M_4 .
$$
Group the four indices by their equalities, then drop distinctness
requirements in the resulting nonnegative sums. By (3), division
by $(\log p)^4$ makes this at most
$16+24+3+16/3+1/2+o(1)<49$ uniformly for $p\ge z_0$.
Thus Markov's inequality gives
$$
 G_p V(p)\ge1-\rho_p,\qquad
 \rho_p=49\big(\log p/\log Y\big)^4,\qquad
 \rho_p\le \rho+o(1),\quad \rho=49(3/10)^4<2/5 .              \tag{5}
$$

### Accounting for the total deficit

The terms $(2/p)V(p)$ telescope from $V(z_0)$ down to $V(z)$.
The extra cost from (4) and (5), divided by $H V(z)$, is therefore
at most
$$
 \begin{aligned}
 \frac1{V(z)}\sum_{z_0\le p<z}\frac{2V(p)}p\,
                            \frac{\rho_p}{1-\rho_p}
 &\le \frac{(98+o(1))(\log z)^2}
            {(1-\rho)(\log Y)^4}
               \sum_{p<z}\frac{(\log p)^2}{p}\\
 &\le \frac{\rho}{1-\rho}+o(1)<2/3
 \end{aligned}
$$
for sufficiently large $X$, by (3). This leaves a positive constant
fraction of $H V(z)\asymp X/x^2$. It proves the lower bound in (1).
The upper bound follows from the single-shift estimate in
[LogPeriod, (9)](LogPeriod.md#counting-pairs-in-a-common-progression)
at shift one.

## 2. Counting distinct orbits

Let $a$ range over odd residues modulo $L$ and let $b_a$ count the
starting points of the pairs in (1) in residue $a$. We claim
$$
 \sum_a b_a^2\ll (X/x^2)(1+K/x).                           \tag{6}
$$
The diagonal is covered by (1). Two starts in one row separated by
$jL$, $1\le j\le4K$, require all three positions
$n,n+L,n+(j+1)L$ to be candidates. For each prime $r\ge5$ not
dividing $j(j+1)$ these positions exclude three classes.

Use the same square majorant on squarefree $d\le Z^{1/8}$, with
these allowed primes, now taking
$\kappa(d)=3^{\omega(d)}/d$ and $U(d)=\prod_{r\mid d}(r-3)/3$.
The count for a fixed $j$ is at most $O(X/G+Z^{3/4})$, where
$G=\sum_d1/U(d)$. The elementary remainder bound uses $|\eta_d|\le d$
and $3^{\omega([d,e])}\le de$ as in the pair sieve.

To lower-bound $G$ restrict the primes to $r<Z^{1/96}$ and use the
same probability identity as in §1, with probabilities $3/r$.
The expected logarithm of the product is at most
$3x/96+O(1)$ by (3). Markov's inequality shows that at least half
the reciprocal-$U$ mass is retained at $d\le Z^{1/8}$. The full
restricted Euler product therefore gives
$$
 G\gg \frac{x^3}{\Xi(j)\Xi(j+1)},\qquad
 \Xi(b)=\prod_{\substack{r\mid b\\ r\ge5\ {\rm prime}}}
                      (1-3/r)^{-1}.
$$
Here $\prod_{5\le r<v}(1-3/r)^{-1}\asymp(\log v)^3$ follows from
(3). Expanding $\Xi^2$ and counting multiples gives
$\sum_{j\le T}\Xi(j)^2\ll T$, since the local factors differ from
one by $O(1/r)$. Cauchy–Schwarz yields
$\sum_{j\le4K}\Xi(j)\Xi(j+1)\ll K$. This proves (6).

By (1), (6) and Cauchy–Schwarz the number of rows with $b_a>0$ is
$\gg(X/x^2)/(1+K/x)$. An orbit contains at most four rows. This
gives the required lower bound. Conversely a largest-order orbit
must have a gap of at most $3L$, since $\ell\ge4$ would give
$30\sqrt{K/\ell}\le M/2$ in the notation of [LogPeriod](LogPeriod.md).
The upper bound follows by adding the three single-shift estimates.
This completes the proof of Theorem 1.

## 3. A growth bound from two exterior rays

If $T>0$ and an entire $W$ satisfies the hypotheses of Theorem 2, then
$$
 |W(t_0)|\le e^{\lambda\sqrt{T^2-t_0^2}}\sup_{t\ge T}|W(t)|
 \qquad (|t_0|\le T).                                     \tag{7}
$$
Indeed on $|\Re z|\le\pi/2$ the analytic function
$W(T\sin z)e^{-\lambda T\cos z}$ is bounded by $A_x$, since
$|\Im\sin z|\le\Re\cos z$. Its two boundary lines have modulus
at most the displayed supremum by evenness. Use the maximum modulus
principle on expanding rectangles after multiplication by
$e^{\epsilon z^2}$, then let $\epsilon\downarrow0$.
Take $z=\arcsin(t_0/T)$ to obtain (7).

### Passing from one discrete progression to the two rays

Put $T=x+2$ and $H_T=\sup_{t\ge T}|W(t)|$. The preceding strip
argument also gives the complex estimate
$$
 |W(z)|\le H_T\exp\!\left(\lambda\,\Re\sqrt{T^2-z^2}\right)
$$
using the square root with nonnegative real part. Indeed $T\sin w=z$
has a solution with $|\Re w|\le\pi/2$, where
$\Re\cos w\ge0$. For $z=a+ib$ we have
$$
 \begin{aligned}
 |T^2-z^2|&=\sqrt{(T^2-a^2-b^2)^2+4T^2 b^2}
               \le |T^2-a^2-b^2|+2T|b|,\\
 (\Re\sqrt{T^2-z^2})^2&\le\max(T^2-a^2,b^2)+T|b|.
 \end{aligned}
$$
On every circle of radius $1/x$ centered at a real $t\ge T$,
the last bound is below 9 for large $x$. Cauchy's estimate gives
$|W'(t)|\le e^{3\lambda}xH_T$ there on the real ray.

For each $t\ge T$ choose the least $n'\ge e^t$ in the same progression
modulo $L$ as $n$. Then $0\le\log n'-t\le Le^{-t}\le1/(4K)$.
If $K\le e^{3\lambda}x$ the conclusion is immediate. Otherwise the
derivative bound implies
$$
 H_T\le2\sup_{t\in\mathcal T,\,t\ge T}|W(t)|.
$$
Apply this result separately to each multiplier, writing
$H_{T,j}=\sup_{t\ge T}|W_j(t)|$. By (2),
$$
 H_{T,j}\le 2\cdot2^{-j} e^{C\sqrt x}.
$$
For $|v|\le3/2$ use the complex bound at $z=x-v$. Here
$\Re\sqrt{T^2-z^2}=O(\sqrt x)$ uniformly on the disk, by the
same square-root estimate. Summing the resulting geometric series
gives
$$
 \max_{|v|\le3/2}|P(v)|\le
 2 e^{C_1\sqrt x}\sum_{j=0}^{J}(3/4)^j\le8e^{C_1\sqrt x}     \tag{8}
$$
with $C_1$ independent of $J$ and of all multiplier masses.
Truncate the Taylor expansion of $P$ at zero to degree
$d=\lceil C_2\sqrt x\rceil$. Since $u\in[\log(8/3),\log4]$,
Cauchy's estimate from (8) bounds the uniform truncation error on
$[u-1,u]$ by
$$
 8e^{C_1\sqrt x}\sum_{j>d}(2\log(4)/3)^j=o(1)
$$
for large enough $C_2$.
Thus the truncated polynomial has maximum modulus at most $C+o(1)$
on this unit interval and its values at $u$ and $u-\Delta$ differ
by at least $1-\eta-o(1)$. For completeness the endpoint
derivative bound on $[-1,1]$ is $d^2$ times the maximum modulus.
Indeed for the Lagrange basis at the nodes $\cos(j\pi/d)$,
$0\le j\le d$, the derivatives at one have signs $(-1)^j$ by the
product formula. The sum of their absolute values is therefore the
derivative of the Chebyshev polynomial $T_d$ at one, namely $d^2$.
This applies to complex polynomials by the triangle inequality.

For any $v\in[u-\Delta,u]$, apply the endpoint bound after rescaling
$[u-1,v]$, of length at least $1/2$ since $\Delta\le L/n\le1/K$.
The derivative there at $v$ is at most $4d^2(C+o(1))$. Integrating
over the interval of length $\Delta$ gives
$$
 1-\eta-o(1)\le 4d^2(C+o(1))/K.
$$
This proves Theorem 2. The argument concerns the stated endpoint
and tail estimates, independently of the number of supplied zero
values or the cost of Fourier inversion.

## 4. Reproducible checks

The [small checker](verify_gap_boundary.py) verifies the rational
fourth-moment constants, a finite Euler-product distribution with
integer weights, and the pair and orbit identities on three small
masks. It uses Python 3 with the standard library. Its
[output](verify_gap_boundary.log) does not test the asymptotic
estimates, which are proved above.

~~~sh
python -B verify_gap_boundary.py > verify_gap_boundary.log
~~~
