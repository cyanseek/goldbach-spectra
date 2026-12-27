# A sub-quarter exponent from order reversals in products of primes

*Research note. The analytic argument is a mathematical proof on paper. The small numerical examples and exponent checks do not certify the asymptotic conclusion. The separate short-interval input is stated explicitly below.*

Let $F(x)$ count the sparsely totient integers up to $x$. An integer $n>0$ is sparsely totient if every integer $m>n$ satisfies $\varphi(m)>\varphi(n)$. Call such an $n$ a record. In the notation of [the primorial comparison](SparseTotient.md), put $y=\max\{t:t\prod_{p\le t}p\le n\}$ and $Y=y+1$.

The main result of this note is an unconditional local restriction on the prime supports of records. Combined with the separate localization estimate (L) below, it gives

$$
 \log F(x)\ll_\epsilon (\log x)^{0.249+\epsilon}
 \qquad\text{for every }\epsilon>0.
$$

The strict saving over $1/4$ comes from combining several large Weyl sums that give rational approximations to the same coefficient. All decimal exponents below are exact.

## 1. A local obstruction to shattering

For a finite set of primes $U$, consider the family $\{\{p\in U:p\mid n\}:n\text{ is a record}\}$. A set $S\subset U$ is *shattered* if all its subsets occur as the intersection of $S$ with a member of this family.

**Theorem 1 (local obstruction).** Uniformly for all sufficiently large $Y$, put

$$
 U=\{p\text{ prime}: |p-Y|\le Y^{0.276}\}.
$$

No subset of $U$ of size at least $Y^{0.249}$ is shattered. This holds even when the records used to define the family are allowed to have arbitrary thresholds.

Indeed, suppose disjoint subsets $A,B\subset S$ satisfy

$$
 \prod_{p\in A}p<\prod_{p\in B}p,\qquad
 \prod_{p\in A}(p-1)>\prod_{p\in B}(p-1).
 \tag{1}
$$

A record divisible by every member of $A$ and by no member of $B$ is impossible. Replace $\prod_{p\in A}p$ by $\prod_{p\in B}p$. The resulting integer is larger. Removing one copy of a prime $p$ divides the totient by $p-1$ or by $p$ according as the original exponent was 1 or higher. Each new prime multiplies it by $p-1$. Thus the totient strictly decreases. For example, $A=\{157,179,211\}$ and $B=\{151,173,227\}$ give products $5\,929\,733<5\,929\,921$ and shifted products $5\,831\,280>5\,830\,800$. This finite example illustrates only the exchange.

We prove the stronger statement that **any** $S$ of at least $Y^{0.249}$ distinct integers with $|p-Y|\le Y^{0.276}$ contains such a pair. Primality enters only in converting a reversal into a restriction on totients.

## 2. From order preservation to a large Fourier product

Write $e(v)=\exp(2\pi i v)$, let $\|v\|$ denote distance to the nearest integer, and set

$$
 a(x)=\tfrac12(\log x+\log(x-1)),\qquad
 b(x)=\tfrac12(\log x-\log(x-1)),\qquad
 T=Y^{3.880}.
$$

For $p\in S$ let $\epsilon_p$ be independent differences of two independent fair Bernoulli variables taking values in $\{0,1\}$. Define $A_0=\sum_{p\in S}\epsilon_p a(p)$ and $B_0=\sum_{p\in S}\epsilon_p b(p)$. If (1) never occurs, then

$$
 |B_0|\le |A_0|
 \tag{2}
$$

for every choice of signs. Otherwise $A_0+B_0$ and $A_0-B_0$ have opposite signs and the positive and negative supports, ordered appropriately, give (1). The joint characteristic function is nonnegative,

$$
 \Phi(t,s)=\mathbb E\,e(tA_0+sB_0)
 =\prod_{p\in S}\cos^2(\pi(ta(p)+sb(p))).
$$

Take a real smooth nonnegative function $g$ supported in $(-1/16,1/16)$ with positive integral and put $f=g*g(-\,\cdot\,)$. Thus $f\ge0$ has support in $[-1/8,1/8]$, $\widehat f=|\widehat g|^2\ge0$ with $\widehat f(0)>0$, using the kernel $e(-tx)$. If (2) holds then

$$
 \Re\mathbb E f(TA_0)e(TB_0)
 \ \ge 2^{-1/2}\mathbb E f(TA_0)
 \ \gg \frac{1}{T |S|\log Y}.
 \tag{3}
$$

For the last bound use Fourier inversion,

$$
 \mathbb E f(TA_0)e(sB_0)
 =\frac1T\int_{\mathbb R}\widehat f(t/T)\Phi(t,s)\,dt,
 \tag{4}
$$

with $s=0$. For $|t|\le c/(|S|\log Y)$ and a sufficiently small absolute $c>0$, the deterministic bound $|A_0|\le 2|S|\log Y$ gives $\Phi(t,0)\ge1/2$. The rest of the integrand is nonnegative.

We show that (4) with $s=T$ decays faster than any fixed power of $Y$. It is enough to prove

$$
 \sum_{p\in S}\|t a(p)+T b(p)\|^2 >Y^{0.0001}
 \qquad(|t|\le Y^{3.881}).
 \tag{5}
$$

Indeed $\cos^2(\pi v)\le\exp(-4\|v\|^2)$ follows from $\sin(\pi u)\ge 2u$ on $[0,1/2]$. Beyond this range $|t|/T>Y^{0.001}$ and the Schwartz decay of $\widehat f$ suffices. Equations (3)–(5) contradict each other because $|S|\ll Y^{0.276}$.

## 3. A counting bound for a real phase with a rational polynomial removed

Let $I$ be a real interval of length $W$, $k\in\{3,4\}$, $h,q$ positive integers, $P$ a polynomial with integer coefficients and $R$ a real $C^k$ function on $I$. Suppose

$$
 |R^{(k)}|\ge h\lambda>0,\quad \operatorname{osc}_I R\le M,\quad 0<h\delta<1/4.
$$

Then

$$
 \#\{n\in I\cap\mathbb Z\colon \|R(n)+P(n)/q\|\le h\delta\}
 \ll_k h\delta W+(\delta/\lambda)^{1/k}+q(M+1).
 \tag{6}
$$

To prove this, fix a residue class modulo $q$, so that $P(n)/q$ has a fixed fractional part $\alpha$. Split $I$ into $O_k(1)$ pieces on which $R$ is strictly monotone and $|R'|$ monotone. This follows from Rolle's theorem applied to $R'$ and $R''$. On each piece the inverse change of variable $v=R(x)$ has monotone absolute derivative on the interior. A possible singularity at an endpoint is treated by a limit.

Put $\eta=h\delta$. Consider the strips $|v+\alpha-j|\le\eta$ for integral $j$. Starting at the end where the absolute inverse derivative is largest, the first strip meeting the image has preimage of length $O_k((\eta/(h\lambda))^{1/k})$. In fact on any interval of length $\ell$ mapped into an interval of length $2\eta$, the $k$th finite difference with step $\ell/k$ is at most $2^{k+1}\eta$, and its absolute value is at least $h\lambda(\ell/k)^k$ by repeated integration. Each later strip has preimage length at most $2\eta/(1-2\eta)$ times that of its preceding gap, by monotonicity. These gaps are disjoint. Summing gives preimage length $O_k(\eta W+(\delta/\lambda)^{1/k})$ per residue class, in $O_k(M+1)$ intervals. A progression of spacing $q$ has at most length divided by $q$ plus one point per interval. Summation over the $q$ classes proves (6).

## 4. Forcing a common rational approximation

Suppose (5) fails at some $t$. Write $F_t(x)=ta(x)+Tb(x)$ and $\delta=Y^{-0.1244}$. All but at most $Y^{0.2489}$ members of $S$ have $\|F_t(p)\|\le\delta$, by $0.0001+2(0.1244)=0.2489$. Call these remaining points good. Choose an integer block length

$$
 W=\begin{cases}
 \lfloor Y^{0.276}\rfloor & (|t|\le Y^{3.3}),\\
 \lfloor Y^{0.217}\rfloor & (Y^{3.3}<|t|\le Y^{3.881}).
 \end{cases}
$$

Partition the interval of candidate integers into blocks of length $W$, padding the last one. Some block $u+1,\ldots,u+W$ contains $\gg W Y^{-0.027}$ good points. Throughout the block $x=Y+O(Y^{0.276})$.

Let $c_j=F_t^{(j)}(u)/j!$ and $P_4(z)=\sum_{j=0}^4 c_j z^j$. For each fixed $j\ge1$,

$$
 \frac{(-1)^{j-1} x^j}{(j-1)!}F_t^{(j)}(x)
  =\frac{t+T}{2}+\frac{t-T}{2}(1-1/x)^{-j}
  =t-\frac{jT}{2Y}
  +O_j\!\left(\frac{|t|}{Y}+\frac{T(1+|x-Y|)}{Y^2}\right).
 \tag{7}
$$

Thus the Taylor error on $0\le z\le W$ is
$O((|t|+T/Y)Y^{-5}W^5)$, which is $O(Y^{-0.325})$ in the first range and $O(Y^{-0.034})$ in the second. Both are $o(1/H)$ for $H=\lfloor Y^{0.02705}\rfloor$.

Set $V_h=\sum_{z=1}^W e(hP_4(z))$. The Fejér kernel $H^{-1}|\sum_{j=0}^{H-1}e(jv)|^2$ is nonnegative everywhere and $\gg H$ for $\|v\|\le1/(4H)$. All good points have $\|P_4(z)\|\le1/(4H)$ for large $Y$. Expanding the kernel and using $H Y^{-0.027}\to\infty$ therefore gives

$$
 \sum_{1\le h<H}|V_h|\gg HWY^{-0.027}.
$$

Keep just the harmonics $\mathcal H=\{1\le h<H:|V_h|\ge W Y^{-0.02705}\}$. The same lower bound holds, since the discarded sum is $O(HW Y^{-0.02705})$.

We use a large Weyl sum theorem of Baker, Chen and Shparlinski, [*Large Weyl sums and Hausdorff dimension*, equation (2.1), p. 8](https://arxiv.org/pdf/2108.10439#page=8) and [Lemma 5.5, pp. 23–24](https://arxiv.org/pdf/2108.10439#page=23). For degree four the parameter $D$ in that lemma is 8. Its threshold $A>W^{7/8+\epsilon_0}$ holds for $A=|V_h|/2$, $h\in\mathcal H$, with a fixed $\epsilon_0=0.0001$, since $0.217(1/8-0.0001)>0.02705$. The constant term changes only the phase of the sum. Set $D_h=W/|V_h|$. The lemma gives a common positive denominator $q_h$ and integers $b_{j,h}$ such that

$$
 q_h\le D_h^4Y^{o(1)},\qquad
 |q_hh c_j-b_{j,h}|\le D_h^4W^{-j}Y^{o(1)}
 \quad(1\le j\le4).
 \tag{8}
$$

Indeed, in the notation of that lemma $q_h=\prod_{i=2}^4q_i$ satisfies $q_h\le(\prod_i q_i^{1/i})^4$ and $q_h\prod_i q_i^{-4/i}\le1$. Integer parts of the input coefficients can be restored to the numerators. All little-oh factors are uniform here for the fixed degree and threshold margin.

For each $j=3,4$, the rationals $b_{j,h}/(h q_h)$ are identical as $h$ varies over $\mathcal H$. To see this, multiply the difference of two approximations by both denominators. By (8) the absolute value of the resulting integer is

$$
 \ll Y^{9(0.02705)+o(1)}W^{-j}=o(1)
$$

since $W\gg Y^{0.217}$. Let $Q$ be the reduced denominator of this common rational for one such $j$. Then $Q\le Y^{5(0.02705)+o(1)}$ and $Q/\gcd(Q,h)\mid q_h$. By (8),

$$
 |V_h|\le W Y^{o(1)}\left(\frac{\gcd(Q,h)}{Q}\right)^{1/4}.
$$

Consequently

$$
 HWY^{-0.027}\ll \sum_{h\in\mathcal H}|V_h|
 \le HWY^{o(1)} Q^{-1/4}\sum_{d\mid Q}d^{-3/4}
 \le HWY^{o(1)} Q^{-1/4}.
$$

The middle inequality follows by counting the multiples of $d$ up to $H$. The last uses the elementary divisor bound. For each fixed $\epsilon>0$, $a+1\le p^{a\epsilon}$ for all $a\ge0$ once $p\ge2^{1/\epsilon}$. The remaining finitely many primes require only a constant factor each. Thus $Q\le Y^{0.108+o(1)}$.

In particular **if $|c_j|\ll Y^{-0.119}$ for $j=3$ or 4, then $b_{j,h}=0$ for every $h\in\mathcal H$**. A nonzero rational as above has absolute value at least $Y^{-0.108-o(1)}$, while the error bound in (8) divided by $hq_h$ is at most $Y^{0.1082+o(1)}W^{-j}$. Using just one harmonic would lose a factor of $H$ in the denominator and would not yield this implication at these exponents.

## 5. The contradiction

Fix $h\in\mathcal H$, put $q=q_h$, $P(z)=\sum_{j=1}^4 b_{j,h}z^j$, and $R(z)=h F_t(u+z)-P(z)/q$. By the Taylor error and (8),

$$
 q(1+\operatorname{osc}_{[0,W]} R)\ll Y^{0.1082+o(1)}.
 \tag{9}
$$

For this estimate subtract the constant $hc_0$. The four polynomial errors contribute $O(D_h^4Y^{o(1)})$ after multiplication by $q$. The Taylor remainder contributes $o(q)$ because $h<H$.

By (7), $|c_4|\ll Y^{-0.119}$ throughout, so $P$ has degree at most three. There are three cases.

* If $|t|>Y^{3.3}$, then $|F_t^{(4)}|\gg Y^{-0.7}$ on the block. Use (6) with $k=4$, $\lambda\asymp Y^{-0.7}$.
* If $|t|\le Y^{3.3}$ and $|t-2T/Y|\ge T/(8Y)$, then $|F_t^{(4)}|\gg T/Y^5=Y^{-1.12}$ on the block. Use $k=4$, $\lambda\asymp Y^{-1.12}$.
* In the remaining case $|t-2T/Y|<T/(8Y)$, one has $|F_t^{(3)}|\asymp T/Y^4=Y^{-0.12}$ on the block. Now $b_{3,h}=0$ too, so $P$ has degree at most two. Use $k=3$, $\lambda\asymp Y^{-0.12}$.

In all cases choose the implicit constant in $\lambda$ small enough to have $|R^{(k)}|\ge h\lambda$. Equation (6) bounds the number of good points. The following table gives exponents of $Y$. The first column is a lower bound up to a fixed positive factor. The last column allows $o(1)$ in its exponent.

| Range | Good points required | $h\delta W$ | $(\delta/\lambda)^{1/k}$ | $q(1+\operatorname{osc}R)$ |
|---|---:|---:|---:|---:|
| High, fourth derivative | 0.190 | 0.11965 | 0.1439 | 0.1082 |
| Low, fourth derivative | 0.249 | 0.17865 | 0.2489 | 0.1082 |
| Low, third derivative | 0.249 | 0.17865 | $-0.0044/3$ | 0.1082 |

Each upper bound is strictly smaller than the required order. This proves (5) and completes Theorem 1.

## 6. Counting records

Let $U$ be as in Theorem 1. A family on a ground set of $N$ elements that shatters no set of size greater than $d$ has at most $\sum_{j=0}^d\binom Nj$ members. To verify this, split on the last coordinate, then delete it in both families. Their union has shattering dimension at most $d$. Their intersection has dimension at most $d-1$, because a set shattered in the intersection can be extended by the last coordinate. The sizes of union and intersection sum to the original size. Induction gives the formula by Pascal's identity, with the empty family assigned dimension $-1$.

Taking $d=\lfloor Y^{0.249}\rfloor$ thus bounds the log of the number of possible record supports on $U$ by $O(Y^{0.249}\log Y)$. This conclusion uses no theorem about primes in short intervals.

For the global conclusion the required **separate localization input** is the following. Write $S_n=\{p:p\mid n\}$ and $T_y=\{p:p\le y,\ p\text{ prime}\}$. For every $\epsilon>0$, assume that all records at threshold $y=Y-1$ satisfy

$$
 \#\{p\in S_n\triangle T_y\colon |p-Y|>Y^{0.276}\}
 \ll_\epsilon Y^{0.249+\epsilon}.
 \tag{L}
$$

A sufficient alternative is to have the total displacement of all but $O_\epsilon(Y^{0.249+\epsilon})$ changes bounded by $O_\epsilon(Y^{0.525+\epsilon})$, since $0.525-0.276=0.249$. A bound only on the **number** of changes by $O_\epsilon(Y^{0.525/2+\epsilon})$ would not suffice.

By [the primorial comparison, Sections 2–3](SparseTotient.md), $Y\ll1+\log x$, every prime factor of such a record is at most $Y^3$, and $n/\operatorname{rad}(n)<Y^2$. Thus (L) gives at most $\exp(O_\epsilon(Y^{0.249+\epsilon}\log Y))$ choices outside $U$. Inside $U$ use Theorem 1, and the remaining multiplicities cost only a factor $Y^2$. Summing over $Y$ and applying (L) with a smaller $\epsilon$ proves the stated global estimate. The dependence on (L) is explicit. The local obstruction, including all the Fourier analysis above, requires no such assumption.

## Reproduction

[VCExchange.lean](VCExchange.lean) proves the arithmetic exchange, including arbitrary powers of the removed primes, and the finite support bound. In particular **VCExchange.trace_count** takes a reversal on every subset of size greater than $d$ as its explicit hypothesis and derives the binomial sum bound for any finite list of records. The six-label example is checked in the Lean kernel. The analytic proof of the large-set hypothesis, including the large Weyl sum theorem, is outside this Lean file.

Run **python -B verify_exchange.py** with Python 3.10 or newer. The [script](verify_exchange.py) checks 24 strict exponent inequalities in rational arithmetic, including the margin $0.0000533$ at the Baker threshold. It also checks 320 exchanges with varying multiplicities, all 65,536 set families on four labels and 30,848 divisor-grouping inequalities. These computations do not infer an asymptotic bound from samples.
