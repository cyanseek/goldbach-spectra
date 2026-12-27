# Several simultaneous prime exchanges and sparsely totient integers

**Fourier proof.** See [the deterministic version](PrimeCap.md) for the sharp largest-prime theorem and a smaller logarithmic factor. [RecordCost.lean](RecordCost.lean) proves the compensation and concentration inequalities here from the stated price input. This is a paper proof. The central comparison uses a positive compactly supported smoothing kernel, independent choices of distinct primes and an elementary count of close pairs. No zero-location conjecture is used.

For a positive integer $n$, call $n$ a record if $\varphi(n')>\varphi(n)$ for every integer $n'>n$. Let $F(x)$ count records at most $x$. We prove

$$
\boxed{\displaystyle \log F(x)\ll
    (\log x)^{21/80}(\log\log x)^8.} \tag{1}
$$

This concerns the records themselves. Testing only the next multiple of a primorial gives the larger set $A(x)$ of [SparseTotient.md](SparseTotient.md). Its order of growth in the logarithm is addressed separately in [SharpComparison.md](SharpComparison.md).

## 1. Arithmetic notation and the target estimate

Write $\mathcal P(t)=\prod_{p\le t}p$ with $p$ prime,
$y=\max\{t\in\mathbb N:t\mathcal P(t)\le n\}$, $Y=y+1$,
$P=\mathcal P(y)$ and $R=n/\operatorname{rad}(n)$. Let $M$ be the primes below $Y$ missing from $n$ and $E$ the primes at least $Y$ dividing $n$. Put $d=|E|-|M|$, $f(t)=1-1/t$ and $\rho(n)=\varphi(n)/n$.

We recall the elementary bounds from [the single comparison](SparseTotient.md). Since $yP\le n<Y\mathcal P(Y)\le Y^2P$ and the next multiple of $P$ exceeds $n$ by at most $P$, record status implies
$$
 f(Y)^d\le \rho(n)/\rho(P)<1+1/y=f(Y)^{-1}.
$$
Here the left inequality follows by cancelling common primes. Thus $d\ge0$, and $\operatorname{rad}(n)/P\ge Y^d$ implies $d\le1$ and $R<Y^2$. Also each $p\in E$ satisfies $\operatorname{rad}(n)/P\ge pY^{d-1}$, hence $p<Y^3$. The elementary lower Chebyshev bound on $\log\mathcal P(y)$ gives $Y\ll\log x$ when $n\le x$ and $x\ge3$.

All further estimates are for $Y$ sufficiently large. Put
$$
 L=\log Y,\quad \alpha=21/40,\quad k=\lceil L^8\rceil,\quad
 h=32Y^\alpha,\quad H=kh,\quad a=h/Y,\quad
 \varepsilon=k^2a,\quad \beta=\varepsilon^2/Y .
 \tag{2}
$$
In particular $\varepsilon=o(1)$ and $1/Y=o(\varepsilon)$. We will show that **after removing at most one prime** from $M\cup E$, the remainder satisfies
$$
 \sum_p |p-Y|\ll Y\varepsilon=k^2 h . \tag{3}
$$
The single comparison permits cost of order $Y$. The saving in (3) comes from producing a larger candidate within a relative distance $O(\beta)$ and compensating for the leading change in $\rho$.

## 2. The supply of primes

We use the [final lower bound in Baker, Harman and Pintz, *The difference between consecutive primes, II*, p. 562](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf#page=31),
$$
 \pi(u+u^{21/40})-\pi(u)\gg u^{21/40}/\log u
$$
for every sufficiently large real $u$. The proof needs this quantitative lower bound, including its uniformity in $u$.

For $1\le i\le k$, let $I_i=[Y-ih,Y-(i-1)h)$. Each contains $\gg h/L$ primes, as do its first and last quarters. Indeed $H=o(Y)$, and a subinterval of length $u^\alpha$ fits strictly inside each quarter with $u\asymp Y$. Also choose any $k$ distinct primes $e_i$ in $(Y,Y+H]$. These will remain fixed.

Let $m_i$ be independently uniform on the primes in $I_i$. Their intervals are disjoint, so all $m_i$ are distinct and divide $P$. Write
$$
 S=\sum_{i=1}^k\log(e_i/m_i),\qquad
 \mu=\mathbb E S,\qquad \sigma^2=\operatorname{Var} S.
$$
For every outcome,
$$
 0<S\le k\log\frac{Y+H}{Y-H}\le 3\varepsilon. \tag{4}
$$

## 3. A uniform approximation lemma

**Lemma.** For every real $b$ with $|b-\mu|\le a$, some outcome satisfies
$$
 b<S<b+\beta. \tag{5}
$$

We prove this by Fourier inversion. We first rule out concentration of phases at all the frequencies required by a compactly supported kernel.

### 3.1. High frequencies by counting short differences

Set $r=2\lceil10L\rceil$, $T=4r/\beta$ and $\lambda=L^{-3}$. From (2),
$$
 T\ll Y^{39/20},\qquad h^2/Y\gg Y^{1/20}.
$$
For any of the intervals $I_i$, any real $\theta$ and
$1/(4a)\le t\le T$, we claim that the number of **all integers** $v$ in the interval with
$$
 \operatorname{dist}(t\log v-\theta,2\pi\mathbb Z)\le\lambda
 \tag{6}
$$
is $o(h/L)$, uniformly.

For $t\le Y/L^2$, the derivative of $t\log v$ is comparable to $t/Y$ on the interval. Its image meets $O(1+th/Y)$ relevant arcs. Each inverse image contains $O(1+\lambda Y/t)$ integers. The product is $o(h/L)$ since $th/Y\ge1/4$.

For $Y/L^2\le t\le T$, put
$$
 D=\left\lfloor\min\left(\frac h2,\frac{Y^2}{tL^4}\right)\right\rfloor .
$$
Then $D/L\to\infty$ uniformly. If at least $c h/L$ integers satisfied (6) for a fixed $c>0$, there would be $\gg_c hD/L^2$ pairs among them at distances $1\le d\le D$. Indeed, partition the interval into $O(h/D)$ blocks of length at most $D$ and apply Cauchy–Schwarz to the occupancies, subtracting the diagonal.

In any such pair $v,v+d$, the phase $t\log(1+d/v)$ is within $2\lambda$ of $2\pi\mathbb Z$. This phase is monotone in $v$ with derivative of absolute value comparable to $td/Y^2$. Thus the number of pairs is at most a constant times
$$
 \begin{aligned}
 \sum_{1\le d\le D}
 \left(1+\frac{tdh}{Y^2}\right)
 \left(1+\frac{\lambda Y^2}{td}\right)
 &\ll D+\frac{thD^2}{Y^2}+
       \frac{\lambda Y^2\log(2D)}{t}+\lambda hD\\
 &=o(hD/L^2).
 \end{aligned}
$$
Indeed $tD/Y^2\le L^{-4}$ and
$Y^2/(thD)\ll YL^2/h^2+L^4/h=o(1)$. This contradiction proves the uniform claim.

Rotate the average of $\exp(it\log m_i)$ to the positive real axis. By (6) at most half the primes in its interval lie within $\lambda$ of that direction for large $Y$. Hence its modulus is at most $1-c_0L^{-6}$ with an absolute $c_0>0$. Independence now gives
$$
 |\mathbb E e^{it(S-\mu)}|
 \le \exp(-c_0 k L^{-6})\le e^{-c_0 L^2},
 \qquad 1/(4a)\le |t|\le T . \tag{7}
$$

### 3.2. Low frequencies and a compact positive kernel

Let $X_i$ be the centered summand of $S$ coming from $m_i$. Its range has length at most $2a$. By the prime counts in the two outer quarters of $I_i$ and the trivial upper bound $h+1$ for all its integers, each outer quarter has probability $\gg1/L$. Using two independent copies gives
$$
 c_1 k a^2/L^2\le \sigma^2=\sum_i\mathbb E X_i^2\le4ka^2 .
 \tag{8}
$$
In particular $a/\sigma\to0$. For $|t|\le1/(4a)$, use $1-\cos v\ge v^2/4$ on $|v|\le1$ with $v=t(X_i-X_i')$ and $X_i'$ an independent copy. Multiplying the resulting bounds for the squared moduli gives
$$
 |\Phi(t)|\le\exp(-t^2\sigma^2/4),\qquad
 \Phi(t)=\mathbb E e^{it(S-\mu)}.
 \tag{9}
$$
Moreover for each fixed $u$ one has $\Phi(u/\sigma)\to e^{-u^2/2}$. To see this, expand each centered characteristic function to second order. The sum of absolute remainders is $O(|u|^3a/\sigma)$ since $|X_i|\le2a$. The largest variance divided by $\sigma^2$ tends to zero, and the sum of the normalized variances is one.

Take $K$ to be the probability density of the sum of $r$ independent uniforms on $[-\beta/(2r),\beta/(2r)]$. Its support is $[-\beta/2,\beta/2]$, its endpoint values are zero, and its characteristic function is
$$
 \widehat K(t)=\left(\frac{\sin(\beta t/(2r))}{\beta t/(2r)}\right)^r .
$$
These positive translations can equivalently be obtained by grouping dyadic symmetric steps as in [FiniteHeight.md](FiniteHeight.md), motivated by [Artin holomorphy and positive interpolation, Lemma 6.7](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Artin-holomorphy-and-positive-interpolation-December-25-2026/paper.pdf). The only facts about the kernel used here follow directly from the displayed convolution.

With $b'=b+\beta/2$, Fourier inversion gives
$$
 2\pi\sigma\,\mathbb E K(S-b')
 =\sigma\int_{\mathbb R}\widehat K(t)\Phi(t)e^{it(\mu-b')}\,dt .
$$
On $|t|\le1/(4a)$ change variables to $u=\sigma t$. The integral including the prefactor converges to $\sqrt{2\pi}$ by (8), (9) and dominated convergence, uniformly for the indicated $b$. Indeed $(a+\beta)/\sigma\to0$ and $\widehat K(u/\sigma)\to1$ by the support bound. The intermediate range contributes $O(\sigma T e^{-c_0L^2})=o(1)$ by (7). The two tails $|t|>T$ contribute at most
$$
 2\sigma\int_T^\infty (2r/(\beta t))^r\,dt
 = \frac{2\sigma T}{r-1}2^{-r}=o(1).
$$
Thus $\mathbb E K(S-b')>0$ for large $Y$. The kernel vanishes outside the open interval between its endpoints. This proves (5).

## 4. Comparing a record to a nearby integer

For any outcome let $V=P\prod_i(e_i/m_i)=P e^S$, a positive integer. The primes $e_i$ are all distinct, and the removed primes $m_i$ are distinct as well. Since the logarithmic derivative of $f(v)$ with respect to $\log v$ is $1/(v-1)$,
$$
 \log\frac{\rho(V)}{\rho(P)}
 =\sum_i\log\frac{f(e_i)}{f(m_i)}\le\frac{S}{Y-H-1}. \tag{10}
$$
Multiplying $V$ by any positive integer never increases its normalized totient. For a record $n$ and any constructed $n'$ with $n<n'<n e^\beta$, we have
$$
 \log\frac{\rho(n)}{\rho(P)}
 <\beta+\log\frac{\rho(n')}{\rho(P)}. \tag{11}
$$

Introduce one number $a_p$ for each changed prime,
$$
 a_p=\begin{cases}
  1-p/Y,&p\in M,\\
  1-Y/p,&p\in E.
 \end{cases}
 \quad
 W=\sum_{p\in M\cup E}a_p,\qquad
 U=\prod_{p\in M\cup E}(1-a_p).
$$
All $a_p$ lie in $[0,1)$. Cancelling the unchanged prime factors gives
$$
 U=\frac{Y^dP}{\operatorname{rad}(n)},\qquad
 W\le Y\log\frac{\rho(n)}{\rho(P)f(Y)^d}. \tag{12}
$$
For the inequality use $\log(1-u)-\log(1-v)\ge v-u$ for $0\le u\le v<1$. A prime in $E$ contributes at least $1-Y/p$ after multiplication by $Y$. A prime in $M$ contributes at least $Y/p-1\ge1-p/Y$.

### Case $d=0$

Set $z=n/P\ge Y-1$ and $J=\lfloor z e^{-\mu}\rfloor$. By (4), $J\ge Y/2$ for all sufficiently large $Y$, and $b=\log(z/J)$ satisfies $0\le b-\mu\le1/J<a$. Use (5) with this $b$ and take $n'=JV$. Then $\log(n'/n)=S-b\in(0,\beta)$. From (10)–(12),
$$
 W\le Y\beta+\frac{YS}{Y-H-1}\ll\varepsilon.
 \tag{13}
$$

### Case $d=1$

Here let $z=\operatorname{rad}(n)/P=Y/U$, so $n=RPz$. If $z/Y\le1+10\varepsilon$, then $W\le-\log U=\log(z/Y)\le10\varepsilon$. Otherwise put $w=z e^{-\mu}$. By (4),
$$
 w\ge Y(1+10\varepsilon)e^{-3\varepsilon}>Y(1+5\varepsilon)
$$
for large $Y$. Choose a prime $q$ with $we^{-a}\le q\le w$. Such a prime exists by the short-interval bound in Section 2. Indeed, $a=32Y^{-19/40}$ and $w\ge Y$, so the interval has length at least $aw/2\ge16w^\alpha$. Also $we^{-a}>Y+H$ for large $Y$, so $q$ divides neither $P$ nor any $e_i$. In particular $f(q)$ is an additional factor in $\rho(qV)$.

Now $b=\log(z/q)$ lies in $[\mu,\mu+a]$. Choose the outcome from (5) for this $b$ and take $n'=RqV$. Then
$$
 0<\xi=\log(n'/n)=S-b<\beta,\qquad q=z e^{-(S-\xi)}\le z .
$$
Since $q\le z$, we have
$$
 \log\frac{f(q)}{f(z)}
 \le \frac1z-\frac1q
 =-\frac{e^{S-\xi}-1}{z}
 \le-\frac{S-\xi}{z}. \tag{14}
$$
This negative term cancels the leading cost of the exchanges when $z$ is near $Y$. Combining (10)–(12) with (14), using $\rho(RqV)\le\rho(qV)$, gives
$$
 \begin{aligned}
 W
 &\le Y\log\frac{f(z)}{f(Y)}
   +Y\beta+S\left(\frac{Y}{Y-H-1}-U\right)+U\xi\\
 &\le \frac{Y}{Y-1}(1-U)+Y\beta
   +S\left(1-U+O(H/Y)\right)+U\xi\\
 &\le 1-U+O\!\left(W\varepsilon+\varepsilon^2\right).
 \end{aligned} \tag{15}
$$
The second line uses $f(z)/f(Y)=1+(1-U)/(Y-1)$. In the last line use $1-U\le W$, $1/Y\le\varepsilon$, $H/Y\le\varepsilon$, $S\le3\varepsilon$ and $Y\beta=\varepsilon^2$.

First (15) implies $W\le2$ for sufficiently large $Y$. Let $s=W-\max a_p$ if the set of changes is nonempty, and $s=0$ otherwise. Index the changes in any order. Telescoping gives
$$
 W-(1-U)=\sum_i a_i\left(1-\prod_{j<i}(1-a_j)\right)
 \ge \tfrac13\sum_{j<i}a_j a_i\ge Ws/6 . \tag{16}
$$
Indeed, for $T_i=\sum_{j<i}a_j$ the product is at most $1/(1+T_i)$ and $T_i\le2$. Also $\sum a_i^2\le W\max a_i$. If $W\le\varepsilon$ the conclusion $s\le\varepsilon$ is immediate. Otherwise (15)–(16) give $s\ll\varepsilon$ by division by $W$.

In both cases, after at most one deletion the remaining sum of the $a_p$ is $O(\varepsilon)$. All remaining primes in $E$ then satisfy $p<2Y$ and $p-Y=p a_p\le2Ya_p$. For $p\in M$, $Y-p=Ya_p$. This proves (3).

## 5. Counting

Write $B=Ck^2 h$ with a sufficiently large constant $C$. For fixed $Y$, the repeated factor $R<Y^2$ and an optional exceptional prime below $Y^3$ cost only polynomially many choices. The membership of $Y$ itself costs at most one bit. For the other changes, record the positive integer distances on each side of $Y$ as two sets. Their total sum is at most $B$. For $\tau=B^{-1/2}$ the number of pairs of sets is bounded by
$$
 e^{\tau B}\prod_{j\ge1}(1+e^{-\tau j})^2
 \le \exp(\tau B+2/(e^\tau-1))
 \le e^{3\sqrt B}.
$$
The data recover all prime divisors and hence $n$. Thus the logarithm of the count for a fixed $Y$ is $O(k\sqrt h)=O(Y^{21/80}(\log Y)^8)$. Finally sum over $Y\ll\log x$, absorbing the finitely many small values of $Y$, to obtain (1).

### Dependence on the short-interval exponent

The proof uses $\alpha>1/2$ in the two short-difference estimates $h^2/Y\gg Y^{2\alpha-1}$ and $T\ll Y^{3-2\alpha}$. For any fixed $\alpha\in(1/2,1)$ with a prime lower bound $\pi(u+u^\alpha)-\pi(u)\gg u^\alpha/\log u$, the same argument gives the exponent $\alpha/2$ in (1) with the same logarithmic factor. All statements are asymptotic. No effective threshold for (1) is claimed.
