# A matching lower bound for the single primorial comparison

This companion to [the displacement upper bound](SparseTotient.md) concerns the larger comparison set. For $t\ge0$ write $\mathcal P(t)=\prod_{p\le t}p$. For an integer $n\ge1$ put

$$
 y(n)=\max\{t\in\mathbb N:t\mathcal P(t)\le n\},\qquad
 P=\mathcal P(y(n)),\qquad Q(n)=P\cdot(\lfloor n/P\rfloor+1).
$$

Let $A(x)$ count the positive $n\le x$ with $\varphi(n)<\varphi(Q(n))$.

**Theorem.** As $x\to\infty$,

$$
\boxed{\displaystyle \log A(x)\asymp\sqrt{\frac{\log x}{\log\log x}}.}
$$

The upper bound is Theorem 1 of the companion note. The lower bound below shows that testing just this one larger integer cannot improve its order of magnitude. The constructed integers need not pass any other comparison. In particular this gives no lower bound for the number $F(x)$ of sparsely totient integers.

## A finite construction

Take a prime $Y\ge 100$, a positive real $H\le Y/10$, and an integer $k\ge8$ with $100kH\le Y$. Suppose there is an interval of length $H$ containing $Y$, at least $k$ primes strictly to its left and at least $2k$ primes strictly to its right. Set $y=Y-1$, $P=\mathcal P(y)$. Fix $k$ of the left primes as $M$. Choose any $k$ of the $2k$ right primes as $E$. We will construct a different $n<2YP$ for each such $E$.

Write $r=\prod_{e\in E} e/\prod_{m\in M}m=1+\varepsilon$. Pair $M$ and $E$ arbitrarily. Each pair satisfies $m\ge9Y/10$ and $1\le e-m\le H$. Expanding the product of $1+(e-m)/m$ and then bounding its logarithm gives

$$
 \frac kY\le\varepsilon,\qquad
 \log r\le\frac{10kH}{9Y}\le\frac1{90},\qquad
 0<\varepsilon\le\frac1{89}<\frac1{40}.
 \tag{1}
$$

Here $e^t\le(1-t)^{-1}$ for $0\le t<1$. With $f(p)=1-1/p$, the analogous density change is much smaller, since

$$
 \frac{f(e)}{f(m)}-1=\frac{e-m}{e(m-1)}\le\frac{2H}{Y^2}.
$$

Consequently
$$
 \prod_{e,m}\frac{f(e)}{f(m)}
 \le \exp\!\left(\frac{2kH}{Y^2}\right)
 \le (1-1/(50Y))^{-1}<1+\frac1{4Y}, \tag{2}
$$
where the product runs over the chosen pairs.

**Rounding with two even multipliers.** Let $a$ be the least positive odd integer strictly above $Y\varepsilon$, and let $R$ be the least positive even integer strictly above $a/\varepsilon$. These choices give

$$
 Y\varepsilon<a\le Y\varepsilon+2,\qquad
 a<R\varepsilon\le a+2\varepsilon,\qquad
 Y<R\le Y+\frac{2Y}k+2\le\frac32 Y.
$$

It follows that $B=\lfloor Rr\rfloor+1=R+a+1$ is even and
$$
 B-Rr\ge1-2\varepsilon>\tfrac12,\qquad
 R<B\le\tfrac32Y(1+1/40)+1<\tfrac85Y . \tag{3}
$$

Every prime divisor of either $R$ or $B$ is at most half that number, since the numbers are even and exceed two. Thus all these divisors are below $4Y/5$. They already divide $P$ and none belongs to $M$.

Now let $n=PRr$, an integer because $\prod_{m\in M}m\mid P$. We have
$$
 yP<n<2YP<Y^2P=Y\mathcal P(Y).
$$

Therefore $y(n)=y$ by monotonicity, and $Q(n)=PB$. The prime divisors of $n$ are exactly those of $P$ with $M$ removed and $E$ added, whereas the prime divisors of $Q(n)$ are exactly those of $P$. By (2) and (3),

$$
 \frac{\varphi(n)/n}{\varphi(Q(n))/Q(n)}
 <1+\frac1{4Y}<1+\frac{B-Rr}{Rr}=\frac{Q(n)}n.
$$

This is the required strict totient comparison. The set $E$ can be recovered as the prime divisors of $n$ greater than $Y$, which proves injectivity. We have obtained at least $\binom{2k}{k}\ge2^k$ such integers.

## Finding the interval for every large cutoff

Set $X=\tfrac14\log x$, $H=\sqrt{X\log X}$ and $U=\sqrt{X/\log X}$. Write $\theta(t)=\log\mathcal P(t)$. The elementary Chebyshev bounds
$\theta(X)\ge X/2$ for all sufficiently large $X$ and $\theta(t)\le t\log4$ give

$$
 \theta(X)-\theta(X/4)\ge X(1/2-\tfrac14\log4)> X/10.
$$

For the lower bound, the central binomial argument in Section 5 of [the companion note](SparseTotient.md) gives $\theta(X)\ge(\log2-o(1))X$. The upper bound follows, for example, from the elementary primorial inequality $\mathcal P(m)\le4^m$ for integers $m$ ([Mathlib, Primorial](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/NumberTheory/Primorial.lean)). Both estimates are also available in [Mathlib, Chebyshev](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/NumberTheory/Chebyshev.lean) as the bounds on $\theta$.

Thus $(X/4,X]$ contains at least $X/(10\log X)$ primes. Partition it into at most $2X/H$ intervals of length at most $H$. One of them contains at least $U/20$ primes. Take $k=\lfloor U/1000\rfloor$, which is at least 8 for large $x$. Since $3k+1\le U/20$, take its $(k+1)$-st prime for $Y$. The required neighboring primes exist, $H\le Y/10$ eventually, and
$100 k H\le X/10<Y$. The finite construction applies, and

$$
 \log(2YP)\le\log(2X)+X\log4<4X=\log x .
$$

This proves the lower bound $\log A(x)\ge k\log2\gg\sqrt{\log x/\log\log x}$ for every sufficiently large $x$.

## Reproduction

[verify_sharp.py](verify_sharp.py) checks a finite instance with integer and rational arithmetic. It works with products relative to $P$, so there is no need to expand the primorial. The instance is a test of the finite construction. The uniform supply of intervals comes from the proof above.
