# Selecting a nearly minimal full family of characters

[Lean source](SmoothModulus.lean) · [Full-residue decoder](FULL-RESIDUES.md) · [Audit](check.log)

## Problem and result

To recover all prime pairs of sums through $X$ by the full-residue decoder, one may take **any** modulus $q>X$. The number of complex logarithmic entries in this data format is $\varphi(q)$. Which modulus should we use?

Write $P(y)=\prod_{p\le y}p$ over primes and fix an integer $X\ge1$. Choose

$$
y=\max\{t\ge1:tP(t)\le X\},\qquad P=P(y),\qquad Q=P\left(\left\lfloor X/P\right\rfloor+1\right).
$$

**Theorem.** The following simultaneous bounds hold.

$$
X<Q\le X+P\le X(1+1/y),\qquad
\varphi(Q)\log(y+1)\le Q,\qquad
\varphi(Q)\le(1+1/y)^3\varphi(q)\quad(q>X).
$$

In particular $\varphi(Q)=o(X)$, and the count divided by $\min_{q>X}\varphi(q)$ tends to 1. Indeed $y\to\infty$ since every fixed $t$ is admissible for $X\ge tP(t)$. More quantitatively, $P(t)\le4^t$ implies $y\ge\lfloor\log_4\sqrt X\rfloor$ for large $X$, so the count is $O(X/\log\log X)$. No asymptotic distribution of primes is needed.

For each $\chi\bmod Q$ take the principal logarithm of $L(2,\chi)$ with mean absolute error at most $1/(648Q^2)$. Use the [unit test](FullResidues.lean) with its square check. A nonunit $a$ is prime exactly when it belongs to the prime divisors of $Q$. The same small factor list serves all targets. Besides the primes up to $y$, only the factor $Q/P\le(y+1)^2$ needs factoring. This recovers every ordered pair for **every** $0\le N\le X$. See `SmoothModulus.chosen` for the conjunction of the finite comparison and recovery theorems.

The minimization compares full character lists with $q>X$ at $s=2$. It makes no optimality claim for a method using symmetry, a different evaluation point, a subset of characters or a different precision. The cost of producing the data and the cost of factoring or decoding are separate. A direct prime sieve is a practical baseline.

## Proof of the bounds

Put $R(n)=\varphi(n)/n$ for $n>0$, and $r=y/(y+1)$. The next primorial grows by at most $y+1$, so maximality gives

$$
yP\le X < (y+1)P(y+1)\le(y+1)^2P.
$$

The interval bound is immediate. The product $R(n)=\prod_{p\mid n}(1-1/p)$ decreases under divisibility, so $R(Q)\le R(P)$. To bound $R(P)$ take $L=\operatorname{lcm}(1,\ldots,y)$. It has the same prime divisors as $P$. For $1\le d\le y$,

$$
 \frac{\varphi(L/d)}L=\frac1d R(L/d)\ge\frac1d R(P).
$$

Sum and use $\sum_{d\mid L}\varphi(L/d)=L$. Thus $R(P)H_y\le1$ and $H_y\ge\log(y+1)$.

Now let $T$ be the primes up to $y$, $S$ the prime divisors of a competitor $q>X$, and $d=|S|-|T|$. Cancel common primes.

* For $d\le2$, every extra factor $1-1/p$ is at least $r$, and every missing factor is at most $r$. Hence $R(q)\ge r^d R(P)\ge r^2R(P)$.
* For $d\ge2$, use $\varphi(q)\ge\prod_{p\mid q}(p-1)$. Every extra factor $p-1$ is at least $y$ and every missing factor at most $y$. Hence $\varphi(q)\ge y^2\varphi(P)> Xr^2R(P)$.

In both cases $\varphi(q)\ge Xr^2R(P)$. Compare this with $\varphi(Q)\le Xr^{-1}R(P)$.

The Lean development proves the finite inequalities and the explicit threshold-growth statement. The limiting observations follow as above. The related extremal integers are called sparsely totient numbers. See [Masser and Shiu (1986)](https://msp.org/pjm/1986/121-2/pjm-v121-n2-p11-s.pdf) for their classical study. Here the minimization occurs because a full data vector has one coordinate per unit of the chosen modulus.
