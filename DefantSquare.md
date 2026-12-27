# Prime squares and sparsely Schemmel totient numbers

**Theorem.** For each positive integer $r$, each prime $p$, and each integer $e\ge 2$,
$p^e\notin F_r$. In particular this settles the square exclusion in
[Defant, *INTEGERS* 15 (2015), A18, Conjecture 1, p. 8](https://math.colgate.edu/~integers/p18/p18.pdf#page=8),
numbered [Conjecture 3.1 in arXiv:1412.3080](https://arxiv.org/pdf/1412.3080#page=9).

The part in question is $e=2$. For $e\ge3$ the exclusion was already
known by [Defant's Theorem 3 and Lemma 3](https://math.colgate.edu/~integers/p18/p18.pdf#page=7).

Let $B_r$ consist of the positive integers having no prime divisor at most $r$.
On this set put

$$
S_r(n)=n\prod_{p\mid n}(1-r/p),
$$

with the product over distinct prime divisors. Put $S_r(n)=0$ off the set.
An integer $n$ belongs to $F_r$ when $n\in B_r$ and all larger
$m\in B_r$ satisfy $S_r(m)>S_r(n)$. The comparison is strict, so a tie
from a larger argument excludes a record.

## A semiprime witness

We use just the following prime interval bound. For every integer $a\ge4$
there is a prime $t$ satisfying

$$
 a<t\le 8a/5. \tag{1}
$$

For an immediate derivation from [Defant's Lemma 2](https://math.colgate.edu/~integers/p18/p18.pdf#page=6),
apply the lemma to the largest prime at most $a$. The exceptional predecessor 2 cannot arise. The other two,
3 and 7, are handled by $t=5$ and $t=11$, respectively. An independent
proof of (1) is included in the Lean files.

Suppose $r<p$, since otherwise $p^2\notin B_r$. It suffices to find primes
$r<q<t$ satisfying

$$
 p^2<qt,\qquad (q-r)(t-r)\le p(p-r). \tag{2}
$$

The pairs $(q,t)$ for $(p,r)=(2,1),(3,1),(3,2)$ can be taken as
$(2,3),(2,5),(3,5)$, respectively. Assume $p\ge5$.

If $5r\ge 3p$, take $q=p$ and choose $t$ by (1) with $a=p$.
Then $t-r\le p$, proving (2).

Suppose $5r<3p$. If $r\ge4$, apply (1) at $a=r$ to obtain
$r<q\le8r/5<p$. For $r=1,2,3$ use $q=2,3,5$, respectively.
In all cases $q<p$. Apply (1) again at $a=\lfloor p^2/q\rfloor\ge p$.
We have $t>p$ and

$$
 p^2<qt\le (8/5)p^2 .
$$

When $5q\le 8r$, all three terms on the right in the following identity
are nonnegative.

$$
\begin{aligned}
 5q\{p(p-r)-(q-r)(t-r)\}
 &= (q-r)(8p^2-5qt)\\
 &\quad +(8r-5q)(p^2-qr)+q(p-r)(2p-3r).
\end{aligned}
$$

For $(r,q)=(1,2)$, the desired difference is at least
$p^2/5-p+1>0$. For $(r,q)=(3,5)$ it is at least
$9p^2/25-3p+6=3(p-5)(3p-10)/25\ge0$. This proves (2).
The integer $m=qt$ lies in $B_r$ and has $S_r(m)\le S_r(p^2)$.

For $e\ge2$, multiply the witness $m$ by $p^{e-2}$. Each prime
newly introduced can only decrease the factor $S_r(n)/n$. Thus

$$
 S_r(p^{e-2}m)\le p^{e-2}S_r(m)\le S_r(p^e).
$$

This last implication is also a consequence of
[Defant's Lemma 3](https://math.colgate.edu/~integers/p18/p18.pdf#page=6).

## Independent verification of (1)

Write $T(x)=\log(\lfloor x\rfloor!)$, $\psi(x)=\sum_{d\le x}\Lambda(d)$
and $\theta(x)=\sum_{p\le x}\log p$, with $p$ prime.
We use the classical Chebyshev factorial ratio. For integers $k\ge0$,

$$
 k+\lfloor k/30\rfloor-\lfloor k/2\rfloor-\lfloor k/3\rfloor-
 \lfloor k/5\rfloor\le1 .
$$

The left side has period 30. Apply the inequality with $k=\lfloor x/d\rfloor$,
multiply by $\Lambda(d)\ge0$, and sum. As
$T(x)=\sum_{d\le x}\Lambda(d)\lfloor x/d\rfloor$, this gives

$$
 \psi(x)\ge T(x)+T(x/30)-T(x/2)-T(x/3)-T(x/5).
$$

Using $\lvert T(y)-(y\log y-y+1)\rvert\le\log y$ for $y\ge1$
and $2^{11}\le3^7,\ 2^{23}\le5^{10}$, we obtain, for $x\ge30$,

$$
 \psi(x)\ge \frac{14\log2+9\log3+5\log5}{30}x-5\log x-1
 \ge \frac{33}{25}x\log2-5\log x-1.
$$

For $x\ge 2^{20}$, the inequality $\log u\le u-1$ at
$u=\sqrt x/1024$ gives $48\log x\le\sqrt x\log2$.
Since $\psi(x)-\theta(x)\le2\sqrt x\log x$, we get

$$
 \theta(x)\ge (33/25-3/48)x\log2>(5/4)x\log2.
$$

Consequently $\theta(8a/5)>\theta(a)$ for $a\ge655360$, by
$\theta(a)\le a\log4$. For smaller $a$, a chain of 28 primes from
5 to 806581 with consecutive ratio at most $8/5$ suffices. Lean checks
the primality and the ratio inequalities directly.

## Lean files

The proof uses Lean 4.36.0 with mathlib at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
The definitions encode $S_r$ in the rationals using truncated subtraction
in the numerator. The prime-power identity is verified separately.
The two principal declarations are `Defant.no_prime_square` and `Defant.no_proper_prime_power`.
See the [definitions and comparison](Defant.lean), the [interval proof](DefantPrime.lean)
and the [final declarations](DefantSquare.lean). Follow the
[build instructions](README.md#reproduce) for [the 16 axiom checks](Audit.lean).

Run `python -B verify_defant.py` to cross-check all 75,959 pairs with
$1\le r<p\le 1000$ and $p$ prime. The program selects the next available
prime at each step. The two ties occur at $(p,r)=(2,1),(3,2)$.

All 16 axiom checks use only `propext`, `Classical.choice` and `Quot.sound`.

Conjecture 2 in the journal article concerns the cube of the largest
prime divisor of a general record. The prime-power theorem above concerns
records whose entire support consists of one prime.
