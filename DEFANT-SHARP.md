# When can the largest prime occur twice?

Fix a positive integer $r$ and a prime $p>r$. Let $p^+$ be the next prime.
As in [Defant, *INTEGERS* 15 (2015), A18](https://math.colgate.edu/~integers/p18/p18.pdf#page=2),
$B_r$ consists of the positive integers without prime divisors at most $r$.
On $B_r$ set $S_r(n)=n\prod_{\ell\mid n}(1-r/\ell)$, the product over
distinct prime divisors. A record $n\in F_r$ has $S_r(n)<S_r(m)$
for all $m>n$ in $B_r$. Denote the largest prime divisor of $n>1$ by $P(n)$.

**Theorem.** There is a record with $P(n)=p$ and $p^2\mid n$ if and only if
$p^+>p+r$. When this holds, a record with the exponent of $p$ exactly two
is
$$
 n=p\prod_{r<\ell\le p}\ell ,
$$
where $\ell$ runs through the primes. The product without the leading
$p$ is always a record and has exponent one at $p$. The criterion
is independent of any upper bound on the possible exponents.

In particular, exponent two occurs at arbitrarily large primes for every
fixed $r$. Indeed, for arbitrarily large integers $b$, all integers from
$b!+2$ through $b!+r+1$ are composite. The largest prime at most $b!+1$
therefore has a gap exceeding $r$, and choosing $b$ prime makes that
prime at least $b$. At $r=2$, the odd primes excluded by the criterion
are exactly the smaller primes in twin prime pairs.

## Prescribing a repeated divisor

More generally, for $1\le d\le p$ the following are equivalent.

1. There is a record $n$ with $P(n)=p$ and a factorization $n=db$
   in which every prime divisor of $d$ also divides $b$.
2. We have $d\in B_r$ and $d+r<p^+$.

**Necessity.** Removing $d$ preserves the prime support of $n$. We have
$S_r(n)=dS_r(b)$, whereas $p^+b>n$ and
$S_r(p^+b)=(p^+-r)S_r(b)$. This proves the strict inequality.

**Sufficiency.** Let $A$ be the primes in $(r,p]$ and put $D=\prod_{\ell\in A}\ell$.
Take $n=dD$. Its prime support is $A$. This construction is the case
with no shift of the last prime in
[Defant's Theorem 1](https://math.colgate.edu/~integers/p18/p18.pdf#page=4).
We give the comparison to include the endpoint with just one prime in $A$.

Let $m>n$ belong to $B_r$, with prime support $C$. If $|C|\le|A|$, then
$$
 \prod_{\ell\in C}(1-r/\ell)\ \ge\ \prod_{\ell\in A}(1-r/\ell).
$$
Indeed each prime of $C\setminus A$ exceeds every prime of
$A\setminus C$, and the unpaired factors on the right are at most 1.
Multiplying by $m>n$ gives $S_r(m)>S_r(n)$.

If $|C|>|A|$, each extra prime outside $A$ has
$\ell-r\ge p^+-r>d$. Pair each missing prime with a larger extra prime.
At least one extra factor remains, and thus
$$
 S_r(m)\ge\prod_{\ell\in C}(\ell-r)
 > d\prod_{\ell\in A}(\ell-r)=S_r(n).
$$
This proves sufficiency. Taking $d=1$ and $d=p$ proves the stated
exponent criteria.

## Verification

The formal statements are in [DefantSharp.lean](DefantSharp.lean).
The principal declarations are `Defant.repeated_iff`, `Defant.exponent_one`,
`Defant.exponent_two_iff`, `Defant.square_largest_iff` and `Defant.unbounded_exponent_two`.
They do not use RH, a numerical cutoff, or the analytic and finite
inputs appearing in the cube-exclusion result.
