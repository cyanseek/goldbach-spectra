# Keeping a primorial record after prescribed omissions

Let $P(v)$ be the product of primes through $v$. The integer $n$ is called a record if $\varphi(u)>\varphi(n)$ for **all** integers $u>n$. We give explicit finite tests with no hypothesis on prime distribution.

**One omission.** For primes $p<v$ put $D=v-p$. If $1024D^4+2<v$, then $P(v)/p$ is a record. The primes need not be consecutive. The test applies to every index $j$ for which the $j$th prime above $p$ is within the indicated distance. It describes actual records without imposing the auxiliary window conditions of [Das, Eyyunni and Patil](https://arxiv.org/pdf/1907.09923#page=3).

**Several omissions.** Let $H$ be a set of $h$ omitted primes, $n=\prod_{\ell\le v,\ \ell\notin H}\ell$, and let $Y$ be an integer with $\pi(Y)=\omega(n)$. Write $D$ for the sum of distances to $Y$ of the primes that belong to exactly one of $n$ and $P(Y)$. If $B\ge\max(4,4D)$ and

$$
 4B^{2h+2}<Y-1,
$$

then $n$ is a record. The exponent depends only on the number omitted. It is independent of how many primes a prospective competitor may change.

**Proof.** By [the moment-preserving lift](NearRecord.lean), there is a squarefree record $u\ge n$ with the same number of prime divisors and the same sums of their powers through degree $2h+1$. The [conversion from centered moments](RecordHistogram.lean) is exact. Consider

$$
 F(Z)=(v+1-Z)\prod_{p\in H}(Z-p)^2 .
$$

It is strictly positive on every prime of $n$ and nonpositive on every other prime. Its sums over the two supports agree. Cancelling common primes, the left side is strictly positive if any prime of $n$ is absent from $u$, while the right side is nonpositive. Thus the supports coincide by cardinality, so $n=u$. For one omission take $Y=v-1$ and $B=4(v-p)$. The changed primes are $p$ and $v$, and $4B^4=1024D^4$.

The full proofs are [Holes.many_holes and Holes.one_hole](Holes.lean). They use no asymptotic or numerical input. [Local counting and rigidity](RecordLocalScale.md) gives a separate condition for a whole interval.
