# Keeping a primorial record after prescribed omissions

Let $P(v)$ be the product of primes through $v$. The integer $n$ is called a record if $\varphi(u)>\varphi(n)$ for **all** integers $u>n$. We give explicit finite tests with no hypothesis on prime distribution.

**One omission.** For primes $5\le p<v$ put $D=v-p$. If $D^2<2(p-1)$, then $P(v)/p$ is a record. The primes need not be consecutive. The test applies to every index $j$ for which the $j$th prime above $p$ is within the indicated distance. It describes actual records without imposing the auxiliary window conditions of [Das, Eyyunni and Patil](https://arxiv.org/pdf/1907.09923#page=3).

**Several omissions.** Let $H$ be a set of $h$ omitted primes, $n=\prod_{\ell\le v,\ \ell\notin H}\ell$, and let $Y$ be an integer with $\pi(Y)=\omega(n)$. Write $D$ for the sum of distances to $Y$ of the primes that belong to exactly one of $n$ and $P(Y)$. If $B\ge\max(4,4D)$ and

$$
 4B^{2h+2}<Y-1,
$$

then $n$ is a record. The exponent depends only on the number omitted. It is independent of how many primes a prospective competitor may change.

**Proof for several omissions.** By [the moment-preserving lift](NearRecord.lean), there is a squarefree record $u\ge n$ with the same number of prime divisors and the same sums of their powers through degree $2h+1$. The [conversion from centered moments](RecordHistogram.lean) is exact. Consider

$$
 F(Z)=(v+1-Z)\prod_{p\in H}(Z-p)^2 .
$$

It is strictly positive on every prime of $n$ and nonpositive on every other prime. Its sums over the two supports agree. Cancelling common primes, the left side is strictly positive if any prime of $n$ is absent from $u$, while the right side is nonpositive. Thus the supports coincide by cardinality, so $n=u$. For one omission take $Y=v-1$ and $B=4(v-p)$. The changed primes are $p$ and $v$, and $4B^4=1024D^4$.

The full proofs of the simultaneous and fourth-power tests are [Holes.many_holes and Holes.one_hole](Holes.lean). They use no asymptotic or numerical input. [Local counting and rigidity](RecordLocalScale.md) gives a separate condition for a whole interval.

## A square window for one omission

**[Full Lean proof](SquareWindow.lean).** Write $Y=v-1$, $P=P(Y)$ and $n=P(v)/p$. Suppose $u>n$ with $\varphi(u)\le\varphi(n)$. Then

$$
\frac nP=\frac vp,\qquad
\frac{\varphi(n)}{\varphi(P)}=\frac{v-1}{p-1}=1+\frac BY,\qquad
B=D+\frac{D^2}{p-1}<D+2\le Y-2.
$$

The inequality $v<2p$ gives $(\varphi(n)/n)(Y-1)/Y<\varphi(P)/P$. The [competitor lemma](RecordLift.lean) now proves that $u$ is squarefree with $\pi(Y)$ prime factors, and the cost $C$ of the symmetric difference with $P$ is at most $B$. The prime $2$ cannot be missing because this would cost $Y-2$. Thus $C$ is a sum of added odd primes minus the same number of removed odd primes. It is even, as is $D$, so $C\le D$.

For each added prime $a$ take the factor $v/a$ and for each removed prime $b$ take $b/v$. All lie in $(0,1]$ and their product is $P/u$. The inequality $1-\prod g_i\le\sum(1-g_i)$ gives

$$
1-\frac Pu\le\sum_a\frac{a-v}{v}+\sum_b\frac{v-b}{v}=\frac Cv\le\frac Dv.
$$

The sum of displacements is unchanged on moving the center from $Y$ to $v$, since the two counts agree. This forces $u\le Pv/p=n$, a contradiction.

**Third window.** If $v=p_3$ is the third prime after $p$ and a pair $q,r$ violated [the original window](ThirdWindow.md), then $P(p)qr>n$ with totient at most $\varphi(n)$. Thus this square criterion suffices for $E(3)$ as well. By the same telescoping argument as in that note, for any fixed $j$ the number of starts $p\le X$ missed by the criterion with $v=p_j$ is $O(j\sqrt X)$. On $(Z,2Z]$ the sum of gaps clipped at $2Z+\lfloor\sqrt Z\rfloor$ is at most $j(2Z+\lfloor\sqrt Z\rfloor)$, and each missed gap contributes at least $\lfloor\sqrt Z\rfloor$ for $Z\ge 5$. These consequences are paper arguments.

[Exact checks](verify_square.py) count 5,459,732 certified pairs with $5\le p\le10^6$ (allowing $v$ beyond the endpoint), up to 118 indices from one start. For $p\ge11$ the criterion covers 78,461 of 78,494 third windows, compared with 34,825 for the cubic test. The remaining 33 are outside this sufficient condition. The separate [direct check](verify_third.py) found no exceptions in this finite range.
