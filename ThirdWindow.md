# Infinitely many starting primes in the third window

*27 December 2026. The infinitude theorem and the finite exceptional-set estimate are proved in Lean. The dyadic summation and observations on the other questions are included on paper.*

[Original definition, p. 3](https://arxiv.org/pdf/1907.09923#page=3) · [Question 7, p. 20](https://arxiv.org/pdf/1907.09923#page=20) · [Lean file](ThirdWindow.lean) · [Independent endpoint checks](verify_third.py)

## 1. Statement

Let $p,p_1,p_2,p_3$ be consecutive primes in increasing order and put $P(t)=\prod_{\ell\le t}\ell$ over primes. In the notation of Das, Eyyunni and Patil, $p\in E(3)$ if there are no primes $p<q<r$ satisfying

$$
 \frac{p_1p_2p_3}{pq}<r\le
 1+\frac{(p_1-1)(p_2-1)(p_3-1)}{(p-1)(q-1)}. \tag{1}
$$

Write $Y_3=\{P(p_3)/p\mid p\ge11,\ p\in E(3)\}$. **The set $Y_3$ is infinite.** This answers the second part of Question 7 of [*Combinatorial properties of sparsely totient numbers*](https://mathjournals.org/jrms/2020-035-001/2020-035-001-001.html). The link from this particular family to sparsely totient integers is the authors' Theorem 1.8. The proof of infinitude here is independent of that link.

More quantitatively, if $H\ge1$ is integral, $10H^3+1<p$ and $p_3-p\le H$, then $p\in E(3)$. For integers $X,H\ge1$,

$$
 H\ \#\{10H^3+1<p\le X\mid p\text{ prime},\ p\notin E(3)\}\le 3(X+H). \tag{2}
$$

Consequently at most $O(X^{2/3})$ primes through $X$ fail this test. In particular almost every starting prime works. This conclusion does not use a bounded-gap theorem.

## 2. Comparing before and after a unit shift

Put $a=p_1-p,\ b=p_2-p,\ c=p_3-p,\ u=q-p,\ v=r-p$. Define

$$
 A=a+b+c,\quad B=ab+bc+ca,\quad C=abc,\qquad U=u+v,\quad V=uv.
$$

The difference between the competing cubic products at a base $t$ is

$$
 t(t+u)(t+v)-(t+a)(t+b)(t+c)
 =(U-A)t^2+(V-B)t-C.
$$

Condition (1) requires this expression to be positive at $p$ and nonpositive at $p-1$. Take $a,b,c\le H$ and $10H^3<p-1$. We have $B+C<p-1$.

* If $U<A$, then $u,v\le3H$ and $V\le9H^2<p$. The expression at $p$ is negative.
* If $U>A$, the leading term at $p-1$ is at least $(p-1)^2$, strictly more than $B(p-1)+C$.
* If $U=A$, positivity at $p$ forces $V-B\ge1$. At $p-1$ the expression is at least $p-1-C>0$.

Thus (1) is impossible. This argument even allows arbitrary integers $q,r>p$. The closed upper endpoint in the question is important. The proof gives strict separation there.

## 3. Producing infinitely many clusters

Let $p_i$ now denote the prime of zero-based index $i$. For any fixed positive integer $C$ and any index cutoff $L$, one can find $i>L$ and an integer $H\ge1$ with

$$
 CH^3+1<p_i,\qquad p_{i+3}\le p_i+H. \tag{3}
$$

Otherwise fix a sufficiently large $H$ and start at $i_0=(C+3)H^3>L$. Since $p_i\ge i$, all steps of three from here have an increase greater than $H$. After $H^3$ steps, $p_{(C+6)H^3}>H^4$. Thus at most $(C+6)H^3$ primes are at most $H^4$, and

$$
 \log P(H^4)\le4(C+6)H^3\log H.
$$

This contradicts the elementary lower bound $\log P(t)\gg t$ for large $t$. In Lean, [CountingBound.range](CountingBound.lean) provides the precise form $t+1\le a\log x+b$ when $P(t)\le x$ and $x\ge3$. We take $H=K^2$ with $K$ sufficiently large and use $\log K\le K$.

Applying (3) with $C=10$ gives unbounded starting primes in $E(3)$. The prime $p_{i+3}$ still divides $P(p_{i+3})/p_i$, so the values in $Y_3$ are unbounded. This proves infinitude even without checking injectivity.

## 4. Counting the exceptions

For (2), clip the primes by setting $f(i)=\min(p_i,X+H)$. Every exceptional $p_i$ under consideration satisfies $f(i+3)-f(i)\ge H$, including when the next three primes run past $X$. Sum these nonnegative differences over $0\le i\le X$. The sum is at most $3(X+H)$ by telescoping.

In a dyadic range $(Z,2Z]$ take $H=\lfloor(Z/20)^{1/3}\rfloor$. The bound in (2) is $O(Z^{2/3})$. Summing the geometric series proves the claimed estimate. The elementary Chebyshev lower bound gives $\gg X/\log X$ primes through $X$.

For comparison, if $p_2-p\le H$, the fractional part in Question 6 is $\{(p_1-p)(p_2-p)/p\}$. For every fixed $\eta>0$, at most $O_\eta(\sqrt X)$ primes through $X$ have fractional part at least $\eta$. Use the same telescoping argument with step two and $H$ a sufficiently small constant times $\sqrt{\eta Z}$ on a dyadic interval. In fact, if $(p_1-p)(p_2-p)<p-1$, the interval defining $E(2)$ has no integer. Its endpoints are the integer $p+(p_1-p)+(p_2-p)$ plus the same product divided by $p$ and $p-1$, respectively. This gives $O(\sqrt X)$ possible exceptions for $E(2)$. These are exceptional-set estimates. They leave open both the all-primes assertion in the first part of Question 7 and the ordinary limit in Question 6.

## 5. Checks

`ThirdWindow.third` retains the two real endpoints. `clusters`, `question_seven_second` and `exception_bound` prove (3), infinitude and (2). See the [axiom report](check.log). The imported analytic input for (3) is the elementary Chebyshev estimate in Mathlib. No external prime table enters Lean.

The [finite check](verify_third.py) tested all 78,494 starting primes from 11 through one million. For each $q$ in (1), it uses the exact floor of each bound and stops once $(p-1)(q-1)^2\ge(p_1-1)(p_2-1)(p_3-1)$. It found zero failures of either $E(2)$ or $E(3)$, with 34,825 starts covered already by the sufficient cubic bound. The numerical range gives no guarantee beyond its endpoint.
