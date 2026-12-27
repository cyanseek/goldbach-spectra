# Counting sparsely totient integers by displacement of prime factors

*Research note, 27 December 2026. Theorem 1 has a complete Lean proof. The consequences in Section 4 are separate arguments. It has not been peer reviewed.*

## 1. A bound from a single comparison

Call $n$ **sparsely totient** if $\varphi(m)>\varphi(n)$ for every integer $m>n$, where $\varphi$ is Euler's totient. Let $F(x)$ count such $n\le x$. Write $P(y)$ for the product of the primes at most $y$. For a positive integer $n$, define

$$
 y=\max\{t\in\mathbb N:tP(t)\le n\},\quad Y=y+1,\quad P=P(y),
 \qquad Q=P\cdot(\lfloor n/P\rfloor+1).
$$

Let $A(x)$ count all positive integers $n\le x$ passing the single test $\varphi(n)<\varphi(Q)$. Every sparsely totient integer passes it, since $Q>n$.

**Theorem 1.** As $x\to\infty$,

$$
 \boxed{\displaystyle \log F(x)\le\log A(x)\ll
 \sqrt{\frac{\log x}{\log\log x}}.}
 \tag{1}
$$

This saves a factor $\sqrt{\log\log x}$ in the upper bound for $\log F(x)$ compared with [Masser and Shiu, Theorem 4, p. 408](https://msp.org/pjm/1986/121-2/pjm-v121-n2-p11-s.pdf#page=3). The estimate applies to the larger set defined by a single comparison. We do not claim a matching lower bound or priority over all subsequent literature.

[Lean theorem and full statement](SparseCount.lean) · [Axiom report](check.log) · [Matching lower bound for the larger set](SharpComparison.md)

The argument arose from [choosing a modulus for prime-pair recovery](SmoothModulus.md). A full family of Dirichlet characters has size $\varphi(q)$. A nearly minimizing family above a prescribed cutoff suggests a stringent test on the discrepancies between the prime divisors of a true minimizer and those of a primorial.

## 2. The arithmetic estimate

Let $S$ be the prime divisors of $n$ and $T$ the primes at most $y$. Write $M=T\setminus S$, $E=S\setminus T$, $d=|S|-|T|$ and $R=n/\operatorname{rad}(n)$, with $\operatorname{rad}(n)=\prod_{p\mid n}p$.

**Lemma 2.** If $\varphi(n)<\varphi(Q)$, then

$$
 d\in\{0,1\},\qquad R<Y^2,\qquad
 \sum_{p\in M}(Y-p)+\sum_{p\in E}\min(p-Y,Y)<6Y.
 \tag{2}
$$

Every missing prime $p$ satisfies $Y<3p$.

**Proof.** Maximality and the definition of $Q$ give

$$
 yP\le n<Y P(Y)\le Y^2P,\qquad n<Q\le n+P.
$$

Put $f(p)=1-1/p$, $r=1-1/Y$ and $\rho(m)=\varphi(m)/m$. Since $P\mid Q$,

$$
 \frac{\rho(n)}{\rho(P)}
 <\frac{Q}{n}\le1+\frac1y=r^{-1}.
 \tag{3}
$$

On $E$ we have $f(p)\ge r$, and on $M$ we have $f(p)\le r$. Cancel common factors to obtain $\rho(n)/\rho(P)\ge r^d$. As $0<r<1$, we have $d\ge0$. Comparing the primes themselves gives $\operatorname{rad}(n)/P\ge Y^d$, whence $d\le1$ and $R<Y^2$.

For a missed prime put $b_p=r/f(p)$, and for an extra prime put $b_p=f(p)/r$. All these factors are at least one. Thus

$$
 1+\sum_{p\in M\cup E}(b_p-1)
 \le\prod_{p\in M\cup E} b_p
 =r^{-d}\frac{\rho(n)}{\rho(P)}
 <r^{-2}.
 \tag{4}
$$

For $p\in M$, $b_p-1=(Y-p)/(Y(p-1))$. For $p\in E$, $b_p-1=(p-Y)/(yp)$. Multiplying these costs by $2yY$ dominates $Y-p$ in the first case and $\min(p-Y,Y)$ in the second, separating $p\le2Y$ and $p>2Y$. This proves (2), since $2yY(r^{-2}-1)=(4+2/y)Y\le6Y$. Finally $r/f(p)<r^{-2}$ on $M$, so $1-1/p>r^3\ge1-3/Y$. A prime greater than $y$ also satisfies $Y<3p$. This proves the lemma.

The result is fully finite. In [SparseTotient.lean](SparseTotient.lean) see `counts`, `repeated`, `penalty_lt`, `distance_bound`, `missing_bound` and `forced_divisor`. The final theorem implies that a sparsely totient $n\ge(3p-1)P(3p-1)$ is divisible by $p$. These estimates use only the one local comparison, including at small $n$.

## 3. Counting the permitted sets of primes

We use the elementary uniform bound

$$
 \#\{p\text{ prime in an interval of length }H\}\ll H/\log H,\qquad H\ge2.
 \tag{5}
$$

A proof is given in Section 5. We also use $y\ll\log n$ for $n\ge3$ by the elementary lower Chebyshev bound for $\log P(y)$.

Fix $Y$. First encode $R$, with fewer than $Y^2$ choices. Each prime $p>2Y$ in $S$ costs $Y$ in (2), so there are at most five. Each is at most $Y^3$. Indeed, after removing $p$ from $E$ we have $|E|-1\ge |M|-1$, and

$$
 \frac{\operatorname{rad}(n)}{P}
 =p\,\frac{\prod_{u\in E\setminus\{p\}}u}{\prod_{v\in M}v}\ge p/Y.
$$

The left side is less than $Y^2$. Thus the far primes take only polynomially many choices in $Y$.

It remains to specify the subset $B$ of primes $p\le2Y$ on which membership differs from $T$. The signs of all changes are determined by $p$ and $Y$. By (2), $\sum_{p\in B}|p-Y|<6Y$. For $H\ge2$ let $W(Y)$ be the number of such subsets, including equality in the cost constraint if desired. Summing the weights of *all* subsets gives

$$
 \log W(Y)\le\frac{6Y}{H}+
 \sum_{p\le2Y}\log(1+\exp(-|p-Y|/H))
 \le\frac{6Y}{H}+\sum_{p\le2Y}\exp(-|p-Y|/H).
$$

In the layer $jH\le |p-Y|<(j+1)H$, the weight is at most $e^{-j}$ and (5) bounds the number of primes by $O(H/\log H)$, uniformly in $j$. One can take $H$ integral and allow one endpoint per side. Summing the geometric series and choosing $H=\lceil\sqrt{Y\log Y}\rceil$ yields

$$
 \log W(Y)\ll \sqrt{Y/\log Y}.
 \tag{6}
$$

Together $Y,R$, the far primes and $B$ determine $n$ uniquely. There are $O(1+\log x)$ possible values of $Y$, the polynomial factors cost $O(\log\log x)$ in the logarithm, and $Y/\log Y$ increases for $Y\ge3$. This proves (1).

## 4. Consequences and related questions

**Extremal densities of admissible tuples.** Put $Q_*(k)=\max\{m\,\colon\, \varphi(m)<k\}$ for integers $k\ge2$. The distinct values for $2\le k\le K$ are exactly the sparsely totient numbers at most $Q_*(K)$. Indeed, each maximum is a strict future minimum of $\varphi$, and each such $m$ occurs at $k=\varphi(m)+1$. If $m<Q_*(K)$ is such a minimum then $\varphi(m)<\varphi(Q_*(K))<K$. Also $\varphi(m)^2\ge m/2$, by taking the product of $\varphi(p^a)^2/p^a=p^{a-2}(p-1)^2$ over prime powers exactly dividing $m$. Only $2^1$ contributes less than 1.

[Li and Ma, Theorem 1.1](https://arxiv.org/pdf/2612.31565#page=2) identifies the binary extremal density $\delta(2,k)$ with $1/Q_*(k)$. Consequently

$$
 \#\{\delta(2,k):2\le k\le K\}=F(Q_*(K))
 \le \exp\!\left(O\!\left(\sqrt{\frac{\log K}{\log\log K}}\right)\right).
$$

This counts distinct extremal values. It gives no improvement of a prime gap bound.

**The $j$th sparsely totient number.** For the increasing enumeration $n_j$, (1) gives $\log n_j\gg(\log j)^2\log\log j$ for large $j$. To see this, square the inequality at $x=n_j$ and use $n_j\ge j$. In particular $\sum_j n_j^{-\sigma}$ converges for every $\sigma>0$. The qualitative convergence and superpolynomial growth asked about in [Das, Eyyunni and Patil, Question 5](https://arxiv.org/pdf/1907.09923#page=19) already follow from the 1986 bound. For a uniform exponent $1+\epsilon$ one can handle the finitely many remaining indices using $n_j>j$.

**A finite threshold for a prescribed divisor.** Given a prime $p$, set $B=(3p-1)P(3p-1)$. If $N_1(k)=\max\{n\,\colon\, \varphi(n)\le k\}$ is missing $p$, Lemma 2 gives $N_1(k)<B$. Since $k<\varphi(N_1(k)+1)\le N_1(k)$, we need only check $k<B$. For all those $k$, $N_1(k)\le2k^2$. Thus a finite search suffices for the threshold in [Question 3 of the same paper](https://arxiv.org/pdf/1907.09923#page=19), using the paper's stated strict inequality in the threshold variable. Specifically, write $V=\varphi(\mathbb N_{\ge1})$ and use $k,m\in V$ as in the question. With the printed strict condition $k>m$ the threshold is

$$
 T(p)=\max\bigl(\{1\}\cup\{k\in V\mid k<B,\ p\nmid N_1(k)\}\bigr).
$$

A larger cutoff than the last exception is unnecessary for that strict convention. For example, $N_1(1)=2$ and the paper's Corollary 1.5 gives divisibility by 3 for $k\in V$ above 1. This yields $T(3)=1$ under the strict convention. The neighboring example $T(3)=2$ corresponds to the inclusive convention $k\ge m$. The formula here is finite and can be computationally expensive. For Question 4, [Masser and Shiu, Lemma 5](https://msp.org/pjm/1986/121-2/pjm-v121-n2-p11-s.pdf#page=13) already gives $R<p^2$ when $p$ is absent, hence $v_q(n)\le1+\lfloor \log_q(p^2-1)\rfloor$.

## 5. Elementary estimates used in the counting argument

For (5) consider an interval of $H$ consecutive integers, $H$ large, and let $D=\lfloor H^{1/8}\rfloor$. Set

$$
 Z=\sum_{k\le D}\frac{\mu(k)^2}{\varphi(k)},\qquad
 y_k=\frac{\mu(k)}{Z\varphi(k)},\qquad
 \lambda_d=d\sum_{\substack{k\le D\\d\mid k}}\mu(k/d)y_k.
$$

Here $\mu$ is the Möbius function. One has $\lambda_1=1$ and $\sum_{d\le D,\;k\mid d}\lambda_d/d=y_k$ for $1\le k\le D$ by inversion. Moreover $Z\ge\sum_{j\le D}1/j$. To see this, group the latter terms by $\operatorname{rad}(j)=k$ and extend each group to all positive integers with that radical. Its sum is $1/\varphi(k)$ by geometric series for squarefree $k$. The case $k=1$ contributes 1. Since only squarefree $k$ contribute to $y_k$, we also have $\sum|y_k|=1$ and $|\lambda_d|\le d$.

Every prime greater than $D$ in the interval contributes one to the sum of $(\sum_{d\mid n,\,d\le D}\lambda_d)^2$. Counting multiples of $\operatorname{lcm}(d,e)$ gives this sum as

$$
 H\sum_{d,e\le D}\frac{\lambda_d\lambda_e}{\operatorname{lcm}(d,e)}+O(D^4)
 = H\sum_{k\le D}\varphi(k)y_k^2+O(D^4)=H/Z+O(D^4).
$$

The middle equality uses $\gcd(d,e)=\sum_{k\mid d,\,k\mid e}\varphi(k)$. Adding at most $D$ primes proves (5). Bounded $H$ is absorbed in the constant.

For completeness, every prime exponent in $\binom{2m}{m}$ is at most $\lfloor\log_p(2m)\rfloor$ by the factorial formula. Thus
$\binom{2m}{m}\mid\operatorname{lcm}(1,\ldots,2m)$. Its logarithm is at least $2m\log 2-\log(2m+1)$ by the binomial sum. The difference between the logarithm of the least common multiple and $\log P(2m)$ is at most $\sqrt{2m}\log(2m)$, from primes at most $\sqrt{2m}$. This proves the lower Chebyshev bound used above, also for odd arguments by monotonicity.

## 6. The scope of the calculation

[The finite arithmetic proofs](SparseTotient.lean) use [the primorial comparison](SmoothModulus.lean). [RecordCodes.lean](RecordCodes.lean) uses a shorter encoding for Section 3. The code stores the primes at most $2Y$ via their changes from $T$ and encodes the entire remaining multiplier by one integer below $Y^7$. At most five remote primes are removed. Since $d\ge0$, the product of the retained primes is at least $P/Y^5$, giving this bound. [PrimeEntropy.lean](PrimeEntropy.lean) proves (6) from (5). [ShortSieve.lean](ShortSieve.lean) proves (5) with constant 20 by a variant of the argument in Section 5. [CountingBound.lean](CountingBound.lean) supplies the Chebyshev comparison and logarithmic estimates. [SparseCount.lean](SparseCount.lean) combines these proofs. The declaration `SparseCount.log_count` proves the simultaneous bound. `SparseCount.sparsely_totient` spells out the strict future minimum using only Euler's totient and the elementary sets and functions in the statement. Both quantify a single positive constant for all integers $X\ge3$. Section 4 and the [lower bound for the comparison class](SharpComparison.md) are paper proofs. [The checker](verify_sparse.py) uses independent integer arithmetic. It tests finite consequences and does not extrapolate a growth rate. The count in Theorem 1 depends on elementary prime arithmetic and a short-interval upper sieve. It has no BSD or Riemann-hypothesis assumption.

Run `python -B verify_sparse.py` with Python 3.10 or newer. The default calculation uses the first eight primes, whose product is $9\,699\,690$ with totient $1\,658\,880$. For any integer with at least eight distinct prime factors, the latter is a lower bound for its totient. For an integer with fewer such factors the ratio of those two numbers (totient divided by product) is a lower bound for the normalized totient. Thus sieving through $5\,847\,131$ eliminates uncertainty from larger competitors for all $n\le10^6$. The independent computation of the maxima $Q_*(k)$ for $2\le k\le172\,801$ gives exactly the same 150 records.

| $x$ | $F(x)$ | $A(x)$ |
| ---: | ---: | ---: |
| 10 | 2 | 2 |
| 100 | 9 | 11 |
| 1,000 | 24 | 35 |
| 10,000 | 49 | 69 |
| 100,000 | 92 | 143 |
| 1,000,000 | 150 | 278 |
