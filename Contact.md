# Simultaneous local conditions on Goldbach summands

Let $N$ be even, $L=\log N$ and

$$
 S_N=\{1\le x<N\colon x,\ N-x\text{ prime}\},\qquad M=|S_N|.
$$

We count both orientations and include a possible midpoint just once. All primes below are positive. This note gives a joint version of several local questions for almost all targets, as well as some exact statements for each target. The input on the distribution of primes is a published binary mean theorem. The exceptional set can contain arbitrarily large even integers.

## 1. Results

Set $z=L^6$. Define $T_N$ to consist of the $x\in S_N$ meeting **all** the following conditions.

1. $N/3\le x\le 2N/3$ and $x\equiv3\pmod4$.
2. For every prime $p\ge3$, $p^2$ divides neither $x-1$ nor $N-x-1$.
3. For every prime $p\ge5$, $p^2\nmid x(N-x)-1$.
4. For every prime $7\le p\le z$,
   $p\nmid (x-1)(x+1)(N-x-1)(N-x+1)$.
5. $\gcd(x-1,N)\mid30$.

For a positive modulus $q$ write

$$
 \Omega_N(q)=\{a\bmod q\colon \gcd(a(N-a),q)=1\},\qquad
 D_N(q)=|\Omega_N(q)|=q\prod_{p\mid q}(1-\nu_N(p)/p),
$$

where $\nu_N(p)=1$ if $p\mid N$ and 2 otherwise. This is positive for even $N$. For each odd prime $p\le z$ let $t_p$ be the fraction of $\Omega_N(p^2)$ satisfying conditions 2–4 at that prime, using the indicated lower cutoffs 3, 5 and 7 respectively.

**Theorem.** Fix $A>0$, $0<\eta<1$, $B,J>0$. For sufficiently large $X$, on all but $O_{A,\eta,B,J}(X/(\log X)^A)$ even integers $N\in[X,2X]$ we have $M\gg N/L^2$ and all the following conclusions simultaneously.

* With $P_N=\prod_{3\le p\le z} t_p$ over primes,
  $$
      \left|\frac{|T_N|}{(M/6)P_N}-1\right|\le\eta,\qquad
      P_N\gg(\log L)^{-4}.
      \tag{1}
  $$
  Thus the [squarefree neighbours](https://www.goldbach.tech/?lang=en&lemma=L-goldbach-alpoge-research-contact-squarefree-twins), [odd product](https://www.goldbach.tech/?lang=en&lemma=L-goldbach-alpoge-research-contact-odd-product) and [four neighbours](https://www.goldbach.tech/?lang=en&lemma=L-goldbach-alpoge-research-contact-sieve-tuple) tests hold on the very same set of $\gg_\eta M/(\log L)^4$ summands. This is larger than $N/L^3$ for large $N$, and the fourth condition goes up to $L^6$.
* The proportion of $S_N$ failing
  $$
    N^2\le L\operatorname{lcm}(x-1,N-x+1)
    \tag{2}
  $$
  is $O_\eta(L^{-1+\eta})$. This proves the [neighbour lcm bound](https://www.goldbach.tech/?lang=en&lemma=L-goldbach-alpoge-research-contact-neighbour-lcm) on these targets. Every member of $T_N$ satisfies (2) for $L\ge360$ by an elementary argument.
* In the [valuation law](https://www.goldbach.tech/?lang=en&lemma=L-goldbach-alpoge-research-contact-valuation-law) and [branch-square law](https://www.goldbach.tech/?lang=en&lemma=L-goldbach-alpoge-research-contact-branch-square) the relative errors are $O_{B,J}(L^{-J})$, uniformly over $p^k\le L^B$ and $p\le L^B$ respectively, subject to their original divisibility hypotheses. The [valuation covariance](https://www.goldbach.tech/?lang=en&lemma=L-goldbach-alpoge-research-contact-valuation-covariance) divided by $M^2$ is $O_J(L^{-J})$.
* For the [mixed conditions](https://www.goldbach.tech/?lang=en&lemma=L-goldbach-alpoge-research-contact-mixed) with $uv\le L^B$ and the prescribed coprimalities, the number of witnesses equals
  $$
     \frac{M}{D_N(uv)}\big(1+O_{B,J}(L^{-J})\big).
  $$
  This last range is shorter than the requested $(uv)^4\le N$.

The first seven questions above therefore hold with their original numerical thresholds on a common set of density one. For estimates with a requested tolerance, take the threshold for $X$ sufficiently large for that tolerance. In the valuation law, when $p^k=2,3,4$ the error is **zero for every** $N\ge8$ divisible by $p^k$, with no exceptional set. This finite assertion is proved in [Contact.lean](Contact.lean).

## 2. A simultaneous local law with a position interval

Write $\mu_N(I)=M^{-1}\#\{x\in S_N:x/N\in I\}$ for an interval $I\subset[0,1]$. For any fixed $D,F,A>0$, outside $O_{A,D,F}(X/(\log X)^A)$ even targets in $[X,2X]$, we have uniformly for $q\le L^D$, any subset $E$ of the residue classes modulo $q$ and any such interval $I$,

$$
 \frac1M\#\{x\in S_N:x/N\in I,\ x\bmod q\in E\}
 =\mu_N(I)\frac{|E\cap\Omega_N(q)|}{D_N(q)}+O_{D,F}(L^{-F}).
 \tag{3}
$$

On these targets $M\gg N/L^2$, $\mu_N(I)\ll |I|+L^{-F}$ and $\mu_N([1/3,2/3])=1/3+O(1/L)$. The freedom to take arbitrary sets $E$ will allow joint tests of small-prime conditions.

We use Karin Halupczok, [*Goldbach's problem with primes in arithmetic progressions and in short intervals*](https://doi.org/10.5802/jtnb.839), Theorem 2.2, (2.4), with the singular series (1.1)–(1.2). The [author's preprint, p. 9, Theorem 4](https://arxiv.org/pdf/1212.4406#page=9) states the binary estimate, and [p. 4, (1)–(2)](https://arxiv.org/pdf/1212.4406#page=4) gives its local factor. Put

$$
 \mathfrak S(N)=2\prod_{p>2}(1-1/(p-1)^2)
                  \prod_{p\mid N,\ p>2}\frac{p-1}{p-2}.
$$

The first product is at least $1/2$ by comparison with the telescoping product over all integers starting at 3. For an admissible class $a\in\Omega_N(q)$ the restricted singular series equals $\mathfrak S(N)/D_N(q)$, since each prime power $p^e\Vert q$ contributes $1/(p^{e-1}(p-\nu_N(p)))$ to the ratio.

For clarity we derive (3). Write $L_X=\log X$, take fixed $K>F+2D+20$, and set $Y=\lfloor X/L_X^K\rfloor$. For $U\asymp X$, $Y\le V\le 2U-Y$, $J_V=(V,V+Y]$ and an integer $a$, the cited estimate gives

$$
 \sum_{q\le (2L_X)^D}\ \sum_{U<k\le U+Y}
 \left|W_{2k}(J_V;q,a)-Y\mathfrak S(2k;q,a)\right|
 \ll_R Y^2 L_X^{-R},
 \tag{4}
$$

where $W_N$ sums $\log x\log(N-x)$ over $x\in S_N\cap J_V$ with $x\equiv a\bmod q$. We need only admissible summands of this nonnegative outer sum. For every fixed $R$ the ranges follow from $Y\gg U^{2/3+1/12}$ and $(2L_X)^D\ll YV^{-1/2}L_X^{-B(R)}$. In particular all parameters below are fixed before taking $X$ large.

Cover $X/2\le k\le X$ by $O(L_X^K)$ consecutive half-open intervals of length $Y$ starting just below $X/2$. For each such interval use the cells $V=jY$, $j\ge1$, $V+Y\le2U$. At each target these cover $(0,N)$ apart from edges of total length $O(Y)$. Apply (4) for every integer $0\le a\le (2L_X)^D$. For one interval, one cell and one $a$, the number of $k$ with any admissible error exceeding $Y L_X^{-K}$ is $O_R(Y L_X^{K-R})$. Summing over choices gives $O_R(X L_X^{2K+D-R})$ exceptions. Choose $R>A+2K+D+5$.

On the retained targets the measure
$$
 \nu_{q,a}=(N\mathfrak S(N))^{-1}
 \sum_{x\in S_N,\ x\equiv a\bmod q}\log x\log(N-x)\,\delta_{x/N}
$$
has interval masses $|I|/D_N(q)+O_K(L^{2-K})$. The complete cells use (4), and two partial cells and the edges cost $O_K(L^{2-K})$ by the trivial pointwise weight bound $L^2$. Remove the weights on $D_L=[L^{-K},1-L^{-K}]$ by multiplying by
$$
 w(u)=\frac{\mathbf1_{D_L}(u)}
 {(1+\log u/L)(1+\log(1-u)/L)},
$$
set to zero off this interval. Its supremum and total variation are bounded for large $X$, by monotonicity of its two factors on $D_L$. Integration by parts and the trivial count of omitted lattice points yield

$$
 \frac{L^2}{N\mathfrak S(N)}
 \#\{x\in S_N:x/N\in I,\ x\equiv a\bmod q\}
 =\frac{\int_I w}{D_N(q)}+O_K(L^{2-K})
$$

for every admissible class. The same formula at $q=1$ gives $M\gg N/L^2$ and the claimed bounds for $\mu_N$, since $\int_0^1 w=1+O_K(1/L)$ and $\int_{1/3}^{2/3}w=1/3+O(1/L)$. For the first integral, on $D_L$ use $|w-1|\ll(-\log u-\log(1-u))/L$ and integrate. Inadmissible classes together account for at most $2\omega(q)$ sample points, since one prime endpoint must divide $q$. Subtract the formula for $q=1$ divided by $D_N(q)$ and sum the resulting errors over at most $L^D$ classes. This proves (3).

## 3. Exact congruences and the elementary applications

If $q=p^k\mid N$, the two requirements $q\mid x-1$ and $q\mid N-x+1$ reduce to the first. Class 1 is admissible and $D_N(q)=(p-1)p^{k-1}$. Apply (3) with $F>J+B+2$. For $N\equiv2\bmod p^2$, the identity
$$
 x(N-2)=x(N-x)-1+(x-1)^2
$$
gives $p^2\mid x(N-x)-1$ if and only if $p\mid x-1$. For $p\ge5$, class 1 is admissible and $D_N(p)=p-2$, so (3) proves the second assertion.

When $p^k=2,3,4$ divides $N\ge8$, no prime pair can have an endpoint divisible by $p$. If it did, both endpoints would equal $p$, contradicting $N>2p$. Thus modulo 2 every endpoint is 1. Modulo 3 or 4 every endpoint is $1$ or $-1$, and reflection $x\mapsto N-x$ interchanges those classes. This proof includes empty samples. Theorems **valuation**, **branch** and **small_valuation** of [Contact.lean](Contact.lean) give these finite statements.

For the covariance use (3) at moduli $8,9,72$. Under the uniform measure on $\Omega_N(72)$ the events $8\mid x-1$ and $9\mid N-x-1$ are independent by the Chinese remainder theorem. Their observed probabilities and joint probability differ from the local model by $O_J(L^{-J})$, proving the covariance estimate even if a class is inadmissible. For the mixed conditions the congruences $x\equiv1\bmod u$ and $x\equiv N+1\bmod v$ specify one class modulo $uv$. The hypotheses $(u,v)=(N-1,u)=(N+1,v)=1$ make it admissible. Again take $F>J+B+2$ in (3).

## 4. The small-prime sieve

Let $f_p=1-t_p$. The local obstructions in conditions 2–4 have small total probability. Condition 2 removes at most two classes modulo $p^2$. For odd $p$, condition 3 is tested using
$$
 (2x-N)^2\equiv N^2-4\pmod{p^2}.
$$
There are at most two solutions unless $p^2\mid N^2-4$, in which case all solutions have $2x\equiv N\bmod p$. In fact a nonzero square modulo $p$ has at most two roots and a root with nonzero derivative lifts uniquely, by expanding $(a+pt)^2$. A square divisible by $p$ is divisible by $p^2$.

For $p\ge7$ the first two square divisibilities in condition 2 already imply a divisibility prohibited in condition 4. In the exceptional case $p^2\mid N^2-4$, the product obstruction forces $x\equiv\pm1\bmod p$, also already prohibited. Hence
$$
 f_3\le2/3,\qquad f_5\le 2/15+1/3,\qquad
 f_p\le\frac4{p-2}+\frac2{p(p-2)}\quad(p\ge7).
 \tag{5}
$$
These bounds give $f_p\le 6/7$ and $f_p\le4/p+O(p^{-2})$.

We record elementary estimates for the products. For $u\ge2$,
$\sum_{p\le u}(\log p)/p\le2\log u$ by bounding $\sum_{p\le u}\lfloor u/p\rfloor\log p$ by $\log(\lfloor u\rfloor!)$. Thus $\sum_{\sqrt u<p\le u}1/p\le4$. Also
$\sum_{p\le u}1/p\le\log\log u+O(1)$ by comparing with $\sum_{p\le u}p^{-1-1/\log u}$, at cost at most 2. The latter sum is bounded by the logarithm of the finite Euler product at $s=1+1/\log u$, hence by $\log(1+\log u)$ by the integral test. It follows from (5) that $P_N\gg(\log z)^{-4}\gg(\log L)^{-4}$.

We give the finite sieve argument to make the uniformity in the number of primes explicit. Put $u_j=z^{2^{-j}}$ and group the odd primes up to $z$ into $\mathcal P_j=(\sqrt{u_j},u_j]$ for $j=0,1,\ldots$, stopping when $u_j<3$. In a model uniform on admissible residues at each prime power, all these primes are independent by the Chinese remainder theorem. Let $n_j$ count failed local tests in group $j$, counting each prime at most once. By (5) and the bounds just proved,
$$
 \sum_{p\in\mathcal P_j} f_p\le C,\qquad
 t_j^*=\mathbb P(n_j=0)=\prod_{p\in\mathcal P_j}(1-f_p)\ge c_0>0
$$
for absolute $C,c_0$. For an integer $k_j=K_0+j$ with $K_0$ fixed, put
$$
 U_j=\sum_{i=0}^{2k_j}(-1)^i\binom{n_j}{i},\qquad
 V_j=U_j-\binom{n_j}{2k_j+1}.
$$
Then $V_j\le\mathbf1_{n_j=0}\le U_j$, by the alternating binomial identity. The expected width is at most $C^{2k_j+1}/(2k_j+1)!$, by expanding into choices of distinct failed primes and using independence.

For any tolerance $\xi>0$ take $K_0$ large enough that the sum over $j$ of these widths divided by $c_0$ is at most $\xi$. The indicator of no failures lies between
$$
 \prod_j U_j-\sum_j (U_j-V_j)\prod_{i\ne j}U_i
 \quad\text{and}\quad \prod_j U_j.
 \tag{6}
$$
The lower bound follows by replacing factors one at a time, using $0\le\mathbf1_{n_j=0}\le U_j$ on every unchanged or already replaced factor. In the model, the upper expectation is between $P_N$ and $e^\xi P_N$, by independence and $1+t\le e^t$. The lower expectation is at least $(1-\xi)P_N$, since the ratio of each expected width to the corresponding expected upper bound is at most its ratio to $t_j^*$.

Apply (6) now to the actual sample, multiplying both expressions by the indicators of the central third and $x\equiv3\bmod4$. Every expanded term is a condition on residue classes modulo $4d^2$ for a squarefree product $d$ of odd primes. Indeed $\binom{n_j}{i}$ selects $i$ failed primes from group $j$. The degree in that group is at most $2(K_0+j)+1$, so
$$
 d\le z^{C_0},\qquad C_0=\sum_{j\ge0}(2K_0+2j+1)2^{-j}<\infty .
$$
Each prime subset occurs at most once in the upper expression. In the correction sum it has exactly one group at its odd degree limit, so occurs at most once there too. There are at most $2z^{C_0}$ terms including the empty product, each with coefficient of absolute value at most one in each expansion. Formula (3) with $D>12C_0+2$, $F>6C_0+10$ therefore replaces the sample averages by the model expectations times $\mu_N([1/3,2/3])/2$, at total cost $O(L^{-10})$. The factor $1/2$ is the exact fraction of the two admissible classes modulo 4. All the moduli used here are polylogarithmic, even though the unrestricted product of all the primes need not be.

Taking $\xi$ small in terms of $\eta$ proves (1) for the tests up to $z$ and before imposing condition 5, with room for a relative error tending to zero. Section 5 bounds the omitted part uniformly in $N$.

## 5. A uniform large-square bound

For **each** integer $N\ge 12$ and $2\le Z\le N^{2/3}$ the number of integers $1\le x<N$ with $p^2\mid x(N-x)-1$ for some odd prime $p>Z$ is
$$
 \ll_\epsilon N(1+\log N)/Z+N^{2/3+\epsilon}
 \qquad(\epsilon>0).
 \tag{7}
$$
No distribution hypothesis and no primality of $x$ or $N-x$ is needed.

For $Z<p\le N^{2/3}$ outside $p^2\mid N^2-4$, the root bound from Section 4 gives at most $2(N/p^2+1)$ integers per prime. In the exceptional case a single class modulo $p$ suffices, giving at most $N/p+1$ integers. There are $O(\log N)$ exceptional primes. This gives the first part of (7).

For $p>N^{2/3}$ write $x(N-x)-1=mp^2$. Then $1\le m\le N^{2/3}$ and
$$
 (2x-N)^2+m(2p)^2=N^2-4.
$$
Write $m=at^2$ with $a$ squarefree. For each $m$ it suffices to bound the number of representations
$$
 X_1^2+aY_1^2=n,\qquad n=N^2-4,\quad X_1\ge0,\quad Y_1>0,
$$
since we take $X_1=|2x-N|$, $Y_1=2tp$ and each solution gives at most two $x$.

Divide by $g^2$, where $g=\gcd(X_1,Y_1)$, leaving $u^2+av^2=n'=n/g^2$ with $(u,v)=1$. Then $v$ is invertible modulo $n'$. The resulting root $uv^{-1}$ of $r^2\equiv-a\bmod n'$ determines the primitive representation uniquely. Indeed if $(u',v')$ has the same root, then $n'\mid uv'-u'v$, whereas
$$
 (uu'+avv')^2+a(uv'-u'v)^2=(n')^2
$$
has a strictly positive first term. Thus the determinant vanishes, and the signs and equal norms give equality. [Contact.lean](Contact.lean) formalizes the identity leading to the representation and this uniqueness argument as **quadratic_form** and **same_root**.

There are at most $2^{\omega(n')+1}$ roots. For odd primes away from $a$ this follows by unique lifting of each of at most two roots. A prime dividing squarefree $a$ gives one root at the first level and none higher. At a power $2^e$ away from $a$ there are at most four roots: for odd roots $r,s$, $2^e\mid(r-s)(r+s)$ and at least one factor has exactly one factor of 2, so $s\equiv\pm r\bmod 2^{e-1}$ for $e\ge2$. The case $n'=1$ has one class. Summing over $g^2\mid n$ gives at most $2\tau(n)^2$ representations. For each $\delta>0$ we have $\tau(n)\ll_\delta n^\delta$ since $e+1\le p^{\delta e}$ for all $e\ge0$ once $p^\delta\ge2$, with a bounded extra factor for each smaller prime. This proves (7).

Return to the central third, where $x-1,N-x-1>0$ for large $N$. The unsieved squares in condition 2 cost $O(N/z+\sqrt N)$ by summing $2(N/p^2+1)$ over $z<p\le\sqrt N$. Condition 3 costs $O(NL/z+N^{3/4})$ by (7). For condition 5, remove all $x$ with $x\equiv1\bmod p$ for any $p\mid N$ larger than $z$. This costs $O(NL/z+L)$. Condition 4 now excludes every remaining common prime at least 7. Conditions 1 and 2 allow at most the first powers of $2,3,5$ in the common divisor, so it divides 30.

With $z=L^6$, the combined loss is $o(M/(\log L)^4)$ on the retained targets. Since $P_N\gg(\log L)^{-4}$, it can be absorbed into the tolerance in (1). Finally, $\gcd(x-1,N-x+1)=\gcd(x-1,N)$ and on the central third $x-1\ge N/4$, $N-x+1\ge N/3$ for $N\ge12$. Thus the least common multiple is at least $N^2/360$ for the sifted points, as in **Contact.neighbour**.

## 6. The least common multiple for almost every summand

For $0<\beta<1$ put
$$
 H_\beta(N)=\sum_{d\mid N}\frac{d^\beta}{\varphi(d)}.
$$
For every fixed positive integer $j$,
$$
 \sum_{N\le 2X}H_\beta(N)^j\ll_{\beta,j}X.
$$
Indeed $H_\beta$ is multiplicative and the factor at $p^e$ is at most $1+C_\beta p^{\beta-1}$ by summing a geometric series. Its $j$-th power is at most $1+C_{\beta,j}p^{\beta-1}$. Expand the product over $p\mid N$, sum over $N$ using $\#\{N\le2X:d\mid N\}\le 2X/d$ for the resulting squarefree $d$, and bound by $2X\prod_p(1+C_{\beta,j}p^{\beta-2})$. This converges. Set $\beta=1-\eta/2$. By taking $j$ sufficiently large in terms of $A,\eta$, we have $H_\beta(N)\le L^{\eta/2}$ outside $O_{A,\eta}(X/(\log X)^A)$ targets.

For each remaining $N$, let $d_x=\gcd(x-1,N)$. As in Section 5, the summands with a prime divisor of $d_x$ above $z$ have relative frequency $O(L^3/z)=O(L^{-3})$. If $d_x>L$ and all its prime factors are at most $z$, a product of successive prime factors, with multiplicity, gives a divisor $d\mid d_x$ in $(L,Lz]$. For $d\mid N$ the condition $d\mid x-1$ has frequency $1/\varphi(d)+O(L^{-F})$ by (3). Such large common divisors therefore cost at most
$$
 L^{-\beta} H_\beta(N)+O(Lz L^{-F}).
$$

For $d_x=d\le L$, failure of (2) implies $w(1-w)<d/L$ with $w=(x-1)/N$. Since $w(1-w)\ge\min(w,1-w)/2$, the normalized position $x/N$ lies in two end intervals of total length $O(d/L+1/N)$. Use (3) with these intervals and $x\equiv1\bmod d$ for each divisor $d\mid N$, $d\le L$. Since $d/L\le(d/L)^\beta$, the extra frequency is at most
$$
 O\left(L^{-\beta}H_\beta(N)+L^{1-F}\right).
$$
Taking $F>12$ and $D>8$ proves the claimed $O_\eta(L^{-1+\eta})$ bound. Only finitely many choices of constants in (3) were needed for fixed $A,\eta,B,J$, so all conclusions hold outside the stated common exceptional set.

## 7. Verification and limitations

The [finite arithmetic file](Contact.lean) and [grouped sieve file](ContactSieve.lean) use Mathlib. **ContactSieve.envelope**, **width** and **clean_lower** establish the truncated binomial bounds and the pointwise lower expression in (6). **ContactSieve.model_lower** and **transferred** give a finite version with loss at most $1/4$ in the model and a separate error in the sample. The mean estimate (4), its applications, the large-square counting bound beyond its arithmetic identities, and the asymptotic error estimates are paper arguments. No formal proof of the full all-even questions is claimed.

The [independent script](verify_contact.py) needs Python 3.10 or newer and its standard library. It checks the three exact small-modulus laws on even targets from 8 through 2000, over one million branch entries including composite bases, local bad proportions over all target classes at the odd primes through 31, all even target classes modulo 72 for the model covariance, 80,000 quadratic representation keys and 2,187 grouped binomial bounds.

An exact finite witness with both orientations in $T_N$ is
$$
 4\,800\,022\,486 = 2\,400\,021\,083 + 2\,400\,001\,403.
$$
Each endpoint has the form $12t-1$ with $t$ and $6t-1$ prime and larger than $23^6$. The product of the endpoints minus one equals $2^3 3^3\cdot67\cdot977\cdot172279\cdot2364673$. The script verifies these facts, primality by trial division, $10<\log N<23$ by rational bounds and the lcm inequality at both endpoints. A single witness has no bearing on the size of the exceptional set.

Original text released under the [Apache License 2.0](https://www.apache.org/licenses/LICENSE-2.0).
