# Sharp limits for the prime factors of sparsely totient integers

*Research manuscript, 27 December 2026. The arguments include analytic steps on paper. The last section states the scope of Lean verification.*

An integer $n\ge1$ is sparsely totient if $\varphi(m)>\varphi(n)$ for every $m>n$. Write $P_j(n)$ for its $j$th largest **distinct** prime factor and $Q_j(n)$ for the $j$th smallest prime that does not divide it. All limits below are along such records.

**Theorem 1.** The set of subsequential limits of $P_1(n)/\log n$ is **the entire interval $[1,2]$**. For every fixed $j\ge2$ and $i\ge1$,

$$
 \frac{P_j(n)}{\log n}\longrightarrow1,\qquad
 \frac{Q_i(n)}{\log n}\longrightarrow1 .
$$

On the records with $n/\operatorname{rad}(n)=R$ for any fixed positive integer $R$, the first interval is $[1,1+1/R]$. When $R\to\infty$, the largest prime factor also has ratio tending to 1.

The lower endpoint information and a lower bound of 2 for the unrestricted limsup go back to [Masser and Shiu, Theorems 1–2, 1986](https://msp.org/pjm/1986/121-2/pjm-v121-n2-p11-s.pdf#page=3). Compare [Harman, Theorems 1–2, 1991](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/8341ACBD405B365A84BE7B807B32D360/S0017089500008417a.pdf/on-sparsely-totient-numbers.pdf#page=1) and the upper bound $P_1(n)\ll(\log n)^{37/20}$ of [Baker and Harman, 1996](https://www.numdam.org/item/AFST_1996_6_5_2_183_0.pdf#page=2).

[Finite cap and one-sided concentration](PrimeCap.lean) · [Logarithmic comparison](RecordCost.lean) · [Switches](PrimeSwitch.lean) · [Independent Fourier route to concentration](RecordCount.md)

## 1. A more general theorem

Fix integers $a,b,t\ge1$. Write $D$ for the product of the primes up to $b$, $\mathcal B$ for the positive integers coprime to $D$, and $p_0$ for the least prime greater than $b$. On $\mathcal B$ put

$$
 f(v)=1-b/v^t,\qquad \rho(n)=\prod_{p\mid n} f(p),\qquad G(n)=n^a\rho(n).
$$

A record means $n\in\mathcal B$ with $G(m)>G(n)$ for every $m\in\mathcal B$ greater than $n$. This includes Euler's totient, Schemmel's functions ($a=t=1$), and the Jordan totients ($a=t,\ b=1$). In this setting $Q_i$ skips primes at most $b$. For Schemmel's functions compare [Defant, Theorem 4](https://math.colgate.edu/~integers/p18/p18.pdf#page=12).

Put $P(u)=\prod_{b<p\le u}p$ over primes. Let

$$
 y=\max\{u\in\mathbb N\mid uP(u)\le n\},\quad
 Y=y+1,\quad P=P(y),\quad R=n/\operatorname{rad}(n),\quad
 R^+=\min\{k\in\mathcal B\mid k>R\}.
$$

**Theorem 2.** Theorem 1 holds with $[1,p_0]$ in place of $[1,2]$, and $[1,R^+/R]$ in place of $[1,1+1/R]$ for every fixed $R\in\mathcal B$. Quantitatively, put $H=Y^{21/40}(\log Y)^{2^{t+1}}$. Then

$$
 P_1(n)\le (R^+/R)Y+O(H),\qquad
 \sum_{p\in M}(Y-p)+\sum_{p\in E\setminus\{P_1(n)\}}(p-Y)\ll H, \tag{1}
$$

where $M$ consists of the primes of $P$ missing from $n$ and $E$ consists of primes dividing $n$ that are at least $Y$. The constants are independent of $R$. In particular, if $F_G(x)$ counts records up to $x$, then

$$
 \log F_G(x)\ll(\log x)^{21/80}(\log\log x)^{2^t}. \tag{2}
$$

The estimate (1) is centered at $Y$. Replacing $Y$ by $\log n$ in an error term of size $O(H)$ would require more information about primes.

## 2. A supply of comparison integers

Set $L=\log Y$, $h=32Y^{21/40}$ and $\varepsilon=C H/Y$, with $C$ sufficiently large depending only on $a,b,t$. Work throughout with $Y$ sufficiently large. By the [quantitative conclusion of Baker, Harman and Pintz, p. 562](https://www.cs.umd.edu/`gasarch/BLOGPAPERS/BakerHarmanPintz.pdf#page=31), each interval $[Y-h,Y)$ and $(Y,Y+h]$ contains $\gg h/L$ primes. Their result supplies this many primes in intervals starting at any sufficiently large real $u$ and of length $u^{21/40}$, up to an absolute constant in the count.

Apply the two-sided [finite-difference construction](CubeSwitch.md), with width $h$ and span parameter 1. For $t=1$ the construction uses one-prime and equal-sum two-prime exchanges. It gives integers $V$ obtained from $P$ by replacing $m=O(L^{2^{t+1}})$ distinct primes just below $Y$ by $m$ distinct primes just above it, all within distance $h$. There is a fixed real baseline $s_0>0$ such that, writing $S=\log(V/P)$, we have

$$
 0<S\le\varepsilon,\qquad
 \forall u\in[s_0,s_0+h/Y]\quad \exists V\quad u<S\le u+\Delta,
 \qquad Y^t\Delta=o(\varepsilon^2). \tag{3}
$$

Indeed $\Delta\ll_t L^{(t+1)(2^{t+1}+1)}/Y^{t+1}$ and $Y^{2(21/40)-1}=Y^{1/20}$ dominates any fixed log power. All primes added to $V$ are at most $Y+h$. The sign of the strict inequality is part of (3).

Since $d\log f(v)/d\log v=bt/(v^t-b)$, integration over each exchange gives

$$
 \frac{Y^t}{b}\log\frac{\rho(V)}{\rho(P)}
 \le t S(1+O(h/Y)). \tag{4}
$$

Multiplication by any allowed integer can only decrease $\rho$ weakly. For any $m'\in\mathcal B$ with $0<\xi=\log(m'/n)\le\Delta$, the definition of record gives

$$
 \log\frac{\rho(n)}{\rho(P)}<
 a\xi+\log\frac{\rho(m')}{\rho(P)}. \tag{5}
$$

Two useful constructions follow.

* Let $T=n/P$. Then $Y-1\le T<Y^2$, since $n<YP(Y)$. Take the largest $J\in\mathcal B$ not exceeding $Te^{-s_0}$. The gap to that real number is at most $D$, by considering integers congruent to 1 modulo $D$. Thus $u=\log(T/J)$ lies in $[s_0,s_0+O(D/Y)]$. Use (3) to get $m'=JV$ satisfying (5).
* Given an allowed $J$ with $z'=T/J\ge B_0=Y(1+10\varepsilon)$, choose a prime $z'e^{-s_0-h/Y}\le q\le z'e^{-s_0}$. The interval has length at least $(h/2Y)z'e^{-s_0}$, sufficient by the same prime bound, since $z'e^{-s_0}\ge Y$. Its lower endpoint exceeds $Y+h$. In particular $q$ is a new prime relative to $V$. Take $u=\log(z'/q)$ in (3). Then $m'=JqV$ satisfies (5), $q=z'e^{-(S-\xi)}\le z'$ and $\rho(m')\le f(q)\rho(V)$. This remains valid if $q\mid J$.

## 3. Locating the largest factor

Let $d=|E|-|M|$. Cancellation gives $\operatorname{rad}(n)/P\ge Y^d$, hence $d\le1$. For each changed prime put

$$
 a_p=\begin{cases}
 1-(p/Y)^t & p\in M,\\
 1-(Y/p)^t & p\in E,
 \end{cases}
 \qquad W=\sum_{p\in M\cup E}a_p,\qquad U=\prod_{p\in M\cup E}(1-a_p).
$$

Using $\log(1-u)-\log(1-v)\ge v-u$ for $0\le u\le v<1$ gives

$$
 W+\sum_{p\in M}a_p^2\le
 \frac{Y^t}{b}\log\frac{\rho(n)}{\rho(P)f(Y)^d},\qquad
 U=\left(\frac{Y^dP}{\operatorname{rad}(n)}\right)^t. \tag{6}
$$

For a missing prime use $(Y/p)^t-1=a_p/(1-a_p)\ge a_p+a_p^2$. The first construction and (4)–(5) bound $(Y^t/b)\log(\rho(n)/\rho(P))$ above by $O(\varepsilon)$. Since $-(Y^t/b)\log f(Y)\ge1$, (6) rules out $d<0$. For $d=0$ it gives $W\ll\varepsilon$, which implies both assertions of (1).

Suppose $d=1$. Write $z=T/R=\operatorname{rad}(n)/P$. We have $z\ge P_1(n)\ge Y$ by pairing every missing prime with an extra prime other than the largest. There is an exact lower bound

$$
 \rho(n)/\rho(P)\ge f(z). \tag{7}
$$

Indeed, for $x,y\ge v>b$ the difference $f(x)f(y)-f(v)f(xy/v)$ equals
$b v^{-t}(1-(v/x)^t)(1-(v/y)^t)\ge0$. Replace two extra factors by their product divided by one missing prime, repeatedly. The resulting real factor stays at least $Y$.

If $T<B_0R^+$, then $z<B_0R^+/R$. Otherwise let $J$ be the largest allowed integer at most $T/B_0$. Thus $J>R$, $z'=T/J\ge B_0$ and $z'<p_0B_0$ because $p_0J$ is also allowed. The second construction, (4), (5), (7) and monotonicity give

$$
 \left(\frac{Y}{z'}\right)^t\left(1-(R/J)^t\right)
 \le \frac{Y^t}{b}\log\frac{f(z)}{f(z')}
 \ll\varepsilon.
$$

The first factor is bounded below, so $1-R/J\ll\varepsilon$. Since $J-R\ge1$, we also have $1/J\ll\varepsilon$. The next allowed integer is at most $J+D$. Consequently

$$
 z=T/R < B_0(J+D)/R=Y(1+O(\varepsilon)).
$$

In either case $z\le YR^+/R+O(Y\varepsilon)$, since $R^+/R\le p_0$. This proves the first assertion of (1).

## 4. Every missing prime is close

Still take $d=1$. If $z<B_0$, then $W\le-\log U=t\log(z/Y)=O(\varepsilon)$. Otherwise use the second construction with **$J=R$**, hence $z'=z$. The shift has a sign. We have

$$
 \frac{Y^t}{b}\log\frac{f(q)}{f(z)}
 \le -U(e^{t(S-\xi)}-1)\le -tU(S-\xi).
$$

Also $(Y^t/b)\log(f(z)/f(Y))\le (1-U)/(1-b/Y^t)$. Combining (4)–(6), and using $1-U\le W$, gives

$$
 W+\sum_{p\in M}a_p^2
 \le 1-U+O(W\varepsilon+\varepsilon^2). \tag{8}
$$

In detail, the size cost is $O(Y^t\Delta)$, the shift cancels $tUS$ up to $O(\Delta)$, and the remaining costs are $O(S(1-U)+Sh/Y+(1-U)/Y^t)$. The constant $C$ in $\varepsilon$ can be chosen independently of $n$.

First $W\le2$ eventually. List all changes in any order. Since $\prod_{j<i}(1-a_j)\le(1+\sum_{j<i}a_j)^{-1}$, telescoping gives

$$
 W-(1-U)\ge \tfrac13\sum_{j<i}a_i a_j
 \ge W(W-\max a_i)/6 .
$$

For $W>\varepsilon$ divide (8) by $W$ to get $W-\max a_i\ll\varepsilon$. For $W\le\varepsilon$ this is immediate. If a largest term lies in $M$, write it as $A$. By (8), $A^2\ll(A+\varepsilon)\varepsilon+\varepsilon^2$, so $A\ll\varepsilon$ too. Thus we can always allow the one exception on the added side, at its largest prime. For each remaining term, $|p-Y|\le2Ya_p$ for large $Y$. This proves (1).

To prove (2), specify $Y$, the multiplier $R<Y^2$, the possible exceptional prime (of size $O(Y)$), and the membership of $Y$. Encode all remaining changes by their positive distances from $Y$ on the two sides. Their total is at most $B=C' H$. There are at most

$$
 e^{\tau B}\prod_{k\ge1}(1+e^{-\tau k})^2
 \le \exp(\tau B+2/\tau)
$$

possibilities. Take $\tau=B^{-1/2}$. The prime number theorem gives $\log n=\log P+O(\log Y)\sim Y$, so summing over all $Y\ll\log x$ proves (2).

## 5. Sharpness and joint limits

Equation (1) includes every prime in $(b,Y-O(H))$ and excludes all but at most one prime above $Y+O(H)$. The prime number theorem proves the limits for $P_j$ and $Q_i$ using any fixed relative neighborhood on each side of $Y$. We have $R^+/R\le\min(p_0,1+D/R)$.

For sharpness fix $R\in\mathcal B$ and $1<c<R^+/R$. Take a large prime $v$, put $P_*=\prod_{b<p<v}p$ and take a prime $p$ with $p/v\to c$. We claim that $n=RP_*p$ is a record for all sufficiently large $v$. All primes of $R$ divide $P_*$, so its repeated factor is exactly $R$. The argument does not require $v$ to be the cutoff $Y$ for this $n$.

Take $m>n$ in $\mathcal B$, and write $k$ for the number of primes of $P_*$. If $m$ has at most $k$ distinct primes, $\rho(m)\ge\rho(P_*)>\rho(n)$. If it has at least $k+2$, then $G(m)\ge G(P_*)v^{2a} f(v)^2$ by minimizing the individual factors $u^af(u)$ and dropping any other factors, each at least one. This exceeds $G(n)$ eventually.

It remains to consider $k+1$ distinct primes. Let $K=m/\operatorname{rad}(m)$. If $K\le R$, then $\operatorname{rad}(m)/P_*>p$. By (7) with $P_*$, $\rho(m)>\rho(n)$. If $K>R$, then $K\ge R^+$ and $G(m)\ge (R^+ v)^a f(v)G(P_*)$. This exceeds $G(n)=(Rp)^a f(p)G(P_*)$ for large $v$ because $Rc<R^+$. The positive margin is essential. In the Euler case $P_*=30$, $v=7$, $p=13$, $R=1$ would give a tie with 420.

Thus every interior $c$ is attained as a subsequential limit. Taking a diagonal sequence gives both endpoints. Taking $R=1$ proves the full interval.

**Joint limit theorem.** The complete set of subsequential limits of $(P_1(n),R)/\log n$ is

$$
 [1,p_0]\times\{0\}\ \cup\ \{1\}\times[0,1].
$$

Indeed $R<Y$ if $d=1$. If $d=0$ we have $\rho(n)\ge\rho(P)$ and $R\le T$. In this case $T\ge B_0$ is impossible for large $Y$. Otherwise take the largest allowed $J\le T/B_0$, so $B_0\le z'<p_0B_0$. The second construction gives $0\le (Y^t/b)\log(\rho(n)/\rho(P))\le -(Y/z')^t+O(\varepsilon)$, a contradiction. Hence $R\le Y+O(H)$ in all cases. If $R\to\infty$, the first coordinate tends to 1 by (1). To attain any point $(1,c)$ with $0<c<1$, take $v,P_*$ as above and allowed $R$ with $R/v\to c$. All primes of $R$ are below $v$ eventually. The number $RP_*$ is a record by the same density comparison for at most $k$ distinct primes and the bound $G(m)\ge v^af(v)G(P_*)$ otherwise. The horizontal interval was proved above and the endpoints follow by closure.

For fixed $e\in\mathcal B$ the limit interval of $P_1(n)/\log n$ subject to $e\mid R$ is $[1,e^+/e]$, since $e^+(R/e)$ is allowed whenever $e\mid R$. Sharpness follows with $R=e$. For Euler's function this gives the conclusions (A.2)–(A.3) of [Masser and Shiu, Appendix, p. 424](https://msp.org/pjm/1986/121-2/pjm-v121-n2-p11-s.pdf#page=19) without the extra prime-product hypothesis used there.

## 6. A consequence for the inverse totient

In the strict convention of [Question 3](https://arxiv.org/pdf/1907.09923#page=19), let $T(p)$ be the least positive totient value such that for every totient value $k>T(p)$ the largest $n$ with $\varphi(n)\le k$ is divisible by $p$. Then

$$
 \log T(p)\sim p \qquad(p\to\infty\text{ through primes}).
$$

Indeed, for an exception $k$, the corresponding $n$ is a record with $Q_1(n)\le p$, so $\log k\le\log n\le(1+o(1))p$. Conversely the product of all primes below $p$ is itself a record missing $p$. Compare densities for competitors with at most as many distinct primes, and compare the products of $(q-1)$ for competitors with more. Its totient has logarithm $(1+o(1))p$ by the prime number theorem, since the log loss is $O(\sum_{q<p}1/q)=O(\log p)$. See [the finite search and endpoint convention](SparseTotient.md#4-consequences-and-related-questions).

## 7. Exactly what is formalized

[PrimeCap.all_primes](PrimeCap.lean) takes an actual strict future minimum of Euler's totient and two explicit tests on larger integers. It proves **every** prime divisor is below $2B$. For a rational $B=\lceil B_0\rceil$, the first construction in Section 2 yields the first test because $\varphi(m')/(n\rho(P))\le\exp(O(\varepsilon/Y))\le1+1/(3Y)$. When $T\ge2B$, use the second with $J=\lfloor T/B\rfloor\ge2$. Then $q\le T/J<(3/2)B\le(5/3)Y$ eventually. Thus the same ratio is at most $(1-3/(5Y))\exp(O(\varepsilon/Y))\le1-1/(2Y)$. These give exactly the two tests, including the weak signs. The file also verifies the extra square in (6) for $t=1$ and the choice of the exception on the added side with explicit constants.

[PrimeSwitch](PrimeSwitch.lean) proves the finite two-order switches and the strict approximation rule for any admissible list of increments. [RecordCost](RecordCost.lean) proves the Euler logarithmic compensation from a size and density comparison. Prime distribution, disjoint allocation, higher finite differences, passage from the constructions to the price tests, the general family and the limits are paper arguments. No Lean declaration assumes the conclusion or introduces a new axiom.
