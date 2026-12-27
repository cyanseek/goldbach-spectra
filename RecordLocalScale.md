# Local counting and rigidity above primorials

Write $P(Y)=\prod_{p\le Y}p$ and $\omega(n)$ for the number of distinct prime divisors. For integer $Y\ge2$ and real $B>0$, let $A_Y(B)$ count the integers $n$ such that
$$
 P(Y)\le n\le P(Y)(1+B/Y),\qquad \omega(n)=\pi(Y).
$$
Let $F_Y(B)$ count those among them that are genuine sparsely totient numbers. This means $\varphi(m)>\varphi(n)$ for **every** integer $m>n$, including integers outside the interval with other prime counts.

Put $L=\log X$, $H=L/\log L$ and $\mathcal P_X=\{Y\text{ prime}:X/4<Y\le X\}$. We prove three statements.

* **Rigidity.** For integers $h\ge1$ and $Y>1+4(4h^2)^{7h+1}$, one has $F_Y(h^2)=A_Y(h^2)$. This finite assertion is verified in Lean. By an interval sieve the equality also holds for all sufficiently large $Y$ at $B=c(\log Y)^2/\log\log Y$ with a suitable absolute $c>0$.
* **Matching local bounds.** Fix $0<\delta<1$. For all sufficiently large $X$ and any prescribed $B$ satisfying
  $$
    C_\delta L\le B\le H^5/\log H,
  $$
  at least a proportion $1-\delta$ of the primes $Y\in\mathcal P_X$ satisfy
  $$
   \log F_Y(B)\asymp_\delta\sqrt{B/L},\qquad
   \log A_Y(B)\asymp_\delta\sqrt{B/L}.
  $$
  The implied constants are uniform in this range. The exceptional primes may depend on $B$. For $B\le c_\delta H^2 L$ even the exact equality $F_Y(B)=A_Y(B)$ holds for at least a proportion $1-\delta$, for suitable $c_\delta>0$.
* **Width exponent.** The infimum of $\gamma$ such that $F_Y(H^\gamma)\ge\exp(cH^2)$ for a positive fraction of $\mathcal P_X$ and every sufficiently large $X$ is 5. The endpoint $\gamma=5$ itself fails. Here $c>0$ and the positive fraction are independent of $X$.

Only the class with $\omega(n)=\pi(Y)$ is counted. The upper bounds impose no restriction on record counts for other values of $\omega(n)$.

## 1. When every candidate is a record

For a squarefree integer $n$ with $\omega(n)=\pi(Y)$ write $\Delta(n)$ for the symmetric difference of the prime supports of $n$ and $P=P(Y)$, and $C(n)=\sum_{p\in\Delta(n)}|p-Y|$.

If $n$ is counted by $A_Y(B)$ with $B<Y$, then $P\le\operatorname{rad}(n)\le n<2P$, so $n$ is squarefree. Pair each prime $p>Y$ of $n$ with a missing prime $m\le Y$ of $P$. Since $p/m=1+(p-m)/m\ge 1+(p-m)/Y$, multiplication gives
$$
 C(n)=\sum_{\rm pairs}(p-m)\le Y(n/P-1)\le B. \tag{1}
$$

Take $k\ge1$, $B\ge1$ with $4(4B)^{k+1}<Y-1$. By [RecordLowerPairs, Sections 1–2](RecordLowerPairs.md), applied with actual cost in place of the bound on the sum of the paired gaps, $n$ lifts to a genuine record $u\ge n$. It is squarefree, has $\pi(Y)$ prime divisors and $C(u)\le4B$. The sums of powers of degrees $0,\ldots,k$ over the prime divisors of $u$ equal those for $n$.

Put $S=\Delta(n)\cup\Delta(u)$. If $|S|\le k+1$, then $u=n$. Indeed, if $a$ were a prime divisor of $n$ but not of $u$, the polynomial
$$
 \prod_{p\in S\setminus\{a\}}(Z-p)
$$
would have degree at most $k$. Its sums over the two prime supports differ by its nonzero value at $a$, after common primes cancel. This contradicts equality of power sums. Equal cardinalities and squarefreeness finish the argument. For any $T>0$ we have
$$
 |S|\le\#\{p\text{ prime}:|p-Y|\le T\}+5B/T. \tag{2}
$$

At $B=h^2$, take $T=h$, $k=7h$. The interval has at most $2h+1$ integers, proving the finite assertion. For the uniform strengthening put $V=\log Y$, $B=cV^2/\log V$ and take $T=\sqrt{B\log B}$. The elementary [interval sieve](SparseTotient.md) gives $O(T/\log T)$ primes, so (2) is $O(\sqrt c\, V/\log V)$ with an absolute constant for large $Y$ (which may depend on $c$). Take $k=\lfloor V/(128\log V)\rfloor$ and $c$ sufficiently small. Both size requirements hold.

## 2. The average upper bound

For $1\le B\le X/16$ we show
$$
 \frac{1}{|\mathcal P_X|}\sum_{Y\in\mathcal P_X}\log A_Y(B)
 \ll 1+\sqrt{B/L}. \tag{3}
$$
Each $n$ counted by $A_Y(B)$ is determined by $\Delta(n)\subseteq[Y-B,Y+B]$. Using (1) and including all subsets of primes in this interval gives, for any $T>0$,
$$
 \log A_Y(B)\le B/T+1+
 \sum_{\substack{p\text{ prime}\\0<|p-Y|\le B}} e^{-|p-Y|/T}. \tag{4}
$$
Indeed, the product of $1+e^{-|p-Y|/T}$ over the primes in the interval expands over all subsets, with weight at least $e^{-B/T}$ for each admissible choice of $\Delta(n)$. The prime $Y$ itself contributes $\log 2\le1$.

For $1\le d\le B$, the number of ordered pairs of primes $(Y,p)$ with $Y\in\mathcal P_X$ and $|p-Y|=d$ is
$$
 \ll \frac{X}{L^2}a_d,\qquad
 a_d=\left(\frac{2d}{\varphi(2d)}\right)^2.
$$
This is the upper sieve from [RecordLowerPairs, Section 4](RecordLowerPairs.md), applied with both primes in $[X/8,2X]$. The identical proof counts the smaller prime up to $2X$ with the same level $\lfloor X^{1/20}\rfloor$. Both primes exceed that level, and all estimates are uniform in $d$. The expansion used in its equation (9), with no divisibility restriction, gives $\sum_{d\le D}a_d\ll D$ for every $D\ge1$. Thus $\sum_{d\le B}a_de^{-d/T}\ll T$ for $T\ge1$, by summing over $jT<d\le(j+1)T$.

Since $|\mathcal P_X|\gg X/L$, averaging (4) now costs $O(B/T+1+T/L)$. Choose $T=\sqrt{BL}$ to prove (3).

The same prime-pair estimate gives an average of $O(1+T/L)$ primes in $[Y-T,Y+T]$ when $1\le T\le X/16$. Let $k=\lfloor H/128\rfloor$ and $T=\alpha_\delta H L$. By Markov's inequality this count is at most $k/2$ outside a fraction $\delta$ of $\mathcal P_X$ when $\alpha_\delta$ is sufficiently small. Next take $c_\delta$ small enough that $5c_\delta H^2 L/T\le k/2$. Equation (2) proves rigidity for $B=c_\delta H^2 L$ at those primes, since $4(4B)^{k+1}<Y-1$ for large $X$. All smaller positive widths follow by inclusion.

## 3. Matching lower bound for a prescribed width

Take $C_\delta L\le B\le H^5/\log H$ and put
$$
 D=\lfloor\sqrt{BL}\rfloor,\quad
 k=\lfloor H/128\rfloor,\quad
 \mathcal Q=\{p\text{ prime}: k/256<p\le k/64\},\quad q=|\mathcal Q|.
$$
Here $D\ge L$ if $C_\delta$ is large enough, $D\ll H^3$ and $q\asymp H/\log H$.

We apply the good-interval argument of [RecordLowerPairs, Section 4](RecordLowerPairs.md), with this value of $D$ and exceptional fraction at most $\delta/4$. Its second-moment estimate still holds. The diagonal there can be bounded by $\pi(X)\ll X/L$, which is $O(XD/L^2)$ since $D\ge L$. The prime-pair sieve and its congruence averages require no larger $D$. Also $D=o(X/L)$. Thus disjoint intervals of length $D$ covering the required proportion of primes each have $m\asymp_\delta D/L$ primes and satisfy
$$
 \sum_{s<t} \#\{p\in\mathcal Q:p\mid s-t\}
 \ll_\delta m^2/\log H,
$$
where $s,t$ run over the primes in that interval.

Choose $M=\lfloor\alpha D/L\rfloor$ with $\alpha>0$ small enough, depending only on $\delta$, that $2M\le \delta m/4$ and $16\alpha\le1$. Increase $C_\delta$ so that $M$ exceeds any required fixed threshold depending on $\delta$. Discard the first and last $M$ primes of each good interval. At least a proportion $1-\delta/2$ of $\mathcal P_X$ remains. For each retained prime $Y$, form $M$ disjoint pairs $l_i<Y<r_i$ of primes in its interval. Put $B_*=4MD$. Then $4B_*\le B$, since $16MD\le16\alpha D^2/L$.

Use [the finite Gram criterion, equation (10)](RecordLowerPairs.md), with budget $B_*$ and the same modulus family, taking $e=64$. Its hypotheses $4B_*^{k+1}<Y-1$ and $2B_*+1<p^{64}$ follow uniformly from $B_*\le H^5$ and $p>k/256$. Also $64\le p-1$ eventually and $64(p-1)\le k$. The sum of the paired gaps is at most $MD=B_*/4$.

The diagonal of the Gram matrix is at least $q$ since any nonzero prime difference in the interval has at most eight prime divisors from $\mathcal Q$. The same estimate as in Section 6 of that proof gives
$$
 E\ll_\delta M q^2+M^2/\log H\ll_\delta M q^2 .
$$
The second inequality holds because $M\ll\sqrt{B/L}\ll H^2/\log H\asymp q^2\log H$. With $c=\lfloor M/2\rfloor$ and $b=\lfloor\beta_\delta M\rfloor$ for sufficiently small $0<\beta_\delta<1/4$, we have $bE<((c+1)q)^2$. The criterion now yields
$$
 \log F_Y(B)\ge\log\binom{M-c}{b}\gg_\delta M
 \gg_\delta\sqrt{B/L}.
$$
Indeed every record counted by that criterion has $\pi(Y)$ prime factors and lies below or at $P(Y)(1+4B_*/Y)$. Equation (3) and Markov's inequality give the upper estimate for $\log A_Y(B)$ outside a further fraction $\delta/2$. This proves the matching bounds.

## 4. The exponent for $\exp(cH^2)$ records

For any width $B=o(H^5\log H)$, the right side of (3) is $o(H^2)$ since $L\sim H\log H$. Markov's inequality shows that the fraction with $\log A_Y(B)\ge cH^2$ tends to zero for every fixed $c>0$. In particular the power $\gamma=5$ fails, and all smaller powers fail by inclusion. Conversely, for any $\gamma>5$, fix $0<\eta\le1$ with $5+\eta<\gamma$. The local lower theorem in [RecordLowerPairs](RecordLowerPairs.md) supplies $\exp(c_\eta H^2)$ records with precisely this prime count for at least half the primes $Y\in\mathcal P_X$, within width parameter $C_\eta H^{5+\eta}/\log H<H^\gamma$. This proves the claim. The transition within subpower factors of $H^5$ remains open in this argument.

The larger class $A_Y$ reaches the scale $\exp(cH^2)$ at $B\asymp H^5\log H$ already. In the good-interval construction take $D=\lfloor H^3\log H\rfloor$, so $M\asymp_\delta H^2$. All $2^M$ choices of exchanges give different squarefree integers. Their logarithms relative to $P(Y)$ are at most $2MD/Y$, hence the required width parameter is at most $4MD\ll_\delta H^5\log H$. For genuine records at this same width the Gram estimate still yields
$$
 \log F_Y(B)\gg_\delta H^2\frac{\log\log H}{\log H}
$$
for a sufficiently large constant in the width. Indeed $E\ll_\delta M^2/\log H$, one may take $b\asymp_\delta H^2/\log H$ and $\log((M-c)/b)\asymp\log\log H$. These two lower bounds each hold outside a fraction $\delta$.

## Formal verification boundary

[RecordWindow.lean](RecordWindow.lean) verifies (1) and the finite bound (4) for integer budgets below $Y$ and prime $Y$. Its theorem is more generally stated for candidates truncated at $2P$ and arbitrary positive integer $Y$. [EqualCountRecord.lean](EqualCountRecord.lean) proves the finite rigidity assertion as `RecordWindow.equal_count_record`, with no premise concerning squarefreeness, competitors or prime distribution. The asymptotic estimates in this note are paper proofs.

The [reproduction commands](README.md#reproduce) build the two modules and run the [audit](Audit.lean), including the eleven checks in this section.

The exact check [verify_record_window.py](verify_record_window.py) uses $Y=2^{388}+1184845$, $h=7$. The prime offsets in $[-49,49]$ are $-18,0,2,26$. There are six candidates, including the two simultaneous exchanges
$$
 n=P(Y)\frac{(Y+2)(Y+26)}{(Y-18)Y}.
$$
Every candidate meets the finite theorem's hypotheses. The script checks the prime data and exact ratios, while the theorem supplies the comparison against all larger integers.

```sh
python -m pip install python-flint==0.9.0
python verify_record_window.py
```
