# Counting genuine totient records by small-modulus residue statistics

Let $F(x)$ count the positive integers $n\le x$ for which $\varphi(m)>\varphi(n)$ for every integer $m>n$. We call such integers records. This is the lower-bound problem for the counting function in [Masser and Shiu, *On sparsely totient numbers*, p. 408](https://msp.org/pjm/1986/121-2/pjm-v121-n2-p11-s.pdf#page=3). We prove

$$
 \boxed{\displaystyle
 \log F(x)\gg\left(\frac{\log\log x}{\log\log\log x}\right)^2}
 \qquad (x\to\infty). \tag{1}
$$

In particular $F(x)$ grows faster than every fixed power of $\log x$. The argument uses elementary prime bounds, a two-residue upper sieve proved below, and finite-dimensional linear algebra. Omitting the sieve still gives (1) with one extra factor of $\log\log\log x$ in the denominator.

There is also a local conclusion. Fix $0<\eta\le1$ and $0<\delta<1$. Let $X$ be a sufficiently large integer and put $H=\log X/\log\log X$. For at least a proportion $1-\delta$ of the primes $Y\in(X/4,X]$, the interval
$$
 \left[P(Y),\,P(Y)\left(1+C_{\eta,\delta}\frac{H^{5+\eta}}{Y\log H}\right)\right],
 \qquad P(Y)=\prod_{p\le Y}p ,
$$
contains at least $\exp(c_{\eta,\delta} H^2)$ records, all squarefree with exactly $\pi(Y)$ distinct prime divisors. Here $c_{\eta,\delta},C_{\eta,\delta}$ are positive constants. These intervals are pairwise disjoint for large $X$. The threshold and both constants may depend on the fixed $\eta,\delta$.

The proof has three steps.

1. Products near a primorial can be mapped to genuine records while preserving their first $k$ integer power sums.
2. Those power sums determine the complete residue counts of the varying primes modulo many small primes. An integer polynomial represents each residue indicator modulo a prime power.
3. The vectors associated with paired exchanges have large rank even after half the pairs are deleted. A deletion and projection argument counts distinct subset sums via Pascal's identity.

## 1. Order preservation near a primorial

Let $Y\ge3$ be an integer, $P=\prod_{p\le Y}p$, $r=\pi(Y)$, and $\rho(t)=\varphi(t)/t$. For a squarefree $t$ with exactly $r$ prime factors, write $E_t$ for the primes $p>Y$ dividing $t$, and $M_t$ for the primes $p\le Y$ not dividing $t$. The sets have equal cardinality. Define
$$
 B(t)=\sum_{p\in E_t\cup M_t}|p-Y|,\qquad
 D_j(t)=\sum_{p\in E_t}(p-Y)^j-\sum_{p\in M_t}(p-Y)^j
 \quad(j\ge1).
$$
Thus $D_1(t)=B(t)$ and $|D_j(t)|\le B(t)^j$.

**Order lemma.** Let $B\ge1$, $k\ge1$ an integer, and $4B^{k+1}<Y-1$. For any two such $t,u$ with $B(t),B(u)\le B$ and different vectors $(D_1,\ldots,D_k)$, one has
$$
 t<u\quad\Longleftrightarrow\quad\varphi(t)<\varphi(u).
 \tag{2}
$$

To prove this put $Z=Y$ or $Y-1$. On cancelling the common factors, the logarithms of $t/P$ and $\varphi(t)/\varphi(P)$ are, respectively,
$$
 \mathcal L_Z(t)=\sum_{j\ge1}\frac{(-1)^{j+1}D_j(t)}{j Z^j}.
$$
This follows by expanding $\log(1+(p-Y)/Z)$ on each side. The numbers of factors agree, so the constant terms cancel. Both series converge absolutely. If $\ell\le k$ is the first differing index, integrality gives a leading difference at least $1/(\ell Z^\ell)$ in modulus. The remaining difference has modulus at most
$$
 \frac{2(B/Z)^{\ell+1}}{(\ell+1)(1-B/Z)}
 <\frac{1}{\ell Z^\ell},
$$
since $2B^{\ell+1}<Z-B$. Therefore the signs of the two logarithmic differences agree and are nonzero. This proves (2).

## 2. Passing from nearby products to actual records

Take $s$ primes $m_i\le Y$ to remove from $P$, and $s$ primes $e_i>Y$ to insert, all distinct, from a common interval of length at most $D$ containing $Y$. Here $s,D\ge1$ are integers. Put
$$
 n=P\prod_{i=1}^s e_i/m_i,\qquad B=4sD,
 \qquad 4B^{k+1}<Y-1 .
 \tag{3}
$$
Here $B(n)\le sD$. One may use any larger integer $B$ meeting the same size condition, or a common $B=4MD$ for all $0\le s\le M$ with $M\ge1$. When $s=0$, take $n=P$ and replace the strict lower bound on the first logarithm below by zero.

Since $m_i-1\ge Y-D-1\ge Y/2$, we have
$$
 0<\log\frac{\varphi(n)}{\varphi(P)}
 =\sum_{i=1}^s\log\!\left(1+\frac{e_i-m_i}{m_i-1}\right)
 \le \frac{2sD}{Y}.
$$
Also
$$
 \log\frac{\rho(n)}{\rho(P)}
 =\sum_{i=1}^s\log\!\left(1+\frac{e_i-m_i}{e_i(m_i-1)}\right)
 \le\frac{2sD}{Y^2}<\frac1Y. \tag{4}
$$

Define $u=\max\{v\ge1\mid\varphi(v)\le\varphi(n)\}$. Such a maximum exists since $\varphi(v)^2\ge v/2$ by prime factorization. By definition $u$ is a record, $u\ge n$ and $\varphi(u)\le\varphi(n)$.

- If $u$ had more than $r$ distinct prime factors, then $\varphi(u)\ge(p_{r+1}-1)\varphi(P)\ge Y\varphi(P)$, by minimizing the prime factors. This contradicts $\varphi(n)<2\varphi(P)$.
- If $u$ had fewer than $r$, then $\rho(u)/\rho(P)\ge(1-1/p_r)^{-1}\ge(1-1/Y)^{-1}$. Its logarithm is at least $1/Y$, contradicting (4) since $\rho(u)\le\rho(n)$.

Consequently $u$ has exactly $r$ distinct prime divisors. Thus $\rho(u)\ge\rho(P)$ and
$$
 P\le\operatorname{rad}(u)\le u\le P\frac{\varphi(n)}{\varphi(P)}<2P.
$$
Hence $u$ is squarefree. Pair the missed primes $m$ of $u$ with the extra primes $e$. Each $e/m$ is at most $u/P<2$, so $e<2Y$. Therefore
$$
 B(u)=\sum(e-m)
 \le 2Y\sum\log(e/m)
 =2Y\log(u/P)\le 4sD\le B .
$$
Here $\log(e/m)\ge(e-m)/e$. If $u>n$ and the two moment vectors differed, (2) would give $\varphi(u)>\varphi(n)$. Thus in all cases
$$
 (D_1(u),\ldots,D_k(u))=(D_1(n),\ldots,D_k(n)). \tag{5}
$$
Distinct moment vectors in (3) give distinct records below $2P$. This statement also permits ties in $\varphi$ because $u$ is taken to be the last integer meeting the weak bound.

## 3. Parameters and a residue lemma

For the global conclusion take $X=\lfloor(\log x)/4\rfloor$. For the local conclusion let $X$ be any sufficiently large integer. In either case put
$$
 L=\log X,\qquad k=\left\lfloor\frac L{128\log L}\right\rfloor,\qquad D=\lfloor k^{3+\eta/2}\rfloor .
$$
We will use an interval of $D$ consecutive integers in $(X/4,X]$, so $Y>X/4$. Any choice of $1\le s\le D$ in (3) satisfies its size condition for all sufficiently large $X$, since
$$
 \log\big(4(4D^2)^{k+1}\big)=\frac{6+\eta}{128}L+o(L),\qquad
 \log(Y-1)=L+O(1).
$$
For the global conclusion $2P\le2\cdot4^X<x$ by the elementary primorial bound. Write
$$
 \mathcal Q=\{p\text{ prime}: k/256<p\le k/64\},\qquad q=|\mathcal Q|.
$$
Then $q\asymp k/\log k$. Indeed $\theta(t)=\sum_{p\le t}\log p$ satisfies $\theta(t)\le t\log4$ and $\theta(t)\ge t/2$ for sufficiently large $t$. Subtract the estimates at the endpoints. The lower estimate follows from the central binomial argument in Section 5 of [SparseTotient.md](SparseTotient.md). The [primorial upper bound](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/NumberTheory/Primorial.lean) gives the upper estimate.

For an integer $t$ write $w(t)$ for the vector with coordinates $(p,a)$ where $p\in\mathcal Q$ and $0\le a<p$, whose entries are $\mathbf 1_{t\equiv a\bmod p}$. Put $W(n)=\sum_{t\mid n,\ t\ {\rm prime}} w(t)$.

**Residue lemma.** For the lift $n\mapsto u$ in Section 2 with a common $B\le4D^2$, we have
$$
 W(n)=W(u). \tag{6}
$$

Indeed, (5) and equal support sizes imply equality of sums of every polynomial of degree at most $k$ over the prime divisors of $n$ and $u$. Use the shifted basis $1,(t-Y),\ldots,(t-Y)^k$ and cancel the reference primorial. Cancel also the prime factors common to both integers. Every remaining factor lies in $[Y-B,Y+B]$, since a factor in the symmetric difference belongs to at least one change set of cost at most $B$. Each side has at most $2B+1$ factors.

Take $p\in\mathcal Q$, $0\le a<p$, and $e=64$. Eventually $e\le p-1$, $e(p-1)\le k$ and $2B+1<p^e$. The integer polynomial
$$
 H_a(X)=\left(1-(X-a)^{p-1}\right)^e
$$
has degree at most $k$. Modulo $p^e$ its value at $t$ is exactly $\mathbf 1_{t\equiv a\bmod p}$. If $p\mid t-a$ then $p^e\mid (t-a)^{p-1}$. Otherwise Fermat's little theorem gives $p\mid 1-(t-a)^{p-1}$. The two residue counts after cancellation therefore agree modulo $p^e$. Both lie in $[0,2B+1]$, so they agree as integers. Restoring common factors proves (6).

## 4. A dense interval with few congruent pairs

We show that disjoint intervals from Section 3 covering at least a proportion $1-\delta/2$ of the primes in $(X/4,X]$ each contain $m\asymp_\delta D/L$ primes and satisfy
$$
 \sum_{p\in\mathcal Q}
 \#\{b<c\text{ prime in the interval}: b\equiv c\bmod p\}
 \ll_\delta \frac{m^2}{\log k}. \tag{7}
$$
We give the sieve input and the averaging argument explicitly.

### 4.1. An elementary pair upper bound

For any integer $1\le d\le D$, the number of primes $b$ with $b,b+d$ both prime in $(X/4,X]$ is
$$
 \ll \frac X{L^2}\left(\frac{2d}{\varphi(2d)}\right)^2 . \tag{8}
$$
For odd $d$ there are no such pairs when $X$ is large. For even $d$ put $z=\lfloor X^{1/20}\rfloor$. On squarefree integers define multiplicative functions by
$$
 \nu(p)=\#\{0,-d\bmod p\},\qquad g(p)=\nu(p)/p,\qquad
 h(p)=\nu(p)/(p-\nu(p)).
$$
Here $0<g(p)<1$ since $d$ is even. All indices in the following sieve sums are squarefree and at most $z$. Put
$$
 Z_0=\sum_r h(r),\qquad y_r=\frac{\mu(r)h(r)}{Z_0},\qquad
 \lambda_j=\frac1{g(j)}\sum_{r\colon\ j\mid r}\mu(r/j)y_r .
$$
Then $\lambda_1=1$, $|\lambda_j|\le1/g(j)\le j$, and
$\sum_{j\colon r\mid j}\lambda_j g(j)=y_r$ by inversion. Each desired prime pair contributes one to the sum over integers $1\le b\le X$ of
$(\sum_{j\mid b(b+d)}\lambda_j)^2$, as both primes exceed $z$. For squarefree $m$, the number of $b$ with $m\mid b(b+d)$ is $Xg(m)+O(\nu(m))$ by the Chinese remainder theorem. Therefore the sum of squares is at most
$$
 X\sum_{i,j}\lambda_i\lambda_j g([i,j])+O(z^6)
 = X\sum_r y_r^2/h(r)+O(z^6)=X/Z_0+O(z^6).
$$
Indeed, $g([i,j])=g(i)g(j)\sum_{r\mid(i,j)}1/h(r)$, and the error follows from $\nu([i,j])\le ij$.

For $p\nmid 2d$, $h(p)=2/(p-2)\ge(1-1/p)^{-2}-1$. Grouping pairs by $\operatorname{rad}(uv)$ and extending each group to all powers of its primes gives
$$
 Z_0\ge\left(\sum_{\substack{u\le\sqrt z\\(u,2d)=1}}\frac1u\right)^2
 \ge\left(\frac{\varphi(2d)}{2d}\sum_{u\le\sqrt z}\frac1u\right)^2 .
$$
For the last inequality, remove the multiples of each prime dividing $2d$ in turn. Each removal costs at most $1/p$ of the remaining sum, by dividing the removed integers by $p$. This proves (8), since $z^6=o(X/L^2)$.

### 4.2. Averaging over all intervals

For any $p\in\mathcal Q$,
$$
 \sum_{\substack{1\le d\le D\\p\mid d}}
 \left(\frac{2d}{\varphi(2d)}\right)^2\ll D/p . \tag{9}
$$
Indeed, put $d=pj$, bound the factors from 2 and $p$ by an absolute constant, and expand
$(j/\varphi(j))^2=\prod_{\ell\mid j,\ \ell\ {\rm prime}}(1+c_\ell)$
with $c_\ell=(1-1/\ell)^{-2}-1=O(1/\ell)$. Summation over $j\le D/p$ costs at most $(D/p)\prod_\ell(1+c_\ell/\ell)\ll D/p$.

Partition $(X/4,X]$ into disjoint intervals of $D$ consecutive integers and discard any remainder at the ends. Write $m_I$ for the prime count in interval $I$. By Chebyshev as in Section 3, $\sum_I m_I\gg X/L$ since $D=o(X/L)$. Applying (8) and the same averaging proof as (9) with no divisibility constraint gives
$$
 \sum_I m_I^2\le X+2\sum_{d\le D}
 \#\{b,b+d\text{ prime in }(X/4,X]\}
 \ll XD/L^2 ,
$$
where $D\gg L^2$. Dropping the intervals with $m_I<cD/L$ or $m_I>CD/L$ loses $O(cX/L+X/(CL))$ primes. For the upper tail use $m_I\le (L/(CD))m_I^2$. Fix $c$ sufficiently small and $C$ sufficiently large in terms of $\delta$. The discarded end pieces and both tails together then contain at most a fraction $\delta/4$ of the primes in $(X/4,X]$.

The sum over all intervals of the left side of (7) is
$$
 \ll \frac X{L^2}\sum_{p\in\mathcal Q}\frac Dp\ll\frac{XD}{L^2\log k}
$$
by (8)–(9). Discard intervals where this quantity for the individual interval exceeds $C'D^2/(L^2\log k)$, with $C'$ sufficiently large. At most $O(X/(C'D))$ intervals are lost. Each remaining candidate interval had at most $CD/L$ primes before this last deletion. The last deletion therefore costs $O(CX/(C'L))$ primes, at most a further fraction $\delta/4$ on choosing $C'$ large enough in terms of $C,\delta$. This proves the assertion.

## 5. A finite lower bound from pairwise exchanges

Pair $M$ distinct primes $l_i\le Y$ with $M$ distinct primes $r_i>Y$. Suppose
$$
 k\ge 1,\qquad B\ge4,\qquad 4B^{k+1}<Y-1,\qquad
 \sum_i(r_i-l_i)\le B/4.
$$
Take the coordinates of $w$ from any finite list of prime moduli $p$ and residues $a$ such that for each coordinate some integer $e$ satisfies $e\le p-1$, $e(p-1)\le k$ and $2B+1<p^e$. Let
$$
 v_i=w(r_i)-w(l_i),\qquad
 E=\sum_{i,j}\langle v_i,v_j\rangle^2 .
$$
Let $R(Y,B)$ count the squarefree records $u<2P$ with $\pi(Y)$ prime factors, $B(u)\le B$, and $P\le u\le P(1+4B/Y)$. For any $d\ge0$ and nonnegative integers $b,c$ with $c\le M$, we claim
$$
 \left.\begin{gathered}
  \|v_i\|^2\ge d\quad(1\le i\le M)\\
  b E<((c+1)d)^2
 \end{gathered}\right\}\qquad\Longrightarrow\qquad
 F(2P-1)\ \ge\ R(Y,B)\ \ge\ \binom{M-c}{b}. \tag{10}
$$

For any subset $T$ of indices, exchange precisely the pairs indexed by $T$ in $P$ to get $n_T$. Its cost is $\sum_{i\in T}(r_i-l_i)\le B/4$. Section 2 applies verbatim with $sD$ replaced throughout the estimates by this sum, since each individual gap and each distance to $Y$ is bounded by the sum. Section 3 then gives a record $u_T<2P$ with
$$
 W(u_T)= W(P)+\sum_{i\in T} v_i.
$$
Every such record contributes to $R(Y,B)$. Indeed the estimate in Section 2 gives $P\le u_T<2P$ and $\log(u_T/P)\le B/(2Y)$. Since $1-P/u_T\le\log(u_T/P)$ this even implies $u_T\le P(1+B/Y)$. The wider bound in $R(Y,B)$ also follows directly from $B(u_T)\le B$ by the estimate $\log(u_T/P)\le 2B/Y$ and is convenient in the formal proof. Thus we only need to count distinct subset sums.

For any $U$ of more than $c$ columns, its Gram matrix $G_U$ satisfies
$$
 ((c+1)d)^2\le (\operatorname{tr}G_U)^2
  \le \operatorname{rank}(G_U)\operatorname{tr}(G_U^2)
  \le \operatorname{rank}(G_U) E .
$$
The middle inequality is Cauchy–Schwarz on the nonzero eigenvalues. In particular no span generated by fewer than $b$ columns can contain more than $c$ columns, counting indices.

**Subset-sum lemma.** Under this last condition the vectors have at least $\binom{M-c}{b}$ distinct subset sums.

To prove this, for an index set $A$ let $L_A=\operatorname{span}\{v_i:i\in A\}$. Write $N(S,A)$ for the number of distinct subset sums from $S$ in the quotient by $L_A$. We prove for $j+|A|\le b$ and $|S|\ge c$ that
$$
 N(S,A)\ge\binom{|S|-c}{j}.
$$
The cases $j=0$ and $|S|=c$ are immediate. Otherwise $|A|<b$, so some $a\in S$ has $v_a\notin L_A$. Put $S'=S\setminus\{a\}$. In the quotient by $L_A$, adding $v_a$ to the sums from $S'$ yields a new sum in every occupied fibre of the map to the quotient by $L_{A\cup\{a\}}$. Indeed, within each finite nonempty fibre start with any sum and repeatedly add the nonzero class of $v_a$ until first leaving the set. This takes finitely many steps and the preceding point is still a sum from $S'$. The next point is a sum from $S$. Consequently
$$
 N(S,A)\ge N(S',A)+N(S',A\cup\{a\}).
$$
Use induction on $|S|-c$ with $j$ and $j-1$ respectively. Pascal's identity proves the claim. Taking $S$ to be the full index set, $A=\varnothing$, $j=b$ yields (10).

## 6. Applying the finite bound

In each retained interval from Section 4, let $M=\lfloor\delta m/4\rfloor$. Use every prime $Y$ in the interval except the first and last $M$ primes. This discards at most a further fraction $\delta/2$ of the primes in $(X/4,X]$. For each such $Y$ pair any $M$ primes strictly below $Y$ in the interval with $M$ strictly above it. Use $B=4MD$ and all coordinates from Section 3. We have
$$
 M\asymp_\delta D/L\asymp k^{2+\eta/2}/\log k,\qquad M\le D,\qquad
 \sum_i(r_i-l_i)\le MD .
$$

For any two distinct primes $s,t$ in the interval, put
$$
 C(s,t)=\langle w(s),w(t)\rangle
 =\#\{p\in\mathcal Q:p\mid s-t\}.
$$
Then $C(s,t)\le8$ for large $k$, since $(k/256)^9>D$. Thus
$$
 2q-16\le\|v_i\|^2=2q-2C(r_i,l_i)\le2q .
$$
For $i\ne j$, $|\langle v_i,v_j\rangle|$ is bounded by the sum of the four $C(s,t)$ with $s$ in the $i$-th pair and $t$ in the $j$-th pair, so in particular it is at most 32. Squaring costs a further factor of at most 32. Each unordered cross-pair occurs twice in the resulting sum, so (7) gives
$$
 E\le 4Mq^2+64\sum_{s<t} C(s,t)
   \ll Mq^2+M^2/\log k\ll M^2/\log k .
$$
Here the last sum includes all unordered prime pairs in the interval.

Take $d=q$, $c=\lfloor M/2\rfloor$, and $b=\lfloor c_0 k^2/\log k\rfloor$ with a sufficiently small $c_0>0$ depending on $\delta$. Since $q\asymp k/\log k$, the hypotheses of (10) hold for large $k$. We obtain
$$
 \log R(Y,B)\ge\log\binom{M-c}{b}
 \ge b\log\!\left(\frac{M-c}{b}\right)\gg k^2 .
$$
Indeed $(M-c)/b\gg k^{\eta/2}$, so the implicit lower constant may depend on $\eta,\delta$. Also
$$
 B=4MD\ll D^2/L\ll k^{5+\eta}/\log k.
$$
Since $k\asymp H$ this proves the local conclusion for at least a proportion $1-\delta$ of all primes in the specified range. Distinct primes there give primorials differing by a factor greater than two, whereas the relative widths tend to zero. Taking $\eta=1$, $\delta=1/2$ and $X=\lfloor(\log x)/4\rfloor$ gives (1).

### A shorter variant

Without Section 4, use averaging to choose an interval of $D$ consecutive integers containing $m\gg D/L$ primes, take $Y$ a median prime and $M=\lfloor(m-1)/2\rfloor$. The bound of 32 for the off-diagonal entries gives $E\ll Mq^2+M^2$. Taking $b\asymp k^2/(\log k)^2$ with a sufficiently small constant gives
$$
 \log F(x)\gg\frac{(\log\log x)^2}{(\log\log\log x)^3}.
$$

### An exact finite example

Take $Y=2^{264}+397327$, $B=1024$, $k=24$, $(p,e)=(7,4)$, and the three pairs of offsets
$$
 (l_i-Y,r_i-Y)=(-66,38),\ (-6,60),\ (0,86).
$$
The total cost is 256. Using all residues modulo 7 gives
$$
 G=\begin{pmatrix}2&-1&0\\ -1&2&0\\0&0&2\end{pmatrix},
 \qquad E=14.
$$
With $d=2$ and $b=c=1$, (10) gives at least two records in the short interval. The columns are independent, so their eight distinct subset sums in fact give eight records there. [verify_gram.py](verify_gram.py) checks the prime data and inequalities, enumerates the 403 possible supports within the competitor budget and computes the eight distinct record ratios exactly. This enumeration uses Section 2 to exclude more distant competitors. The primorial is never expanded.

```sh
python -m pip install python-flint==0.9.0
python verify_gram.py
```

### Formal verification boundary

The two finite implications in (10) are `RecordPairs.local_gram_lower_bound` and `RecordPairs.gram_lower_bound` in [RecordGram.lean](RecordGram.lean). The former counts the restricted set $R(Y,B)$, the latter all positive integers $u<2P$ satisfying $\varphi(m)>\varphi(u)$ for every $m>u$. There is no hypothesis on competitors or a chosen family of records. The integer size inequalities, prime data and Gram test are inputs.

* [RecordMoments.lean](RecordMoments.lean), [RecordPreserve.lean](RecordPreserve.lean), [RecordLift.lean](RecordLift.lean) and [NearRecord.lean](NearRecord.lean) prove the passage to a record preserving the first $k$ moments. Lean uses offsets $Y-p$, multiplying degree $j$ by the common sign $(-1)^j$.
* [RecordResidues.lean](RecordResidues.lean) and [RecordHistogram.lean](RecordHistogram.lean) prove the residue indicator and the preservation of all admissible residue counts, including the cancellation of common factors.
* [SpanSums.lean](SpanSums.lean), [SpanGram.lean](SpanGram.lean) and [RecordPairs.lean](RecordPairs.lean) prove the deletion and projection bound, the trace estimate and the construction by independent exchanges.

The sieve, parameter selection and limiting estimates in (1) are paper proofs.

The [build instructions](README.md#reproduce) cover all ten files. The [audit](Audit.lean) includes 75 declarations for this argument. For the upper bound on the same counting function, see [PrimeCap](PrimeCap.md).
