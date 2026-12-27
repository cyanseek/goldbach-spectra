# Geometric packets, rough complements and the prime divisors of a Goldbach gap

Let $N\in[X,2X]$ be even. Use $L=\log X$, $S_N=\{1\le x<N:x,N-x\text{ prime}\}$, $M=|S_N|$ and the binary singular series
$$
 \mathfrak S(N)=2\prod_{p>2}(1-(p-1)^{-2})
       \prod_{\substack{p\mid N\\p>2}}\frac{p-1}{p-2},\qquad
 W_N=\frac{N\mathfrak S(N)}{(\log N)^2}.
$$
Both orientations count. All products indexed by $p$ are over primes. We use $o(1)$ uniformly over the targets retained below. The singular series is at least 1 by the telescoping comparison with the product over all integers from 3.

## 1. Results

**Theorem.** Fix $A,D>0$. For sufficiently large $X$, the following hold together outside one exceptional set of $O_{A,D}(X/L^A)$ even targets in $[X,2X]$. In particular $M=(1+o(1))W_N$ on this set of good targets.

1. For $k=N/2$, there is a prime $7\le r\le(\log L)^2$ such that
   $$
     k\pm a,\quad k\pm r a,\quad k\pm r^2 a
     \quad\text{are all prime}
   $$
   for $\gg X/(r^2 L^6)$ distinct positive integers $a$ with $r^2a\le X/8$. In particular the [centred geometric packets](https://www.goldbach.tech/?lang=en&lemma=L-goldbach-alpoge-research-centered-geometric-packets) question holds with its stated lower bound $N/(\log N)^7$, using just the common ratio $r$ on this target.

2. Let $R_N$ consist of primes $2\le p\le N-2$ such that all prime factors of $N-p$ exceed $N^{1/3}$. With $\Omega$ counting prime factors with multiplicity,
   $$
   \begin{aligned}
    \#\{p\in R_N\colon\Omega(N-p)=1\}&=(1+o(1))W_N,\\
    \#\{p\in R_N\colon\Omega(N-p)=2\}&=(\log 2+o(1))W_N .
   \end{aligned}
   \tag{1}
   $$
   These are the only possibilities. The [rough Buchstab ratio](https://www.goldbach.tech/?lang=en&lemma=L-goldbach-alpoge-research-rough-buchstab-ratio) therefore tends to $(\log 2-1)/(\log 2+1)$. The [rough complement surplus](https://www.goldbach.tech/?lang=en&lemma=L-goldbach-alpoge-research-rough-complement-surplus) is $(1-\log 2+o(1))W_N$, exceeding $N/(10(\log N)^2)$.

3. For $x\in S_N$ with $2x\ne N$, let
   $$
    j_N(x)=\#\{q\text{ prime}:N^{1/4}\le q\le\sqrt N,\ q\mid 2x-N\}.
   $$
   Uniformly in intervals $I\subset[0,1]$ of length at least $L^{-D}$,
   $$
    \frac1{M|I|}\sum_{\substack{x\in S_N,\ x/N\in I\\2x\ne N}}
      \binom{j_N(x)}{b}
    =\frac1{b!}\int_{\substack{1/4\le u_i\le1/2\\\sum_{i=1}^b u_i\le1}}
      \prod_{i=1}^b\frac{du_i}{u_i}+o(1)
    \qquad (b=0,1,2,3,4).
    \tag{2}
   $$
   The empty integral is 1. Four distinct such primes cannot divide a nonzero gap smaller than $N$. In particular **more than $51.7\%$** of the summands in every such interval avoid **every** [critical packet](https://www.goldbach.tech/?lang=en&lemma=L-goldbach-alpoge-research-critical-point-packet) in the specified prime range, for large $X$. The first moment sums these packets across primes. It leaves the count at any single prime open.

4. There is a reflected subset $S'\subset S_N$ with $|S'|>M/2$ whose normalized position distribution differs from that of $S_N$ on all intervals by $O_D(L^{-D})$. Yet this one subset has **zero** critical counts for all eligible primes $q\nmid N$, fails the [interpolation rank test](https://www.goldbach.tech/?lang=en&lemma=L-goldbach-alpoge-research-residue-interpolation-rank) at every prime in the range, and fails the [regular lift test](https://www.goldbach.tech/?lang=en&lemma=L-goldbach-alpoge-research-regular-square-lifts) whenever $q^3\le N$. For arbitrarily large fixed $D$ this preserves the specified norming, node, capacity and pair-energy tests on a common density-one set of targets.

Section 2 also gives arbitrary logarithmic savings simultaneously over adaptive polynomial phases, including every frequency and prime in the quadratic complete bias test, with an error larger than the requested square-root scale.

The first three assertions concern the **full** sample or the full rough test, with only the stated exceptional targets. The fourth concerns a selected subset, so supplies an obstruction to inferring modular coverage from position sampling alone. Section 2 gives two routes to the Gowers estimate. The first uses a quantitative theorem in Joni Teräväinen's October 2026 preprint. The second uses the published full-interval theorem of Matthiesen, Teräväinen and Wang with a separate finite sieve comparison. Neither requires a zero-free hypothesis. The constants here are ineffective because of Siegel's theorem. We give the quantitative reductions explicitly.

## 2. Replacing prime weights with a small-prime model

Put
$$
 P(w)=\prod_{p\le w}p,\qquad
 C_w=\prod_{p\le w}(1-1/p)^{-1},\qquad
 \Lambda_w(n)=C_w\mathbf1_{(n,P(w))=1},\quad
 \lambda(n)=(\log n)\mathbf1_{\{n\text{ prime}\}}.
$$
The last function is set to zero at $n\le1$. We use $w=L^B$ with a sufficiently large **fixed** $B$. We have $C_w\ll\log w$ by $\sum_{p\le y}1/p\le\log\log y+O(1)$, proved by the elementary Euler product comparison in [Contact, Section 4](Contact.md).

Here is the precise norm consequence needed. Fix $s\ge2$ and $E>0$. For $B$ sufficiently large in terms of $s,E$, a prime $P$ with $100(s+1)X<P<200(s+1)X$ and any integer interval $J\subset[1,2X]$,
$$
 \big\|\mathbf1_J(\lambda-\Lambda_w)\big\|_{U^s(\mathbb F_P)}
 \ll_{s,E,B} L^{-E}.
 \tag{3}
$$
We use zero extension and the normalized Gowers norm, with its $2^s$-th power the average over the base and all $s$ independent increments of the cube product, conjugated at odd vertices. Existence of such a prime follows from the elementary dyadic prime bound in [WindowSieve, Section 1](WindowSieve.md).

Use Teräväinen, [*Quantitative Gowers uniformity of the primes in intervals of length* $X^{5/8+\varepsilon}$, v2, definitions p. 1](https://arxiv.org/pdf/2610.03707v2#page=1) and [Theorem 1.1, p. 2](https://arxiv.org/pdf/2610.03707v2#page=2). On $(T,T+H]$ with $T^{5/8+1/8}\le H\le T$ and $2\le w\le\exp((\log T)^{1/10})$ the normalized integer-interval norm of von Mangoldt minus the Siegel-corrected model is
$$
 \ll_s w^{-2^{-s-2}}+\exp(-(\log T)^{c_s}),\qquad c_s>0.
$$
The model is $\Lambda_w$ with the possible multiplier $1-\chi(n)n^{\beta-1}$ from a real exceptional character of conductor $q_0\le w$, where $\beta\ge1-c_0/\log w$ is its zero. For $n\ge X^{1/3}$ this correction is negligible to any power of $L$. Indeed [Siegel's bound as recalled by Tao and Teräväinen, pp. 6–7](https://arxiv.org/pdf/2107.02158#page=7) gives $|L(1,\chi)|\gg_\gamma q_0^{-\gamma}$. On the segment from $\beta$ to 1, $|L'(\sigma,\chi)|\ll\log^2(2w)$ by summing the differentiated series up to $w$, then using partial summation with character partial sums at most $q_0$. Taking $\gamma=1/(4B)$ gives $1-\beta\gg_B L^{-1/4}/(\log L)^2$, as required.

Split $J$ into $O(L)$ intersections with dyadic intervals above $X^{1/3}$. Each piece, written $(T,T+H]$ with $H\le T$, meets the preceding conditions for large $X$ if $H\ge T^{3/4}$. Since $P$ is large compared with the support, cubes with all vertices in the support lift uniquely to integer cubes. Indeed the base and single increments determine the integer lifts, and every vertex sum differs from its representative by strictly less than $P$. The normalized group norm is therefore bounded by a fixed constant times the normalized interval norm. On shorter pieces, the discarded initial segment and the set of proper prime powers, the trivial bound
$$
 \|f\|_{U^s(\mathbb F_P)}\le\|f\|_\infty
       (|\operatorname{supp} f|/P)^{1/2^s}
$$
suffices, since the support in each case is $O(X^{3/4}+X^{1/2}L)$. Summing by the norm triangle inequality and taking $B>2^{s+2}(E+3)$ proves (3). It also holds with an ambient scale $X^{1/4}\le V\le2X$ in place of $X$ and the same $w=L^B$, since $\log V\asymp L$.

### An independent derivation of (3) on the full interval

For the applications here one can also use **published results** on Gowers uniformity over $[1,M]$. We spell out this route so that the assertions do not require a short-interval preprint or an identification of exceptional-zero cutoffs from different papers.

Let $M=\lfloor 2V\rfloor$ with $X^{1/4}\le V\le 2X$, and use an ambient prime of order $\asymp_s M$ large enough to lift all cubes as above. Write $Q=\exp((\log M)^{1/10})$. Use [Matthiesen, Teräväinen and Wang, *Quantitative asymptotics for polynomial patterns in the primes*, Mathematika 72 (2026)](https://doi.org/10.1112/mtk.70103), [Definitions 4.3–4.4, p. 10](https://arxiv.org/pdf/2405.12190#page=10) and [Proposition 4.6, p. 12](https://arxiv.org/pdf/2405.12190#page=12) in the authors' version. At this upper cutoff the input is
$$
 \|\Lambda-\Lambda_Q(1-\chi(n)n^{\beta-1})\|_{U^s[M]}
  \ll_s \exp(-(\log Q)^{c_s})
$$
for some $c_s>0$, where $\Lambda$ is the von Mangoldt function. The possible correction uses a primitive real nonprincipal character of conductor $q_0\le Q$ with zero $\beta\ge1-10^{-3}/\log Q$, or is zero when there is no such character.

If present, $q_0>L^R$ for every fixed $R>0$ and sufficiently large $X$ depending ineffectively on $R$. Indeed if $q_0\le L^R$, the Siegel and derivative argument above, now truncating the differentiated series at $q_0$ and taking $\gamma=1/(40R)$, gives $1-\beta\gg_R L^{-1/40}/(\log L)^2$, contradicting the defining bound $1-\beta\ll L^{-1/10}$.

We give the model comparisons needed in the full-interval norm. For all fixed $R>0$ they are
$$
 \|\Lambda_Q-\Lambda_w\|_{U^s[M]}\ll_{s,R}w^{-1/2^s}+L^{-R},
 \qquad
 \|\Lambda_Q\chi\|_{U^s[M]}\ll_{s,R}L^{-R}.
$$
For the second we use [Tao and Teräväinen, Lemma 5.6 and its proof, p. 22](https://arxiv.org/pdf/2107.02158#page=22). The argument there gives
$\|\chi\|_{U^s(\mathbb Z/q_0\mathbb Z)}^{2^s}\ll_s q_0^{-1/4}$ for any primitive quadratic character. It uses only the character, independently of the definition of a possible zero. In detail the odd prime factors of the conductor are simple and the 2-part is at most 8. At an odd prime $p$ the complete cube average is $O_s(p^{-1/2})$ by the Weil character bound in the base variable, apart from the $O_s(1/p)$ fraction of increments with colliding subset sums. Multiply by CRT and use $O_s(1)^{\omega(q_0)}\ll_s q_0^{1/4}$.

Here is a direct finite sieve for both norm comparisons. In the integer cube average the variables $(n,h_1,\ldots,h_s)$ form the lattice points of the fixed-shape polytope
$$
 0<n+\omega\cdot h\le M\quad (\omega\in\{0,1\}^s).
$$
It has measure $\asymp_s M^{s+1}$. For a modulus $m\le M$, each vector residue class is counted by its volume share with error $O_s((M/m)^s)$ by covering the boundary faces by boxes of side $m$. Thus a bounded periodic weight of modulus $m$ has normalized average equal to its uniform residue average up to $O_s(m/M)$ when the weight has modulus at most one.

At each vertex use either $\Lambda_Q$ or $\Lambda_w$. After extracting the normalizing factors, at a prime $p\le Q$ at most $2^s$ linear forms are required to be nonzero. The failure probability is at most $2^s/p$. Truncate the inclusion-exclusion expansion over failing primes at consecutive orders around $K=\lceil C_{s,R}\log L\rceil$. The width in the independent residue model is bounded at the higher order $j$ by
$$
 (2^s\sum_{p\le Q}1/p)^j/j!.
$$
Since $\sum_{p\le Q}1/p=O(\log L)$, this is smaller than any prescribed power $L^{-R'}$ upon taking $C_{s,R}$ sufficiently large in terms of $s,R'$. This also bounds the error when multiplying by the product of the characters on the cube, since the absolute error is bounded by the unweighted width. There are $Q^{O(K)}=M^{o(1)}$ terms, each of modulus at most $q_0 Q^{K+2}=M^{o(1)}$ with $q_0$ replaced by 1 if the character is absent. The preceding volume estimate applies both to these terms and to the width. All normalizing factors together are at most $C_Q^{2^s}\ll_s L^{2^s}$. Thus, taking $R'$ large enough, all these normalized cube averages agree with their independent residue models to arbitrary logarithmic accuracy.

For the mixed products, the local factors at $p\le w$ are identical in every term. At any prime with $j$ tested vertices the normalized local factor is $1+O_s(1/p^2)$: any two distinct cube forms are independent modulo $p$, so the probability of no failure is $1-j/p+O_s(1/p^2)$. Consequently all model products agree up to $O_s(1/w)$, and the common term cancels in the expansion of the $2^s$-th power of the difference norm. For the character product use only $\Lambda_Q$ at every vertex. At primes dividing $q_0$ the character already imposes nonvanishing, so their contribution is the complete character cube average times $\prod_{p\mid q_0}(1-1/p)^{-2^s}$. This is $O_s(q_0^{-1/4}L^{2^s})$. All other local factors have bounded product. The two claimed model comparisons follow by taking $2^s$-th roots.

Finally, on the ambient group multiplication by the indicator of **any** interval costs $O_s(L)$ in $U^s$, by the geometric sum bound for the Fourier $\ell^1$ norm of that indicator and the invariance of $U^s$ under linear modulation for $s\ge2$. On $[1,M]$ the decreasing factor $n^{\beta-1}$ is a nonnegative combination of initial-interval indicators with total coefficient 1. This costs at most one more factor $O_s(L)$. Embedding into the ambient group using the cube lifting above, the published input and the two model comparisons therefore prove (3) on arbitrary $J$ by taking $R,B$ sufficiently large. The proper prime powers are removed as before.

### The transfer estimates

For clarity the finite forms estimate behind our applications is
$$
 \left|\mathbb E_{z\in\mathbb F_P^2}
       f(L_0z)\prod_{i=1}^s f_i(L_i z)\right|
 \le \|f\|_{U^s(\mathbb F_P)}
 \qquad(|f_i|\le1)
 \tag{4}
$$
when the linear forms are pairwise nonproportional. To eliminate the $i$-th factor, choose a vector $v_i$ with $L_i v_i=0$, $L_0v_i=1$. Condition on the coset modulo the line generated by $v_i$ and on all previously introduced increments. Every translate of the $i$-th factor in the current product is constant on that coset. Cauchy–Schwarz removes it and duplicates the remaining product with a shift $h_i v_i$ and complex conjugation, where $h_i$ is uniform and independent. After $s$ steps the remaining average is the cube of $f$. Taking the $2^s$-th root proves (4).

Three transfers follow, with an error $\ll_F X^2 L^{-F}$ in **sum of absolute errors** over the target $N$ or $k$, for any fixed $F>0$ if $B$ is large enough. Each statement allows any fixed power of $L$ many choices of tests by increasing $F$.

* In sums over $x+y=N$ with $1\le x,y\le2X$ and $x$ restricted to an integer interval, replace $\lambda(x)\lambda(y)$ by $\Lambda_w(x)\Lambda_w(y)$ in the presence of any specified bounded weight $b(x-y)$, $|b|\le 10$. The weight may depend on $X$. It is fixed across $N$ in this estimate. Use the sign of the error as a function of $x+y$ to get the absolute values, telescope the two prime factors, and apply (3)–(4) to $x,y,x-y,x+y$ with $s=3$. All principal factors have size $O_B(L)$. There is no wrap of sums or differences on the support.
* With one prime weight $\lambda(x)$ the same replacement is possible in the presence of an arbitrary fixed bounded function $b(y)$ of the complement. Use $x,y,x+y$ and $s=2$.
* In the six-prime test of Section 1 sum over $X/2\le k\le X$ and $1\le a\le X/(8r^2)$. For any one of the allowed $r$ replace all six prime weights by their models, using (3)–(4) on $k,a,k\pm a,k\pm ra,k\pm r^2a$ with $s=7$. The sign weight on $k$ and the interval weight on $a$ ensure the correct box. These eight forms are pairwise nonproportional modulo $P$ since $1<r<r^2<P/2$. All six tested arguments lie in $[3X/8,2X]$.

In each case the finite field has size $\asymp X$, and the fixed powers of $L$ from the other weights can be paid out of (3). By Markov's inequality and a union bound, for at most $L^J$ prescribed tests one obtains individual errors at most $X L^{-E}$ outside $O(X/L^A)$ targets by taking $F>A+J+E+2$. Thus all constants below are chosen before $X$ grows. There is no union over all possible bounded functions.

### Counting model values

We use one elementary estimate repeatedly. For $O(1)$ linear factors of a single integer variable, suppose $b_p\le C$ classes are forbidden modulo each prime $p\le w$, with $C$ fixed. In any interval of length $Y$, the number avoiding all these classes is
$$
 Y\prod_{p\le w}(1-b_p/p)+O_{E,B,C}\left(Y L^{-E}
                  +\exp(O_{E,B,C}((\log L)^2))\right).
 \tag{5}
$$
A further fixed class modulo $d$ coprime to $P(w)$ replaces $Y$ by $Y/d$ throughout. To see this, truncate inclusion-exclusion above and below at consecutive even and odd orders around $K=\lceil C_E\log L\rceil$. The Chinese remainder theorem gives each term as its density times the interval length, with error at most $C^j$ at degree $j$. The total rounding error is at most $(1+Cw)^{K+2}$. In the independent model, the width of the truncated bounds is at most $(C\sum_{p\le w}1/p)^K/K!$ if the two orders are $K-1,K$. This is smaller than $L^{-E}$ for large $X$. Multiplication by a fixed power of $C_w$ can be absorbed by increasing $E$. The same argument applies to a fixed reduced class modulo $d$ supported on the small primes by omitting the primes dividing $d$ when the class already satisfies their tests.

For the two prime forms $x,N-x$ the forbidden counts are $1$ when $p\mid N$ and $2$ otherwise. Thus the model density after multiplication by $C_w^2$ is
$$
 \mathfrak S_w(N)=\prod_{p\le w}\frac{1-(2-\mathbf1_{p\mid N})/p}{(1-1/p)^2}
 =\mathfrak S(N)\big(1+O(L/w)\big).
 \tag{6}
$$
The omitted ordinary factors have total logarithm $O(1/w)$, while $N$ has $O(L)$ distinct prime factors. For any fixed $E$, choose $B>E+3$ when using (6). Applying the first transfer with $b=1$ and dividing by the weights gives $M\sim W_N$. In detail, the endpoints $x$ or $N-x$ below $X L^{-J}$ cost $O(XL^{2-J})$ in the weighted sum and $O(XL^{-J})$ points in the unweighted sum. Elsewhere both logarithms equal $\log N+O_J(\log L)$. This also works on intervals of length $\gg X L^{-D}$ if $J>D+5$.

We will use the following elementary consequence of (3)–(5) for single primes,
$$
 \#\{p\le V:p\equiv a\bmod d\}
 =\frac{\operatorname{li}(V)}{\varphi(d)}+O_{E,J}(V L^{-E})
 \quad\big(X^{1/3}\le V\le2X,\ d\le L^J,\ (a,d)=1\big),
 \tag{7}
$$
where $\operatorname{li}(V)=\int_2^V du/\log u$. For this application take a fresh auxiliary cutoff $L^{B'}$ with $B'$ larger than $J$ and sufficiently large in terms of $E,J$. At each scale $X^{1/4}\le V'\le V$, use (3) with $s=2$ in a group of prime order $\asymp V'$. The $U^2$ norm bounds each normalized Fourier coefficient by fourth-power orthogonality. The indicator of a progression of step $d$ in the interval has sum of absolute normalized Fourier coefficients $O(\log V')$ by the geometric sum bound, since $d$ is a unit modulo the ambient prime. Hence the weighted error is $O(V'L^{-E-2})$. Formula (5) gives model main term $V'/\varphi(d)$, since the fixed class is reduced and all prime divisors of $d$ are below the auxiliary cutoff. Partial summation gives (7), absorbing the part below $X^{1/4}$. This proof of the required progression estimate avoids any dependence of its modulus range on the original cutoff $B$.

### An adaptive polynomial-weight variant

There is also uniformity when an entire real polynomial may be chosen **after** seeing the target. Write $e(t)=\exp(2\pi i t)$. Fix an integer $d\ge0$, exponents $A,F>0$, and a specified mask $|b|\le1$ on integer gaps between $-2X$ and $2X$. For sufficiently large fixed $B$ we have, outside $O_{A,d,F}(X/L^A)$ targets,
$$
 \sup_{\substack{\deg R\le d\\ I\ {\rm interval}}}
 \left|\sum_{\substack{1\le x<N\\x\in I}}
 \big(\lambda(x)\lambda(N-x)-\Lambda_w(x)\Lambda_w(N-x)\big)
 b(2x-N)e(R(x))\right|\ll_{A,d,F} XL^{-F}.
 \tag{7a}
$$
As before the mask is fixed across targets and may depend on $X$. The polynomial and interval can be arbitrary for each target.

To prove this, in the group of order $P$ of (3) define
$$
 T_d(f,g,b)=\mathbb E_n\sup_{\deg R\le d}
 \left|\mathbb E_x f(x)g(n-x)b(2x-n)e(R(x))\right|
$$
with the first two functions supported in $[1,2X]$ and the polynomial evaluated on ordinary representatives. For $d=0$ sign duality and (4) give $T_0\le\|f\|_{U^3}\|g\|_\infty\|b\|_\infty$. Put $\Delta_h f(x)=f(x+h)\overline{f(x)}$. For $d\ge1$ square by Cauchy–Schwarz in $n$, expand the square using the second point $x+h$, and move the supremum and absolute value inside the $h$ average. This gives
$$
 T_d(f,g,b)^2\le\mathbb E_h
 T_{d-1}(\Delta_h f,\Delta_{-h}g,\Delta_{2h}b).
$$
Indeed on the support, the difference of the representatives of $x+h$ and $x$ is the unique signed lift of $h$ of size at most $2X$, so the polynomial difference has ordinary degree at most $d-1$. When this lift does not exist, the term vanishes. By induction, the power-mean inequality and the cube identity
$\mathbb E_h\|\Delta_h f\|_{U^s}^{2^s}=\|f\|_{U^{s+1}}^{2^{s+1}}$, we obtain
$$
 T_d(f,g,b)\le\|f\|_{U^{d+3}}\|g\|_\infty\|b\|_\infty.
$$
Extend the mask to the group by zero. For any fixed interval apply this estimate to the two terms of the telescoping difference, interchanging $x$ with $N-x$ for the second term. This changes the polynomial to $R(N-x)$, still of degree at most $d$, and reverses the gap. Take $s=d+3$ in (3). A grid of spacing $XL^{-F-4}$ for both interval endpoints suffices by the trivial pointwise bound $O_B(L^2)$. Markov's inequality and a union bound now give (7a).

For an application take $b=1$, $d=2$. For every good target, simultaneously for all primes $N^{1/4}\le q\le\sqrt N$, all integers $a\not\equiv0\bmod q$, and all intervals $I$,
$$
 \left|\sum_{x\in S_N\cap I} e\!\left(\frac{a x(N-x)}q\right)\right|
 \ll_{A,F} XL^{-F}.
 \tag{7b}
$$
To evaluate the model use one truncation in (5), with its absolute error bounded by the **unweighted** width of the two bounds. Each resulting progression has step prime to $q$ since $w<q$. The complete quadratic sum in a progression over a period of length $q$ has modulus $\sqrt q$. In its squared modulus all nonzero shifts give zero by linear orthogonality, since the difference polynomial has nonzero linear coefficient. Splitting into periods and a final incomplete period costs $O(X/\sqrt q+q)$ per progression, and there are at most $\exp(O_{A,F}((\log L)^2))$ signed progressions. Thus the model gives the required cancellation in the weighted sum, uniformly in $I$. Remove the weights on $x,N-x\ge XL^{-F-4}$ by partial summation, since $1/(\log x\log(N-x))$ has bounded variation there. The discarded endpoints cost $O(XL^{-F-4})$ points.

The complete average over $a'\bmod q$ with $a'\ne0,N$ has modulus $O(q^{-1/2})$ by removing at most two terms from the same Gauss sum. Hence the [quadratic complete bias](https://www.goldbach.tech/?lang=en&lemma=L-goldbach-alpoge-research-quadratic-complete-bias), with even the complex exponential in place of cosine, admits a simultaneous bound $O_{A,F}(XL^{-F})$. The requested $\sqrt N(\log N)^2$ bound is much smaller and remains open here.

## 3. Geometric packets

Choose all primes $r$ in $[7,(\log L)^2]$ as possible ratios. For all but $O_A(X/L^A)$ integers $k$ at least one of them does not divide $k$. Indeed, the elementary dyadic prime lower bound gives a product of these primes at least $\exp(c(\log L)^2)$ for some fixed $c>0$.

For such a ratio consider the model in the third transfer. At each prime $p$ there are at most six forbidden residues of $a$ from the forms $k\pm r^i a$, $i=0,1,2$. If $p=r$ the forms with $i>0$ are nonzero constants since $r\nmid k$. If $p\le5$ and $p\nmid k$, $a=0$ works. If $p\le5$ and $p\mid k$, $a=1$ works since $r\ge7$. Thus $b_p<p$ always, and
$$
 C_w^6\prod_{p\le w}(1-b_p/p)\gg1.
$$
Indeed the three small primes cost only an absolute factor, and the tail is bounded below by the convergent positive product of $(1-6/p)/(1-1/p)^6$ over $p\ge7$.

The interval length $X/(8r^2)$ is $\gg X/(\log L)^4$. Formula (5) and the third transfer, with error $O(X/L^2)$ at each good $k,r$, give a weighted count $\gg X/r^2$. Each term is at most $(\log(2X))^6$. The three lower summands $k-a,k-ra,k-r^2a$ therefore contribute distinct triples of positive offsets $2a,2ra,2r^2a$ in geometric progression, with the first coordinate determining $a$. This proves the first assertion. Requiring $r\nmid k$ is essential for this construction.

## 4. Rough prime and semiprime complements

A complement $m=N-p\ge2$ in $R_N$ has at most two prime factors with multiplicity, since three factors greater than $N^{1/3}$ have product greater than $N$. Prime complements other than those at most $N^{1/3}$ account for all but $O(N^{1/3})$ summands of $S_N$. This proves the first line of (1).

For the second line take $\theta=N^{1/3}$ and use **ordered** pairs of primes $u,v>\theta$. The number of such pairs with $uv=y$ is bounded by 2. To apply the second transfer, replace $\theta$ first by a point of a fixed grid of spacing $X^{1/3}L^{-J}$ between $X^{1/3}$ and $(2X)^{1/3}$, adding the two endpoints. Changing the cutoff by this spacing affects at most $O(XL^{-J}+X^{2/3})$ pairs, even with unrestricted integer factors, by counting multiples of each possible short factor. This is harmless for both weights after taking $J$ sufficiently large. Using all grid points in the transfer, we obtain on good targets
$$
 \sum_{\substack{u,v>\theta\ {\rm prime}\\uv<N}}\lambda(N-uv)
 =\sum_{\substack{u,v>\theta\ {\rm prime}\\uv<N}}\Lambda_w(N-uv)
      +O(XL^{-4}).
 \tag{8}
$$

We give a uniform evaluation of the right side. Fix any prime $\theta<u<N/\theta$. For primes $\theta<v<N/u$, every $p\le w$ is coprime to $uv$. For $p\mid N$ the local test $p\nmid N-uv$ is automatic. Otherwise it removes one reduced residue class of $v$, of model probability $1/(p-1)$. In particular 2 never imposes an extra test. We claim that for every fixed $0<\epsilon<1$ the number of such $v$ passing all tests lies between $(1-\epsilon)$ and $(1+\epsilon)$ times
$$
 (\operatorname{li}(N/u)-\operatorname{li}(\theta))
 P_N,\qquad P_N=\prod_{\substack{p\le w\\p\nmid N}}\left(1-\frac1{p-1}\right),
 \tag{9}
$$
up to an additive $O_{\epsilon,B}((N/u)L^{-6})$ on either side.

Here the plain truncation used in (5) would need progression estimates beyond (7). Instead use the elementary grouped sieve proved in [Contact, Section 4](Contact.md). For completeness, group the primes with nontrivial tests by $w^{2^{-j-1}}<p\le w^{2^{-j}}$. In each group the sum of the probabilities $1/(p-1)$ is bounded by an absolute constant $C$, since $\sum_{\sqrt y<p\le y}1/p\le4$ by the factorial argument in that section. The probability of no failure in the independent model for a group is bounded below by an absolute $c>0$ since every probability is at most $1/2$.

If $n_j$ is the number of failures in group $j$, put $k_j=K+j$ and
$$
 U_j=\sum_{i=0}^{2k_j}(-1)^i\binom{n_j}i,\qquad
 B_j=\binom{n_j}{2k_j+1}.
$$
Then $\prod U_j$ is an upper bound on passing all tests, while $\prod U_j-\sum_j B_j\prod_{i\ne j}U_i$ is a lower bound. Indeed each group indicator lies in $[U_j-B_j,U_j]$ and the upper factors are nonnegative, so telescoping gives the result. The model expectation of $B_j$ is at most $C^{2k_j+1}/(2k_j+1)!$. By independence of groups, taking $K$ sufficiently large in terms of $\epsilon$ makes both model bounds agree with $P_N$ to relative error at most $\epsilon$. More explicitly, the upper expectation is at most $P_N\exp(\sum_j\mathbb E B_j/c)$, and the relative correction to that upper expectation is at most $\sum_j\mathbb E B_j/c$.

Every expanded term specifies a reduced class modulo a squarefree product
$$
 d\le w^{C_K},\qquad C_K=\sum_{j\ge0}(2K+2j+1)2^{-j}<\infty .
$$
Each prime subset occurs at most once in the upper expression and at most once in the correction because the exceptional group in the correction must have odd degree at its limit. Apply (7) with $J>BC_K$ and $E>BC_K+10$ to the two endpoints, allowing one integer for a strict upper endpoint. The progression main terms reproduce the independent probabilities $1/\varphi(d)$, and the additive errors give (9).

Now $C_w P_N=\mathfrak S_w(N)$ exactly by (6). The sum of the additive errors in (9) after multiplication by $C_w$ is $o(N/L)$, since $\sum_{\theta<u<N/\theta,\ u\ {\rm prime}}1/u=O(1)$ by (7). Moreover
$$
 \begin{aligned}
 \sum_{\theta<u<N/\theta,\ u\ {\rm prime}}
       (\operatorname{li}(N/u)-\operatorname{li}(\theta))
 &=\frac{N}{\log N}\left(\int_{1/3}^{2/3}\frac{ds}{s(1-s)}+o(1)\right)\\
 &=\frac{N}{\log N}(2\log2+o(1)).
 \end{aligned}
$$
The subtracted endpoint costs $O(N/L^2)$. For the other term use $\operatorname{li}(N/u)=(1+O(1/L))N/(u\log(N/u))$ and partial summation of (7) with $d=1$. Since $\epsilon$ in (9) is arbitrary and no new exceptional targets arose in the sieve, (8) has main term $(2\log2+o(1))N\mathfrak S(N)/\log N$. The part $N-uv\le XL^{-6}$ contributes $O(XL^{-5})$ in the weighted sum, by uniqueness of factorization up to order. Remove the prime weight as after (6). Equal factors $u=v$ cost at most $\sqrt N$ possibilities in the unweighted count. Every other semiprime appears twice. This proves (1), including the factor $\log 2$.

## 5. A law for the large prime divisors of the gap

First use either one of the two bands of primes
$$
 \mathcal Q^+=[X^{1/4},(2X)^{1/2}],\qquad
 \mathcal Q^-=[(2X)^{1/4},X^{1/2}].
$$
Both bands are fixed across targets. Let $j(d)$ be the number of distinct prime divisors of $0<|d|\le2X$ in the chosen band. It is at most 4 for $X>16$. For each moment order $b\in\{0,1,2,3,4\}$ take $F_b(d)=\binom{j(d)}{b}$ for $d\ne0$ and $F_b(0)=0$. Use the first transfer in Section 2 with this bounded weight.

Take a position interval $\mathcal J$ in the integer variable $x$, of length $Y\gg X L^{-D}$, within $[1,N-1]$. The weighted transfer is uniform for these intervals on the good targets. Indeed first take all pairs of endpoints on a grid with spacing $X L^{-D-10}$ in $[0,2X]$ and use the transfer with error $O(XL^{-D-5})$. Rounding endpoints costs $O((XL^{-D-10}+1)L^2)$ for either weight. The summation over $x,N-x\ge1$ clips the range automatically.

In the model, expand $F_b(2x-N)$ by choosing unordered sets of $b$ distinct primes in the band, with product $d$. Use $d=1$ at order 0, and exclude $2x=N$. If $d\le X^{1-\gamma}$ with $\gamma=(\log L)^{-5}$, the congruence $2x=N\bmod d$ specifies one class coprime in modulus to $P(w)$. Combining (5) and (6), its model weight in $\mathcal J$ is
$$
 \frac{Y}{d}\mathfrak S_w(N)
   +O_E\left(\frac{Y}{d}L^{-E}+\exp(O_{E,B}((\log L)^2))\right).
 \tag{10}
$$
Omission of the midpoint costs at most $C_w^2$ per product, included in the error. Distinct subsets have distinct products and the sum of their reciprocals is $O(1)$ by (7). The sum of all errors in (10) is $o(Y)$ since $\gamma L$ dominates $(\log L)^2$.

**Boundary products.** We show that the model contribution for $d>X^{1-\gamma}$ is also $o(Y)$, including on these shorter position intervals. If $d$ contributes then $|2x-N|=md$ for $1\le m\le 2X^\gamma$. Write $d=q d'$ by choosing one of its primes $q$. For fixed $m,d'$ and sign, the possible $q$ lie in an interval of length at most $2Y/(md')$ and are at most $2X/(md')$. Moreover $md'\le 2X^{3/4}$. The prime count in this interval is
$$
 \ll_D \frac{Y}{md'L}.
$$
To verify the bound, intersect the interval with the band first, and use (7) with the unit modulus at both endpoints, with error power $>D+5$. Here (7) is also valid down to $X^{1/4}$ by applying it with ambient scale $X^{3/4}$, since the endpoints after intersection are at most $(2X)^{1/2}$. The main integral uses $\log q\ge L/4$ and the error is absorbed using $Y\gg XL^{-D}$. Endpoint rounding is harmless as $Y/(md')\gg X^{1/4}L^{-D}$. Summing $1/d'$ costs $O(1)$ again, and the sum of $1/m$ costs $O(1+\gamma L)$. Even multiplied by $C_w^2\ll_B(\log L)^2$, the entire boundary contribution is $O_{D,B}(Y(\log L)^2(\gamma+1/L))=o(Y)$.

For the reciprocals in (10), (7) and partial summation show that the measures $\sum_{q\in\mathcal Q^\pm} q^{-1}\delta_{\log q/L}$ converge to $du/u$ on $[1/4,1/2]$. This follows first on fixed subintervals. Bounded total masses allow approximation on products by finite boxes, and the hyperplane $\sum u_i=1$ has limiting measure zero. Hence the cutoff $1-\gamma$ gives the same limiting integral as 1. Repeated primes cost $o(1)$ in the product measures by the sum of their squared weights. Dividing by $b!$ for unordered subsets yields the right side of (2). Removing the two prime weights as in Section 2 costs a relative $o(1)$ at the scale $M|I|$, where $\mathcal J$ corresponds to $x/N\in I$. Finally, the target band is between the two fixed bands, and binomial counts are monotone in the set of allowed primes. Their equal limits give (2).

### The zero count

Let
$$
 J_3=\int_{\substack{1/4\le u_i\le1/2\\u_1+u_2+u_3\le1}}
      \frac{du_1du_2du_3}{u_1u_2u_3}.
$$
At order 2 the constraint on the sum is redundant. At order 4 the permitted region has volume zero. Inclusion-exclusion in (2) therefore gives the proportion with $j_N(x)=0$ and $2x\ne N$ in each stated interval as
$$
 c_*+o(1),\qquad
 c_*=1-\log 2+\frac{(\log2)^2}{2}-\frac{J_3}{6}.
 \tag{11}
$$
Under $v_i=4u_i-1$ the domain for $J_3$ becomes the nonnegative simplex $\sum v_i\le1$, and the density is $\prod_i(1+v_i)^{-1}\le1$. Hence $J_3\le1/6$. Since $\log 2<0.7$, this gives $c_*\ge1-0.7+0.7^2/2-1/36>0.517$. A midpoint costs at most one point in the denominator.

## 6. More than half the actual pairs can miss every critical class

Run (2) with accuracy in position down to $L^{-D-3}$. Start with the reflected set having no midpoint and $j_N(x)=0$. For each prime in the target band make the following further deletions.

* Delete every endpoint equal to $q$ or $N-q$, removing image value zero modulo $q$.
* For $q\mid N$, delete both classes of one regular admissible orbit $a,N-a\bmod q$. There are at most four such prime divisors of $N$ in the band.
* For every $q$ with $q^3\le N$, choose a regular admissible class $a\bmod q$, and delete its representative $a$ and $N-a$ modulo $q^2$. A regular class here means $a\ne0,N$ and $2a\ne N\bmod q$. Such a class exists for all $q\ge5$.

These deletions cost $O(N^{3/4})$ points in total. Indeed the last cost is at most $2\sum_{q\ge N^{1/4},\,q\le\sqrt N}(N/q^2+1)$, and each of the at most four exceptional orbits in the second step costs $O(N^{3/4})$. They preserve reflection.

For each $q\nmid N$, the critical class is missing by construction, and it is the unique preimage of its product value. At $q\mid N$ one entire admissible orbit is missing instead. Since value zero is absent, [the exact rank criterion](ResidueWindow.md) shows that rank fails everywhere. The [regular lift equivalence](ResidueWindow.md) shows that lift coverage fails throughout its required range. All these failures persist under passage to further subsets.

Partition the half interval $[0,1/2)$ into $\lceil L^{D+1}\rceil$ equal half-open cells and use the reflected cells on the other side. In every cell the full sample size is $\asymp M L^{-D-1}$ by (2) at order zero. By (11) and the $O(N^{3/4})$ further deletions, in each cell at least $0.515$ of the original sample remains for large $X$. In each left cell with original count $n_i$ keep any $\lfloor0.51n_i\rfloor$ remaining points, and retain their reflections on the right. This gives $M'=|S'|=(0.51+o(1))M$. Each interval has at most two incomplete cells. The count discrepancy after normalization is $O(L^{-D-1}+L^{D+1}/M)$, proving the last assertion. Only the value of $X$ needed for the argument grows with $D$.

For example, take $D\ge40$. The same position comparison as in [WindowSieve, Section 6](WindowSieve.md) applies to this subset. For the Riesz kernel use cutoff $L^{-12}$, giving a near-diagonal tail $O(L^{-4})$ and a discrepancy term $O(L^{6-D})$. For the log kernel the discrepancy cost is $O(L^{1-D})$. The norming and node implications, and the full-sample energy estimates with room in their numerical constants, are given in [PairEnergy](PairEnergy.md) and [Comparison](Comparison.md). The norming and capacity conclusions use the presence of a retained point in every interval of length $L^{-10}$, provided already by the cell construction. Taking the union with the exceptional sets in those estimates preserves the asserted size of the exceptional set.

There is an optional simultaneous strengthening. The construction in [WindowSieve, Theorem 2](WindowSieve.md) only uses reflection, membership in $S_N$ and the lower size bound on the starting set. Apply it inside this $S'$ with $\delta=0.01$ and with all position intervals among its tests. The final size still exceeds $M/2$, and the previous missing classes stay absent. One can thus additionally impose the window deficits of that theorem on a chosen block.

## 7. Verification scope

[PacketModel.lean](PacketModel.lean) proves the finite injection into geometric triples, the four-prime bound for the enlarged fixed band, the finite inclusion-exclusion identity, the strict $0.517$ bound from $J_3\le 1/6$, the exact classification of rough complements using the prime-factor multiplicity sum, the sign decomposition and the implication from the proposed surplus to a lower bound for $M$. [ResidueWindow.lean](ResidueWindow.lean) proves the cardinality criterion for rank and the regular lifting equivalence used in Section 6. Neither file formalizes the quoted Gowers estimates, the analytic estimates, or any all-target asymptotic statement.

[verify_packets.py](verify_packets.py) checks the finite identities, prime patterns, the gap counts, the complete quadratic shift permutations and an explicit reflected-subset example using only the Python standard library. Numerical examples alone give no estimate for the number or location of exceptional targets.

Original text released under the [Apache License 2.0](https://www.apache.org/licenses/LICENSE-2.0).
