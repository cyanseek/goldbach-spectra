# Relative determinants and logarithmic potentials of Goldbach summands

## Results

For even $N$, let $S_N$ consist of the integers $1\le p<N$ for which both $p$ and $N-p$ are prime. Count both orientations and count the midpoint once. Put $L=\log N$, $M=|S_N|$ and $x_p=p/N$. When $M>0$, write $\mu=M^{-1}\sum_{p\in S_N}\delta_{x_p}$ and let $\lambda$ be Lebesgue measure on $[0,1]$. For $d\ge1$ set

$$
G_d=\left(\sum_{p\in S_N} x_p^{i+j}\right)_{0\le i,j<d},\qquad
H_d=\left(\frac1{i+j+1}\right)_{0\le i,j<d},\qquad
R_d=\frac{\det G_d}{M^d\det H_d}.
$$

**An unconditional almost-all formula.** Fix $A,B>0$. For all sufficiently large $X$, outside a single set of $O_{A,B}(X(\log X)^{-A})$ even integers in $[X,2X]$, we have $M>0$, $R_d>0$ and simultaneously for $1\le d\le L^B$

$$
\boxed{\displaystyle
\log R_d =
\frac{4d(h_{2d}-h_d)-2d}{L}
+ O_B\left(\frac{d(\log L)^2}{L^2}\right),\qquad
h_m=\sum_{k=1}^m\frac1k.}
\tag{1}
$$

Consequently $R_d=1+o(1)$ uniformly up to any $d=o(L)$, including the [relative Hankel minor task](https://www.goldbach.tech/?lang=en&lemma=L-goldbach-alpoge-research-hankel-relative-minor) range $d\le\log L$. For $d/L\to c>0$ the limit is $\exp((4\log 2-2)c)>1$. This identifies a limit to increasing the dimension while retaining relative error $o(1)$. The same exceptional set, chosen for a sufficiently large fixed $B$, works for the four further tasks linked below. Its size bound permits exceptions at arbitrarily large $N$.

**Two pointwise implications.** Suppose the following [mesoscopic log-potential bound](https://www.goldbach.tech/?lang=en&lemma=L-goldbach-alpoge-research-mesoscopic-log-potential) holds for a particular $N$ with $M>0$. Use $0\log 0=0$ and $\delta=1/N$.

$$
\sup_{0\le u\le1}|U_\delta(u)-I(u)|\le 8/L,\quad
U_\delta(u)=\int\log(|u-x|+\delta)\,d\mu(x),\quad
I(u)=u\log u+(1-u)\log(1-u)-1.
\tag{2}
$$

1. The relative determinant tends to 1 uniformly for $d=o(L^{1/3})$ along such $N$. A finite bound is given in (4).
2. The [moment direction floor](https://www.goldbach.tech/?lang=en&lemma=L-goldbach-alpoge-research-moment-direction-floor) holds whenever $L\ge200$ and $1\le d\le L^2/40000$, hence over its full range $d\le L$ for sufficiently large $N$. For every real coefficient vector $a$,
$$
\int\left|\sum_{i=0}^{d-1}a_i x^i\right|^2 d\mu(x)
\ \ge\ 100^{-d}\sum_{i=0}^{d-1}a_i^2.
\tag{3}
$$

In the original tasks, when $M=0$ each bound above is read after clearing its factor of $M$ or $M^d$ and is then automatic. Thus the implications preserve the exact empty-set convention. They do not force a Goldbach representation. Both implications work for any probability measure on $[0,1]$ satisfying (2). Section 3 gives a sharp obstruction in order of magnitude for (3).

**A formalized implication.** The separate Lean 4 file proves that the [polynomial norming task](https://www.goldbach.tech/?lang=en&lemma=L-goldbach-alpoge-research-polynomial-norming-set) implies the [Fekete capacity task](https://www.goldbach.tech/?lang=en&lemma=L-goldbach-alpoge-research-fekete-reflected-capacity). In fact loss 2 through degree $d-1$ suffices for a set of size $d$. The determinant and exceptional-set estimates are analytic proofs.

Run `python -B verify.py` with Python 3.10 or higher for [exact finite checks](verify.py) of the coefficients and capacity bounds. The script uses the standard library.

## 1. Comparing the same polynomial space in two metrics

Changing the basis of polynomials of degree below $d$ multiplies both Gram determinants by the same squared determinant. In a $\lambda$-orthonormal basis $p_i$ we therefore have $R_d=\det(I_d+E)$, where
$E_{ij}=\int p_i p_j\,d(\mu-\lambda)$. This removes the poor conditioning of the monomial Gram matrix. We use the elementary estimate

$$
\left|\log\det(I_d+E)-\operatorname{tr}E\right|\le \|E\|_F^2
\quad\text{if } E=E^{\mathsf T},\quad \|E\|_{\rm op}\le1/2.
$$

Indeed $|\log(1+t)-t|\le t^2$ for $|t|\le1/2$. We will control a finite collection of entries using (2), and the whole quadratic form using a short-interval prime estimate.

Take $p_j(x)=\sqrt{2j+1}\,P_j(2x-1)$ with $P_j$ the usual Legendre polynomial. We recall two elementary facts. The shifted polynomial is $(j!)^{-1}(d/dx)^j[x^j(x-1)^j]$. Integrating by parts $j$ times gives orthogonality to every lower degree and squared norm $\binom{2j}{j}\int_0^1 x^j(1-x)^j dx=1/(2j+1)$. Its cosine expansion at $x=(1+\cos\theta)/2$ has nonnegative coefficients summing to 1. Indeed the generating series for $P_j(\cos\theta)$ is

$$
(1-2z\cos\theta+z^2)^{-1/2}
=(1-ze^{i\theta})^{-1/2}(1-ze^{-i\theta})^{-1/2}.
$$

The series identity also follows by expanding the left side at $2x-1$ as $(1+z)^{-1}(1-4xz/(1+z)^2)^{-1/2}$ and comparing the coefficient of $z^j$ with the derivative formula. The two factors on the right give nonnegative Fourier coefficients. Taking $\theta=0$ gives the sum. In particular $|P_j|\le1$ on $[-1,1]$.

## 2. Turning regularized potentials into relative volumes

Let $T_k(\cos\theta)=\cos(k\theta)$, $u=(1+\cos\theta)/2$, and $x=(1+\cos\phi)/2$. For $k\ge1$,

$$
\frac1\pi\int_0^\pi \log |u-x|\,\cos(k\theta)\,d\theta
=-\frac{T_k(2x-1)}{k}.
$$

Use $|u-x|=|\sin((\theta+\phi)/2)\sin((\theta-\phi)/2)|$ and expand each $\log|1-r e^{it}|=-\sum_{j\ge1}r^j\cos(jt)/j$ before letting $r\uparrow1$. For $r\ge1/2$, the absolute values of the logarithms are dominated by a constant plus $|\log|\sin(t/2)||$, an integrable function. This also justifies endpoint cases and integration in $x$ by the uniform integral bound after translation.

Since $|u-x|\ge|\theta-\phi|^2/\pi^2$, the mean absolute error from adding $\delta$ inside the logarithm is at most

$$
\pi^{-1}\int_{\mathbb R}\log(1+\pi^2\delta/t^2)\,dt
=2\pi\sqrt{\delta}.
$$

The equality follows by integration by parts. As $I(u)=\int\log|u-x|\,d\lambda(x)$, (2) now gives
$|\int T_k(2x-1)\,d(\mu-\lambda)|\le k\eta$, with $\eta=8/L+2\pi/\sqrt N$. Products of two cosines expand as a positive average of two cosines, so the observation in Section 1 gives

$$
|E_{ij}|\le (i+j)\eta\sqrt{(2i+1)(2j+1)}.
$$

Consequently $\|E\|_F\le b=2(d-1)d^2\eta$ and $|\operatorname{tr}E|\le d(d-1)(4d+1)\eta/3$. When $b\le1/2$, the finite comparison is

$$
\boxed{\displaystyle |\log R_d|\le
d(d-1)(4d+1)\eta/3+b^2.}
\tag{4}
$$

This proves the first pointwise implication. The positivity of the cosine coefficients avoids any entrywise inversion of $H_d$.

## 3. A direction bound beyond the range of relative approximation

We first show that, under (2), for every $s\in[0,1]$ and $L\ge200$,

$$
\mu\{|x-s|\le e^{-L/2}\}\le 800/L^2.
\tag{5}
$$

Put $r=e^{-L/4}$, $R=\sqrt r$ and $m=\mu\{|x-s|\le R\}$. Since $I(s)\ge-1-\log2$, the lower bound $U_\delta(s)\ge-2$ and the upper bound $U_\delta(s)\le m(-L/8+\log 2)+\delta$ give $m\le32/L$.

Average $U_\delta(y)-U_\delta(s)$ over any interval of length $r$ in $[0,1]$ having $s$ as an endpoint. Its average is at most $16/L+2r(1-\log r)\le17/L$ by (2). For the modulus of $I$ integrate $|\log t|+|\log(1-t)|$ over a segment of length at most $r$. For the lower bound compare the logarithms for each $x$.

* The average of $\log(|y-x|+\delta)$ is at least $\log r-1-\log 2$, by translation, scaling and the minimum of the uniform log potential. If $|x-s|\le r^2$, the gain relative to $\log(|s-x|+\delta)$ is at least $L/4-1-2\log 2\ge L/5$.
* For $r^2<|x-s|\le2r$ the loss is at most $1+\log 6<4$. For $2r<|x-s|\le R$ the loss is at most $\log 2$, by the triangle inequality.
* For $|x-s|>R$ the loss is at most $-\log(1-r/R)\le2R$.

Combining gives $(L/5)\mu\{|x-s|\le r^2\}\le17/L+4m+2R$, proving (5).

Let $P$ be a nonzero real polynomial of degree $n<d$ with coefficient vector $a$ and complex roots $z_j$ counted with multiplicity. Write $s_j=\min(1,|z_j|)$. The coefficient $\ell^1$ bound from expanding the product and the reverse triangle inequality show that

$$
|P(x)|/\|a\|_2\ \ge\ \prod_{j=1}^n\frac{|x-z_j|}{1+|z_j|}
\ \ge\ \prod_{j=1}^n\frac{|x-s_j|}{1+s_j},\qquad 0\le x\le1.
$$

For $|z_j|\ge1$ use that $(t-x)/(1+t)$ increases for $t\ge1$. Remove the $n$ intervals of radius $r^2$ around the $s_j$. The residual set $F$ has mass $g\ge1-800n/L^2\ge0.98$ if $d\le L^2/40000$. Define the nonpositive functions

$$
f_s(x)=\log\frac{|x-s|+\delta}{(1+s)(1+\delta)}.
$$

By (2), $\int f_s\,d\mu\ge -K-8/L-\delta$, where $K=1+\log3+1/18$. Indeed the convexity bound $I(s)\ge-1-\log2+2(s-1/2)^2$ follows from $I''\ge4$. Use the tangent upper bound $\log(1+s)\le\log(3/2)+2(s-1/2)/3$ and maximize the resulting quadratic. On $F$, for each $s=s_j$,

$$
\log\frac{|x-s|}{1+s}\ge f_s(x)-r^2,
$$

because $\delta/r^2=r^2$. Discarding $F^c$ can only increase the unnormalized integral of $f_s$. Hence the mean log cost per root on $F$ is bounded by $(K+8/L+\delta)/g+r^2<2.25<\log10$. Jensen's inequality on the conditional probability measure gives

$$
\int |P|^2\,d\mu\ge g\,e^{-4.5n}\|a\|_2^2\ \ge\ 100^{-d}\|a\|_2^2.
$$

This proves (3), including constant polynomials. The zero polynomial is immediate.

**Why the order $L^2$ is a genuine limit for this input.** The following sets are artificial, with no primality condition. Take $m=2\lfloor L^2/4\rfloor$ midpoint nodes $(j+1/2)/m$, $0\le j<m$. Round the lower half to the nearest multiples of $1/N$ and reflect to obtain the upper half. For large even $N$ they are distinct, inside $(0,1)$ and symmetric. Their empirical measure has distribution function within $1/(2m)+1/N$ of uniform. For each $u$ clip $\log(|u-x|+\delta)$ from below at $-\log m$. The clipped function has total variation at most $2\log m+2\delta$. Integration by parts bounds its sampling error by $O((\log m)/m)$. Undoing the clipping costs $O(1/m)$ in the continuum by integrating $-\log(m|u-x|)$ over $|u-x|<1/m$, and at most $3L/m$ in the sample since at most three rounded nodes are this close. Replacing the continuum regularized kernel by the true one costs $O(\delta(1+L))$ by direct integration. The total error is at most $(6+o(1))/L<8/L$. Yet a nonzero polynomial of degree $m$ vanishes at every node. Thus (3) can fail at $d=m+1$, even though (2) holds. These same sets fail the norming and capacity conclusions at their full prescribed degrees. No assertion about actual exceptions among primes follows from this example.

## 4. A common exceptional set from a published binary mean value

Use Karin Halupczok, [Goldbach's problem with primes in arithmetic progressions and in short intervals](https://doi.org/10.5802/jtnb.839), *Journal de Théorie des Nombres de Bordeaux* 25 (2013), 331–351, [Theorem 2.2, equation (2.4)](https://jtnb.centre-mersenne.org/item/10.5802/jtnb.839.pdf#page=9). We need only $Q_2=1$ with no congruence restriction. Write

$$
\mathfrak S(N)=2\prod_{\ell>2\ {\rm prime}}\left(1-\frac{1}{(\ell-1)^2}\right)
\prod_{\substack{\ell\mid N\\\ell>2\ {\rm prime}}}\frac{\ell-1}{\ell-2}.
$$

This is at least 1, since replacing the first product by the product over all integers $\ell\ge3$ gives $1/2$ by telescoping. For $J=(V,V+Y]$ put $W_N(J)=\sum_{p\in S_N\cap J}\log p\log(N-p)$. The cited estimate specializes to

$$
\sum_{U<k\le U+Y} |W_{2k}(J)-Y\mathfrak S(2k)|\ll_D Y^2(\log Y)^{-D}
\tag{6}
$$

for any fixed $D>0$ in the range used here. Specifically $U\asymp X$, $Y=\lfloor X/(\log X)^K\rfloor$, $Y\le V\le 2U-Y$, for a fixed $K>0$. These satisfy $U^{2/3+1/12}\ll Y\le U$ and $1\ll YV^{-1/2}(\log Y)^{-B(D)}$. The paper denotes the half-open interval $(V,V+Y]$ by square brackets. Its (1.1)–(1.2) give precisely the singular series above at modulus 1.

Choose $K>10B+40$ and $D>A+3K+5$. Cover $X/2\le k\le X$ by $O((\log X)^K)$ consecutive intervals $(U,U+Y]$, starting just below $X/2$. For each such interval use all cells $(jY,(j+1)Y]$ with $j\ge1$ and $(j+1)Y\le2U$. By (6), at most $O_D(Y(\log X)^{K-D})$ values of $k$ in one interval fail the bound $|W_{2k}(J)-Y\mathfrak S(2k)|\le Y(\log X)^{-K}$ for one fixed cell. Sum over all interval and cell combinations. The union contains $O_{A,B}(X(\log X)^{-A})$ exceptions. The uncovered edges at each $N=2k$ have combined length $O(Y)$, since $0<N-2U\le2Y$.

On the retained integers compare two measures. The first is the weighted empirical measure

$$
\nu=\frac{1}{N\mathfrak S(N)}\sum_{p\in S_N}\log p\log(N-p)\,\delta_{x_p}.
$$

On full cells it has the uniform mass up to relative error $O_B(L^{-K})$. For an arbitrary interval the two partial cells and both uncovered edges cost $O_B(L^{2-K})$ by the trivial bound $\log p\log(N-p)\le L^2$ and $\mathfrak S(N)\ge1$. In particular $\nu$ has mass $1+O_B(L^{2-K})$. This already gives $M>0$. Every complete cell has a point, so every $u\in[0,1]$ is within $O_B(L^{-K})$ of a sample.

For a real polynomial $P$ of degree $n$, write $P((1+\cos\theta)/2)$ as a cosine sum. Its coefficients have absolute value at most $2\|P\|_\infty$ by orthogonality. Differentiating and using $|\sin(k\theta)|\le k|\sin\theta|$ gives $\|P'\|_\infty\le4\sum_{k=1}^n k^2\|P\|_\infty$. Hence for $n\le L^3$ the value at a nearest sample differs from the maximum absolute value by at most $O_B(L^{9-K})\|P\|_\infty$. This proves the norming task with its prescribed $1+1/L$ and, by the formalized implication, the capacity task on this same set of integers.

To remove the weights, put $a=L^{-K}$, $D_L=[a,1-a]$ and

$$
w(x)=\frac{\mathbf1_{D_L}(x)}{(1+\log x/L)(1+\log(1-x)/L)},\qquad
Z=\int w\,d\lambda.
$$

Take $w=0$ off $D_L$. On this interval $w=1+O_K(\log L/L)$ and its total variation, including the two jumps, is bounded independently of $N$ for fixed $K$. Indeed each reciprocal factor is monotone and bounded. For a bounded function $f$ of bounded variation, write $\|f\|_{\rm BV}=\|f\|_\infty+\mathrm{Var}(f)$. Integration by parts, or the decomposition of a bounded variation function into monotone functions and summation over level intervals, gives

$$
\frac{L^2}{N\mathfrak S(N)}\sum_{p\in S_N} f(x_p)
=\int f w\,d\lambda+O_K(L^{2-K}\|f\|_{\rm BV}).
\tag{7}
$$

Indeed inside $D_L$ the left side is $\int f w\,d\nu$, and outside $D_L$ there are at most $2Na+2$ sample points. In particular $ML^2/(N\mathfrak S(N))=Z+O_K(L^{2-K})$, and the normalized empirical mean is $\int fw\,d\lambda/Z+O_K(L^{2-K}\|f\|_{\rm BV})$.

Set $b(x)=-\log(x(1-x))-2$, of mean zero. Taylor expansion on $D_L$ gives

$$
Z=1+2/L+O_K((\log L)^2/L^2),\qquad
w(x)/Z=1+b(x)/L+O_K((\log L)^2/L^2)\quad (x\in D_L).
\tag{8}
$$

The tails of $1+|b|$ have integral $O_K(a\log L)$. For $f(x)=\log(|u-x|+\delta)$, uniformly in $u$, its variation norm is $O(L)$, its $L^2(\lambda)$ norm is at most $2+o(1)$ by $\int_0^1\log^2t\,dt=2$, and $\|b\|_{L^2(\lambda)}\le2\sqrt 2$ by centering and the triangle inequality. The discarded endpoints cost $O_K(La\log L)$ and the integral of $f$ differs from $I(u)$ by $O(\delta(1+L))$. Thus (7)–(8) give the left side of (2) at most $(4\sqrt2+o(1))/L$. This establishes both (2) and (3) off the same exceptional set.

## 5. The first correction to the relative determinant

Use any polynomial $P$ with real coefficients of degree below $d$ and $\int P^2\,d\lambda=1$. The basis from Section 1 and Cauchy–Schwarz give $\|P\|_\infty\le(\sum_{j<d}(2j+1))^{1/2}=d$. The derivative bound in Section 4 gives $\|P^2\|_{\rm BV}=O(d^5)$. Applying (7) and (8) to $P^2$, with the discarded tails bounded by $O_K(d^2 a\log L)$, yields uniformly for $1\le d\le L^B$

$$
\int P^2\,d\mu=1+\frac1L\int b P^2\,d\lambda
+O_B((\log L)^2/L^2).
$$

Here $K$ may be taken to be $\lceil 10B+41\rceil$ and the threshold for $X$ may depend on $A,B$. The constants from (6) only affect that threshold, since the exceptional set was defined by a pointwise error threshold on the cells. Also $|\int b P^2\,d\lambda|\ll_B\log L$, by the same truncation. With $T_{ij}=\int b\,p_i p_j\,d\lambda$, the quadratic form estimate is an operator norm bound

$$
\|E-T/L\|_{\rm op}\ll_B(\log L)^2/L^2,\qquad
\|E\|_{\rm op}\ll_B\log L/L.
$$

In particular $G_d$ is positive definite throughout the stated range. The log determinant estimate in Section 1 now gives

$$
\log R_d=L^{-1}\operatorname{tr}T+O_B(d(\log L)^2/L^2).
$$

To compute the trace, use a real parameter $s>-1$ and the Gram matrix $H_d(s)=(1/(1+i+j+s))$ of the monomials under $x^s\,dx$. A constant basis change cancels in the logarithmic derivative, so at $s=0$

$$
\sum_{j<d}\int p_j(x)^2\log x\,dx
=\frac{d}{ds}\log\det H_d(s)\bigg|_{s=0}
=-\sum_{i,j<d}\frac1{1+i+j}.
$$

All integrals here are on $[0,1]$. The derivative commutes with integration by domination by a constant times $x^{-1/2}|\log x|$ for fixed $d$. The last equality follows from Cauchy's determinant formula

$$
\det H_d(s)=\frac{\prod_{0\le i<j<d}(j-i)^2}{\prod_{0\le i,j<d}(1+i+j+s)}.
$$

Reflection $x\mapsto1-x$ preserves the polynomial space and its uniform metric. Hence $\log(1-x)$ has the same trace as $\log x$. Counting pairs with fixed $i+j$ gives $\sum_{i,j<d}(1+i+j)^{-1}=2d(h_{2d}-h_d)$. Subtracting the normalization contribution $2d$ yields (1). At $d=1$ it gives zero as required by the exact identity $R_1=1$. This subtraction matters at $d\asymp L$.

One other consequence of (7)–(8) checks the normalization at fixed degree. Using $f(x)=x(1-x)$ gives $\int f\,d\lambda=1/6$ and $\int fb\,d\lambda=-1/18$. Consequently $L(3-18\int f\,d\mu)=1+O_B((\log L)^2/L)$ off the same exceptional set. This is the [product first correction](https://www.goldbach.tech/?lang=en&lemma=L-goldbach-alpoge-probe-product-first-correction) with the same caveat about exceptions.

## 6. Relation to synthetic arithmetic cohomology

The motivation comes from OpenAI's 25 December 2026 preprints, read at revision [0364b3e](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15). The statements here are consequences of polynomial analysis and the binary mean value (6). No BSD theorem supplies (2), (6) or an all-even count.

* [I, Theorems 1.3 and 2.8](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/paper.pdf) express a two-axis Euler characteristic as adjusted widths minus zero energy. The many-axis determinant is asserted under a forest condition. The matrices here are generally dense. We recover their entries by testing a potential at individual frequencies, then bound every cycle of length at least two in the logarithmic expansion by a squared matrix norm.
* [II, Theorem 1.5](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-II-Comparison-to-Galois-cohomology-December-25-2026/paper.pdf) compares localization diagrams and distinguishes the degree range with an isomorphism from a boundary degree with only an injection. Our restriction map sends a polynomial to its values on the actual prime summands. Its possible kernel is precisely the obstruction to positive definite Gram matrices. Section 3 shows how much injectivity can be obtained from a regularized potential, with an example where more is impossible from this input alone.
* [III, Theorems 1.1–1.2](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-III-Periods-heights-and-regulators-December-25-2026/paper.pdf) compare volumes after fixing common data and separating the divergent terms. Here two metrics on exactly the same polynomial space permit a common orthonormalization. The log determinant has a computable first-order discrepancy even for asymptotically uniform samples.
* [IV, Theorems 1.2–1.3](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-IV-L-functions-of-abelian-varieties-December-25-2026/paper.pdf) distinguish a relative comparison from proving that the remaining absolute discrepancy vanishes. Here the local factor $\mathfrak S(N)$ cancels upon normalization. The relative statements have no information when $M=0$. We reintroduce the absolute mass only through the arithmetic estimate (7), which leaves an exceptional set.

The specific determinant expansion and the pointwise polynomial comparisons above have not been checked for priority. They are mathematical support for the linked questions. The [norming-to-capacity implication](Capacity.lean) and [two further profile implications](Profiles.md) have Lean proofs. The determinant and exceptional-set estimates above are proved on paper.

Original text released under the [Apache License 2.0](https://www.apache.org/licenses/LICENSE-2.0).
