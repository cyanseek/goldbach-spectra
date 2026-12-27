# A joint Erdős–Kac law inside Goldbach representations

For even $N\in[X,2X]$ let
$$
 S_N=\{1\le x<N:x,\ N-x\text{ prime}\},\qquad L=\log X,\quad \ell=\log L.
$$
Count both orientations. Write $\Omega$ for the number of prime factors with multiplicity, set $\Omega(1)=0$ and use $\Omega(0)=0$ at a zero of a shifted argument. The latter convention affects at most a bounded number of points.

## 1. Statement

Fix finite lists of nonzero integers $h_1,\ldots,h_r$ and $k_1,\ldots,k_s$, with no repetitions within either list. Take any $A,D,T>0$. Outside $O(X/L^A)$ even targets there is a simultaneous normal limit on **all** intervals $I\subset[0,1]$ with $|I|\ge L^{-D}$. Namely, choose $x$ uniformly among $x\in S_N$ with $x/N\in I$. This set has size
$$
 (1+o(1))\,|I| N\mathfrak S(N)/(\log N)^2,
$$
with $\mathfrak S(N)$ the binary singular series of [Contact, Section 2](Contact.md). Form the vector
$$
 Z(x)=\left(
 \left(\frac{\Omega(|x+h_i|)-\ell}{\sqrt\ell}\right)_{i=1}^r,
 \left(\frac{\Omega(|N-x+k_j|)-\ell}{\sqrt\ell}\right)_{j=1}^s
 \right).
$$
Then
$$
 \sup_{|t_i|\le T}
 \left|\mathbb E\exp(i\,t\cdot Z)-\exp(-\|t\|_2^2/2)\right|=o(1).
 \tag{1}
$$
All implied constants may depend on the fixed data. The same statement holds with distinct-prime counts in any selection of coordinates.

Taking both lists equal to $(-1)$, $I=[0,1]$ and $t=(u/\sqrt2,-u/\sqrt2)$ yields the [reflected Kac difference](https://www.goldbach.tech/?lang=en&lemma=L-goldbach-alpoge-research-reflected-kac-difference) with its full range $|u|\le2$ and any fixed tolerance, outside the stated exceptional set. The centering cancels and replacing $\log\log X$ in the scale by $\log\log N$ amounts to a dilation $1+o(1)$ of the argument, covered by the compact uniformity. A shift zero cannot be included because both unshifted endpoints are themselves prime.

Only published inputs on primes are needed. The key is to sum the Fourier approximation errors for single primes **before** convolving the two endpoints. This avoids asking for an approximation in every moving residue class at large modulus.

## 2. A weighted transfer for divisor events at both endpoints

Fix an even positive integer $K$ and a sufficiently large error exponent $E$ in terms of $K,A,D$. Write $e(u)=\exp(2\pi i u)$ and $\lambda(n)=(\log n)\mathbf1_{\{n\ \mathrm{prime}\}}$, set to zero at 1. We use Xuancheng Shao and Joni Teräväinen, [*The Bombieri–Vinogradov theorem for nilsequences*, Corollary 1.9, p. 5](https://arxiv.org/pdf/2006.05954#page=5), [published paper](https://doi.org/10.19086/da.29048). With $s=1$, $\varepsilon=1/8$, $x=2X$ there, let
$$
 w=(\log(2X))^C,\quad W=\prod_{p\le w}p,\quad C_w=W/\varphi(W),\quad
 \Lambda_w(n)=C_w\mathbf1_{(n,W)=1}.
$$
Here $C>0$ is the cutoff exponent furnished by the corollary with error exponent $E+10$. With $\Lambda$ the von Mangoldt function, the exact input we need is
$$
 \sum_{\substack{d\le X^{1/10}\\ (d,W)=1}}\ \max_{(a,d)=1}\ \sup_{\alpha\in\mathbb R}
 \left|\sum_{\substack{n\le2X\\n\equiv a\bmod d}}
 \left(\Lambda(n)-\frac{d}{\varphi(d)}\Lambda_w(n)\right)e(\alpha n)\right|
 \ll X L^{-E-10}.
 \tag{2}
$$
Indeed $dW/\varphi(dW)=C_w d/\varphi(d)$ on these moduli. We retain that extra factor in the comparison.

Choose
$$
 z=L^{C+10},\qquad y=X^{1/(20K)},\qquad
 \mathcal P=\{p:z<p\le y,\ p\ \mathrm{prime}\},\qquad
 \mu=\sum_{p\in\mathcal P}1/p .
$$
Then $\mu=\ell+O_{K,C}(\log\ell)$. The upper estimate $\sum_{p\le v}1/p\le\log\log v+O(1)$ was proved in [Contact, Section 4](Contact.md). For the reverse inequality bound the harmonic sum through $v$ by $\prod_{p\le v}(1-1/p)^{-1}$, take logarithms and use the convergence of $\sum p^{-2}$.

For each left shift $h$ write
$$
 D_h(n)=\sum_{p\in\mathcal P}\mathbf1_{p\mid n+h}.
$$
For nonnegative integers $a_i$ with $\sum a_i\le K$ expand
$$
 F(n)=\prod_i(D_{h_i}(n)-\ell)^{a_i}
      =\sum_{d,b}c_{d,b}\,\mathbf1_{n\equiv b\bmod d}.
 \tag{3}
$$
Choose a prime or the constant term at each labelled position in the expansion. The distinct chosen primes have squarefree product $d\le X^{1/20}$. For large $X$ each is coprime to every shift and to every nonzero difference of shifts within the list. Thus each compatible assignment gives one reduced class by the Chinese remainder theorem. The empty product gives modulus one. For each $d$, the sum of absolute coefficients over classes is $O_K((1+\ell)^K)$ since at most $K$ distinct primes of $d$ and one constant are available at each position. Define
$$
 F^*(n)=\sum_{d,b}c_{d,b}\frac d{\varphi(d)}\,\mathbf1_{n\equiv b\bmod d}.
$$

Restrict $n$ to $[H_0,2X]$ for a fixed integer $H_0$ larger than 2 plus the absolute values of all shifts. There $|F|+|F^*|\ll_K L^K$, from the expansion in absolute values and the bound $D_h(n)\ll L$. In applying (2) we may first sum the coefficients, then remove $n<H_0$ at cost $O(X^{1/20}(1+\ell)^{K+1})$ by the coefficient bound and $C_w\ll_C\ell$. Removing prime powers of exponent at least two costs $O_K(X^{1/2}L^{K+2})$. It follows that the Fourier transform of
$$
 f-f^*=\mathbf1_{[H_0,2X]}(\lambda F-\Lambda_w F^*)
$$
has supremum $O(XL^{-E-2})$. We may further restrict this difference to any fixed interval in $[H_0,2X]$ at cost $O(L)$ in the bound, by convolution with the interval transform, whose integral of the absolute value is $O(L)$ by the geometric sum estimate.

Make the analogous definitions $G,G^*,g,g^*$ with the right shifts. We use exponents with total degree at most $K$ across the two lists. The four functions $f,f^*,g,g^*$ have squared $\ell^2$ norms $O_K(X L^{2K+2})$. Here $f,f^*$ may use the additional interval restriction. By Parseval on the unit circle,
$$
 \sum_N |(f*g)(N)-(f^*\ast g^*)(N)|^2
 \ll_K X^3 L^{2K+2-2E}.
 \tag{4}
$$
Indeed telescope, bounding one transform in supremum norm and integrating the squared modulus of the other. The same argument includes total degree zero.

For interval uniformity take a grid in $[0,2X]$ with spacing $XL^{-B}$, $B>2K+D+20$. There are $O(L^{2B})$ pairs of grid endpoints. From (4) on these intervals simultaneously, the error at each target is $O(XL^{-D-5})$ outside $O(X/L^{A+1})$ targets, by choosing $E>A+2B+2K+2D+30$ at the start. Rounding endpoints back costs $O((XL^{-B}+1)L^{2K+2})$. A finite union includes all the indicated exponents. This allows intervals that depend on $N$.

## 3. Independent local variables

Intersect $NI$ with $[H_0,N-H_0]$, an interval of length $Y=N|I|+O(1)\gg XL^{-D}$. The two model weights $\Lambda_w(x)\Lambda_w(N-x)$ give the density
$$
 \mathfrak S_w(N)=C_w^2\prod_{p\le w}\left(1-\frac{2-\mathbf1_{p\mid N}}p\right)\ge1.
$$
The lower bound follows by the telescoping comparison in [Contact](Contact.md). On any specified class modulo $m$ with $(m,W)=1$ their sum is
$$
 \frac{Y\mathfrak S_w(N)}m+
 O_{C,R}\big((Y/m)L^{-R}+\exp(O_{C,R}((\log L)^2))\big)
 \tag{5}
$$
for any fixed $R>0$. For completeness, truncate inclusion-exclusion on the forbidden classes at consecutive odd and even orders around $\lceil\log L\rceil$. The model width is bounded by $(2\sum_{p\le w}1/p)^j/j!$ at the higher order $j$, smaller than any fixed negative power of $L$. The CRT rounding errors sum to at most $(1+2w)^{j+1}$. Both bounds allow the factor $C_w^2$.

Apply (5) to products of the expansions for $F^*(x),G^*(N-x)$, with $m=[d,d']$ the least common multiple of the two moduli. Incompatible congruences give zero on both sides. The total absolute rounding error is $X^{1/10+o(1)}$. The total coefficient mass **weighted by $1/m$** is $O_K((1+\ell)^K)$. Indeed, partition the at most $K$ nonconstant positions into blocks of equal primes. Each block contributes at most $\sum_{p\in\mathcal P}1/p=\mu$, and each constant position contributes $\ell$. There are only boundedly many partitions and the two extra totient factors together are $1+O_K(1/z)$. Thus the total error in applying (5) is $o(Y)$, and suppressing the extra totient factors in its main term costs at most
$$
 O_K(Y\mathfrak S_w(N)(1+\ell)^K/z)=o(Y\mathfrak S_w(N)).
$$

After division by $Y\mathfrak S_w(N)$ the main term is an exact elementary probability model. Take independent uniform $U_p\bmod p$ for $p\in\mathcal P$. The indicator for a left position of shift $h_i$ tests $U_p=-h_i$, and a right position of shift $k_j$ tests $U_p=N+k_j$. Distinct primes are independent. Two different positions with the same shift on the same side use the same indicator when they choose the same prime. Both this model and the model with a separate independent Bernoulli variable of mean $1/p$ for every coordinate and prime therefore agree on all monomials having each prime confined to one coordinate.

For a block in which at least two coordinates use $p$, the independent Bernoulli model has probability at most $p^{-2}$. The uniform-residue model has probability zero unless $p$ divides one of the nonzero integers $N+h_i+k_j$, and even then the probability is at most $1/p$. These integers have $O(L)$ distinct prime divisors in total. By the same partition bound, the sum of the absolute differences between the two moment expansions is
$$
 O_K\left((1+\ell)^K
 \left(\sum_{p>z}p^{-2}+\sum_{i,j}\sum_{\substack{p>z\\p\mid N+h_i+k_j}}p^{-1}\right)\right)
 =o(1).
$$

Thus (4)–(5), including the zeroth moment for normalization, prove convergence of the mixed moments of the variables $(D_h-\ell)/\sqrt\ell$ through degree $K$, **under the logarithmically weighted sample measure**, to those of independent standard normal variables. To check the limit in one coordinate, first center at $\mu$. In any moment of order $j$ of the sum of independent centered Bernoulli variables, singleton blocks vanish. A block of size at least two has absolute expectation at most $1/p$, so partitions with fewer than $j/2$ blocks contribute $o(\ell^{j/2})$. For even $j$ every pairing contributes $(1+o(1))\ell^{j/2}$, since $\sum_{p\in\mathcal P}(1/p-1/p^2)\sim\ell$ and repeated primes among the pairs contribute $o(\ell^{j/2})$. The number of pairings is $j!/(2^{j/2}(j/2)!)$. Changing the center from $\mu$ to $\ell$ costs $o(\sqrt\ell)$. Independence gives the claimed mixed moments. Normalizing by the model mass in this step avoids any requirement on the rate of convergence of $\mathfrak S_w$ to $\mathfrak S$.

## 4. Restoring multiplicities and removing the weights

For fixed $T$ and a desired tolerance, first choose the even integer $K$ sufficiently large. Expand $\exp(i\,t\cdot Z)$ through degree $K-1$, initially with the truncated divisor variables from Section 3. For a real argument $v$ the absolute remainder is at most $|v|^K/K!$. By the even moment of the corresponding normal linear combination, the limiting bound for the expected remainder is at most
$$
 \frac{((r+s)T^2)^{K/2}}{2^{K/2}(K/2)!}.
$$
This tends to zero. The polynomial terms and the even moment bound are uniform in the box of arguments, by their finite mixed-moment expansions. The same remainder estimate applies to the normal characteristic function.

The interval statement of [Contact, Section 2](Contact.md), with sufficiently large fixed accuracy power, gives the asserted size of the sample. Indeed on the trimmed interval used there the logarithmic weight correction is uniformly $1+O_D(\ell/L)$ with the trimming exponent chosen in terms of $D$, and the omitted edges have negligible length. For the present bounded characteristic function the weighted and unweighted averages differ by $o(1)$ uniformly as well. Endpoints with $x$ or $N-x$ smaller than $XL^{-D-8}$ are negligible even with the logarithmic weights, by the lattice count. Elsewhere $\log x\log(N-x)=(\log N)^2(1+O_D(\ell/L))$. This restores the unweighted sample, including terms omitted by the fixed cutoff $H_0$.

We show that for each fixed nonzero shift $h$ the mean absolute error of replacing $\Omega(|x+h|)$ by $D_h(x)$ on $x\ge H_0$ is $O_{K,C,D}(1+\log\ell)=o(\sqrt\ell)$. In this comparison we continue to ignore the bounded number of endpoints below $H_0$, which affect a bounded characteristic function by $o(1)$. The same argument works for the reflected side with the reflected interval.

* Factors greater than $y$ contribute at most $O(K)$ with multiplicity, since $|x+h|\le3X$.
* For primes greater than $z$, excess multiplicity beyond the first costs $o(1)$ on average. For each prime power $p^j\le3X$, $j\ge2$, the interval count is at most $N|I|/p^j+1$. The sum of reciprocals here for $p>z$ is $O(1/z)$, and there are $O(\sqrt X L)$ powers. Divide by the sample size $\gg N|I|/L^2$.
* For $p\le z$ consider first the powers $p^j\le L^{B_1}$ with $B_1>C+20$. By [Contact (3)](Contact.md), with accuracy power larger than $B_1+D+10$, the conditional frequency of each required class is at most $3/p^j+O(L^{-B_1-5})$. Indeed $D_N(p^j)\ge p^j/3$ for even $N$. Summing gives $O(1+\log\ell)$. For larger powers of these primes the sum of reciprocals is at most $2z L^{-B_1}$ and there are $O(zL)$ powers through $3X$. The trivial interval bound again suffices.

The same estimates cover distinct-prime counts. The inequality $|\exp(iu)-\exp(iv)|\le|u-v|$ now controls the error in the characteristic function, uniformly on the prescribed compact box. This proves (1) for any specified tolerance. To put the $o(1)$ statement on one exceptional set, apply the proof at tolerances $1/j$, $j=1,2,\ldots$, with exponent $A+1$. Choose increasing thresholds tending to infinity above which the corresponding exceptional bound is at most $X/L^A$. Use the largest available $j$ at each $X$. No uniform estimate in the chosen moment order is needed.

## 5. Scope and finite checks

The assertions concern a common density-one set with arbitrarily strong logarithmic savings in the exceptional count. They leave the all-even question open. Independence here is for fluctuations on the square-root scale of $\log\log X$. It gives no conclusion about the parity of the number of factors.

[PrimeExpansion.lean](PrimeExpansion.lean) proves the local coincidence tests, the centered Bernoulli variance identity and the cancellation of the common centering in the reflected difference. [verify_kac.py](verify_kac.py) checks the CRT moment identity, the repeated-prime corrections and the normalizing factor in the sieve model on finite examples. It also computes the reflected cosine average for a finite Goldbach sample. The numerical illustration is separate from the limiting argument.

Original text released under the [Apache License 2.0](https://www.apache.org/licenses/LICENSE-2.0).
