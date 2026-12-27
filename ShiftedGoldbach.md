# A uniform Goldbach estimate with both a moving interval and a rational phase

*Research note, 27 December 2026.* The input is the Riemann hypothesis for Dirichlet $L$-functions, including $\zeta$. This note uses it through [OpenAI, *Artin holomorphy and positive interpolation*, Theorem 1.1](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Artin-holomorphy-and-positive-interpolation-December-25-2026/paper.pdf). It suffices to take the one-dimensional representations of cyclotomic extensions. Their Artin factors are the primitive Dirichlet functions of the inducing characters, including the factors at ramified primes in the usual Artin convention. The quantifier over all moduli matters here. We state this input explicitly, independent of the validation status of any external release.

The method starts from the exponential smoothing in [Pintz and Althöfer, §4](https://arxiv.org/pdf/2610.15559#page=5). The extra question is what happens to a *product of two differently translated spectra*. There are three operations to justify together. The rational parts of two overlapping arcs must match exactly. The remaining local factors must give the correct average even at primes dividing the target or at prime-power moduli. Finally the interval on which we count the first prime must be allowed to depend on the target. The argument gives a common exceptional set for polynomially many local tests.

The [companion note](Resonance.md) treats each real frequency and determines the sharp transition for using the rational main term below.

## 1. Statement

Write $e(t)=\exp(2\pi i t)$ and let $X$ be a large positive integer. All sums over $N$ below are over even $N\in[X,2X]$. For an interval $I\subset[0,N]$ put

$$
 B_N(I;\xi)=\sum_{\substack{p+p'=N\\ p\in I}}\log p\log p'\, e(\xi p),
$$

where $p,p'$ are primes and order matters. A midpoint is counted once. Write

$$
 \begin{aligned}
 \mathfrak S(N)&=2\prod_{\ell>2}\left(1-\frac1{(\ell-1)^2}\right)
 \prod_{\substack{\ell\mid N\\ \ell>2}}\frac{\ell-1}{\ell-2},\\
 \Omega_N(d)&=\{u\bmod d\colon\gcd(u(N-u),d)=1\},\\
 A_N(b/d)&=\frac1{|\Omega_N(d)|}\sum_{u\in\Omega_N(d)} e(bu/d).
 \end{aligned}
$$

Products in the singular series run over primes. Since $N$ is even the denominator of the last expression is positive. Reduction onto the admissible classes of a divisor has constant fibre size by the Chinese remainder theorem.

**Theorem 1.** For an absolute $C$ and uniformly in each integer $1\le d\le X^{1/4}$ and $b\in\mathbb Z$,

$$
 \sum_N \sup_{I\subset[0,N]}
 \left|B_N(I;b/d)-|I|\mathfrak S(N) A_N(b/d)\right|^2
 \ll X^{5/2}(\log X)^C. \tag{1}
$$

Here $|I|$ is length and the supremum is over intervals, with any endpoint convention. The frequency is fixed before summation. The interval is chosen separately for each $N$.

**Corollary 2.** Let $1\le D\le X^{1/4}$ and $0<\lambda\le1$. Except for

$$
 O\big(X^{1/2}(\log X)^C D^3\lambda^{-2}\big) \tag{2}
$$

targets, simultaneously for all $d\le D$, residues $a\bmod d$ and intervals $I\subset[0,N]$,

$$
 \left|\sum_{\substack{p+p'=N,\ p\in I\\p\equiv a\bmod d}}\log p\log p'
 -|I|\mathfrak S(N)\frac{\mathbf1_{a\in\Omega_N(d)}}{|\Omega_N(d)|}\right|
 \le\lambda X/d. \tag{3}
$$

For instance take $D=X^{1/8}$ and $\lambda=X^{-1/32}$. This leaves $O(X^{15/16}(\log X)^C)$ exceptional targets. On the others every admissible residue is populated in **every** interval of length at least $X^{63/64}$ with relative error $O(X^{-1/64})$. Indeed $\mathfrak S(N)\ge1$ by the telescoping comparison in [the local estimates](Contact.md), and $|\Omega_N(d)|\le d$. More generally any fixed modulus exponent below $1/6$ allows a positive saving in the exceptional count and an interval length $X^{1-c}$ with $c>0$.

To see (2), for fixed $d$ average the absolute errors in (1) over all $b\bmod d$, taking the interval supremum first. This controls every residue error by Fourier inversion. The square of this average is at most the average of the squares. Chebyshev's inequality at $\lambda X/d$ and summation of $d^2$ give (2). Summing (3) over a subset $E$ of residues costs at most $\lambda X|E|/d$.

## 2. A model on disjoint arcs

Use $F(\alpha)=\sum_{m\ge1}\Lambda(m)e^{-m/X}e(m\alpha)$ on the circle of length one. Let $P=\lfloor X^{1/4}/4\rfloor$. On $|\beta|\le P/X$ around a reduced rational $a/r\bmod1$ of denominator $r\le P$ put

$$
 V(a/r+\beta)=\frac{\mu(r)}{\varphi(r)}K(\beta),\qquad
 K(\beta)=\frac1{X^{-1}-2\pi i\beta}.
$$

The arcs are disjoint by rational spacing. Put $V=0$ elsewhere. With normalized Lebesgue measure,

$$
 \|F-V\|_\infty\ll X^{3/4}(\log X)^C,\qquad
 \|F\|_2^2+\|V\|_2^2\ll X(\log X)^C. \tag{4}
$$

Here and below $C$ may increase from line to line. For completeness we give the estimate underlying (4), retaining logarithms at the critical line. Compare [Pintz and Althöfer, Lemma 4](https://arxiv.org/pdf/2610.15559#page=6), which allows a power slack.

Take $r\le2\sqrt X$, $(a,r)=1$, $|\beta|\le 2/(r\sqrt X)$, $T=1+X|\beta|$, $z=K(\beta)^{-1}$. For any character modulo $r$, Mellin inversion and a shift from real part 2 to $\sigma=1/2+1/\log X$ give

$$
 \sum_{m\ge1}\chi(m)\Lambda(m)e^{-mz}
 =\frac{\mathbf1_{\chi\ {\rm principal}}}{z}
 +O\big(\sqrt{XT}(\log X)^C\big).
$$

Indeed the integrand is $-(L'/L)(s,\chi)\Gamma(s)z^{-s}$. The only crossed pole is at 1 for the principal character. On the new line the log derivative is $O(\log X\log^2(2r(2+|\Im s|)))$. One proof for primitive characters uses the partial fraction expansion of the completed function. At $2+it$ its real logarithmic derivative, with poles cleared, gives $\sum_\rho(1+(t-\Im\rho)^2)^{-1}\ll\log(2r(2+|t|))$ by the Euler product and Stirling. In this real-part identity the constant cancels by the functional equation and conjugation, or by evaluating the real derivative of the log modulus on the critical line away from zeros. Subtract the expansion at $2+it$ from the one at $\sigma+it$. Zeros with $|\Im\rho-t|\le1$ cost $O(\log X)$ each, and the rest have a summable inverse-square bound. The missing Euler factors for an imprimitive character cost $O(\log(2r))$. The same argument holds between the lines at large height, so the horizontal integrals vanish. Stirling gives
$$
 |\Gamma(\sigma+it) z^{-\sigma-it}|
 \ll (X/T)^\sigma(1+|t|)^{\sigma-1/2}
             \exp(-c|t|/T).
$$
Integration proves the asserted error. The argument is uniform since $rT\ll\sqrt X$.

On units modulo $r$, expand $e(am/r)$ into characters. By finite Parseval the sum of absolute values of the normalized coefficients is at most $\sqrt{\varphi(r)}$, and the principal coefficient is $\mu(r)/\varphi(r)$. Powers of primes dividing $r$ contribute $O((\log X)^2)$, by summing geometrically spaced arguments up to $X^2$ and bounding the exponential tail. Hence

$$
 F(a/r+\beta)=\frac{\mu(r)}{\varphi(r)}K(\beta)+O(X^{3/4}(\log X)^C).
$$

This applies throughout the selected arcs. Elsewhere use Dirichlet approximation with denominator at most $\lfloor\sqrt X\rfloor$. Either $r>P$ or $|\beta|>P/X$, so the main term is also $O((X/P)\log X)$ by $r/\varphi(r)\ll\log(2r)$. This proves the first half of (4). Parseval for $F$ and $X\sum_{r\le P}1/\varphi(r)\ll X(\log X)^2$ for the integral of $|V|^2$ prove the other half. The elementary bound on $r/\varphi(r)$ follows, for example, by comparing its Euler product with $\sum_{m\mid r}1/m$ at cost $\prod_p(1-p^{-2})^{-1}$.

## 3. Moving two arcs together

Assume $b/d$ reduced, including $0/1$. For $|k|\le P$ put $t=k/(4X)$ and $\xi=b/d+t$. By (4), translation invariance and Parseval,

$$
 \sum_N\left|\int_0^1
 (F(\alpha)F(\alpha+\xi)-V(\alpha)V(\alpha+\xi)) e(-N\alpha)\,d\alpha\right|^2
 \ll X^{5/2}(\log X)^C. \tag{5}
$$

Indeed split the integrand before the character as $(F-V)F(\cdot+\xi)+V(F-V)(\cdot+\xi)$ and put each difference in the supremum norm.

Two model arcs centered on $a/r$ and $a'/r'$ can contribute only if

$$
 \left\|a/r+b/d-a'/r'\right\|_{\mathbb R/\mathbb Z}
 \le 2P/X+|t|\le 9P/(4X)<1/(dP^2).
$$

Since the left side is either zero or at least $1/(drr')$, the centers match exactly modulo 1. If $u\in\mathbb Q/\mathbb Z$ has order $r$, write $c(u)=\mu(r)/\varphi(r)$ and $\operatorname{ord}(u)=r$. Put

$$
 J_P(N;b/d)=
 \sum_{\substack{u\in\mathbb Q/\mathbb Z\\
 \operatorname{ord}(u),\,\operatorname{ord}(u+b/d)\le P}}
 c(u)c(u+b/d)e(-Nu).
$$

For each matched pair use $\beta=\alpha-u$ as real coordinate about the first center. The integral is over $|\beta|,|\beta+t|\le P/X$. Extending to all real $\beta$ costs $O(X/P)$ before its arithmetic weight, since on the omitted part $|\beta|\ge3P/(4X)$ and $|\beta+t|\gg|\beta|$. By Cauchy–Schwarz, the sum of absolute arithmetic weights is bounded by $\sum_{r\le P}1/\varphi(r)\ll(\log X)^2$. The remaining integral is

$$
 \int_{\mathbb R}K(\beta)K(\beta+t)e(-N\beta)\,d\beta
 =e^{-N/X}\int_0^N e(tv)\,dv .
$$

This is Fourier inversion of the convolution of the two exponential densities on the positive half-line, the second twisted by $e(tv)$. Their transformed product is integrable. The exact coefficient of the true product is $e^{-N/X}\sum_{m=1}^{N-1}\Lambda(m)\Lambda(N-m)e(\xi m)$.

## 4. The local factors and the uniform tail

Let $J_\infty$ be the untruncated arithmetic sum. We prove

$$
 J_\infty(N;b/d)=\mathfrak S(N) A_N(b/d),\qquad
 |J_\infty-J_P|\ll P^{-1}(\log X)^C \tau(N)^2. \tag{6}
$$

Here $\tau$ counts positive divisors. Group the untruncated sum by the orders of the two rationals before taking the limit. These grouped terms will be absolutely summable. If $d$ is not squarefree both sums vanish, since a difference of two elements of squarefree order has squarefree order. The corresponding average also vanishes by summing over the lifts modulo a prime power $\ell^j$ exactly dividing $d$ with $j\ge2$.

Now let $d$ be squarefree. For each prime $\ell$ the local coefficient on $\mathbb Z/\ell\mathbb Z$ is $c_\ell(0)=1$ and $c_\ell(h)=-1/(\ell-1)$ for $h\ne0$. It is the normalized Fourier transform of $f_\ell(u)=\ell\mathbf1_{\ell\nmid u}/(\ell-1)$. Write $b/d=\sum_{\ell\mid d} b_\ell/\ell\bmod1$, where each $b_\ell$ is a unit, and put $b_\ell=0$ off $d$. Orthogonality gives

$$
 \sum_{h\bmod\ell}c_\ell(h)c_\ell(h+b_\ell)e(-Nh/\ell)
 =\frac1\ell\sum_{u\bmod\ell}f_\ell(N-u)f_\ell(u)e(b_\ell u/\ell).
$$

At $b_\ell=0$ this is the usual singular factor $\ell|\Omega_N(\ell)|/(\ell-1)^2$. At other places it acquires exactly the admissible average. Multiplication proves the main identity, subject to the convergence check below.

For the tail write the orders as $r=mh$, $r'=mh'$ with $(m,d)=1$ and $h,h'\mid d$. Outside $d$ the combined coefficient at squarefree $m$ is a Ramanujan sum divided by $\varphi(m)^2$, of magnitude at most $(m,N)/\varphi(m)^2$. For $1\le H\le P$,

$$
 \sum_{m>H}\frac{(m,N)}{\varphi(m)^2}
 \ll\frac{\tau(N)\log^2(2H)}H .
$$

Indeed on a dyadic block $U<m\le2U$ the sum of $(m,N)$ is at most $\sum_{g\mid N}g\lfloor2U/g\rfloor\le2U\tau(N)$. This also proves convergence. Bounding the entire series including $m=1$ gives the same tail estimate with $\log(2P)$ replacing $\log(2H)$ when $0<H<1$.

At a prime $\ell\mid d$ group the local coefficients into three types according as the local parts of the two orders are $(1,\ell)$, $(\ell,1)$ or $(\ell,\ell)$. The first two grouped absolute values equal $1/(\ell-1)$ each. The third is at most $(2+\ell\mathbf1_{\ell\mid N})/(\ell-1)^2$, since the sum of $e(-Nu/\ell)$ omits just two residues. **The truncation depends only on the types.** Thus cancellation within this last type is valid even for the tail. Weighting the types by their first local order gives an absolute sum at most
$$
 \frac{1+\ell}{\ell-1}+
 \frac{\ell(2+\ell\mathbf1_{\ell\mid N})}{(\ell-1)^2}
 \le (1+C_1/\ell)(1+\mathbf1_{\ell\mid N})
$$
with an absolute constant $C_1$. The bound is identical for the second local order. Multiplying over $\ell\mid d$ costs $O((\log X)^C\tau(N))$ since $\prod_{\ell\mid d}(1+C_1/\ell)\le(d/\varphi(d))^{C_1}$. Sum the bound for $m>P/h$ or $m>P/h'$ using these two weighted products. This proves (6). In particular no factor of $d$ is lost in the truncation.

We have $\sum_{N\le2X}\tau(N)^4\ll X(\log X)^{15}$. For example $(j+1)^4\le\binom{j+15}{15}$ follows by induction using the ratio of successive terms, so the fourth power is bounded by the ordered 16-fold divisor function. Sum over the first 15 factors by the harmonic series. Equations (5) and (6), and the bounded factor $e^{N/X}$, give
$$
 \sum_N\left|\sum_{p+p'=N}\log p\log p'\,e((b/d+t)p)
 -\mathfrak S(N)A_N(b/d)\int_0^N e(tv)\,dv\right|^2
 \ll X^{5/2}(\log X)^C. \tag{7}
$$
Dropping proper powers costs $O(\sqrt X(\log X)^3)$ per target by counting possible bases and exponents. This holds also when the original $b/d$ was not reduced, by reduction at the outset.

## 5. One error bound for all intervals

On the circle of circumference $4X$, convolve the indicator of $I$ with the Fejér kernel of order $P$ and normalized integral one. The resulting polynomial has frequencies $k/(4X)$ with $|k|<P$ and coefficients of absolute value at most $2/(1+|k|)$ independently of $I$. At distance $s$ from the closest endpoint its error is $O(\min(1,X/(Ps)))$, interpreted as $O(1)$ at $s=0$. Indeed integrate the tail of the normalized kernel using $\sin(\pi u)\ge 2u$ for $0\le u\le1/2$. Both the integral and the sum over integer points of this error are $O((X/P)\log X)$, uniformly for real endpoints.

The smoothing cost in (1) before squaring is therefore $O((X/P)(\log X)^C)$, since $\mathfrak S(N)\ll N/\varphi(N)\ll\log X$ and the prime weights are at most $\log^2(2X)$. The remaining supremum is bounded by the sum of the absolute errors in (7) with weights $2/(1+|k|)$. Minkowski's inequality loses only a logarithm in the norm. This proves (1) without counting the possible endpoints.

## 6. Consequences for central phases and odd characters

Here are precise comparisons with several public research questions. They are **almost-all-target** theorems. They do not establish the all-target quantifiers or the published numerical cutoffs of the questions. The input is global Dirichlet GRH. An assumption concerning just the divisors of a single $N$ does not justify the argument in Section 2.

Fix $A>0$. Outside one set of $O_A(\sqrt X(\log X)^{C_A})$ even targets we have, for $d=1,3$, uniformly for real or complex functions $g$ of bounded variation on $[0,1]$,

$$
 \begin{aligned}
 &\frac1N\sum_{\substack{1\le m<N,\ (m,N)=1\\m\equiv a\bmod d}}
  \Lambda(m)\Lambda(N-m)g(m/N)\\
 &\quad=\mathfrak S(N)\frac{\mathbf1_{a\in\Omega_N(d)}}{|\Omega_N(d)|}
          \int_0^1g(u)\,du
  +O_A\big((\|g\|_\infty+\operatorname{Var}g)(\log X)^{-A}\big).
 \end{aligned} \tag{8}
$$

Indeed use (3) with $D=3$, $\lambda=(\log X)^{-A}$ and partial summation, or integration of step functions and passage to the limit. Supremum over all interval conventions handles the one-sided values at jumps. Replacing primes by prime powers and imposing the coprimality restriction costs $O(X^{-1/2}(\log X)^3\|g\|_\infty)$, since a prime in a prime pair divides $N$ only at the midpoint. The same formula works for the prime weights alone. In particular the exceptional count is not multiplied by the number of windows or phases tested. The polynomial version (2) allows power savings in (8) with larger exceptional sets.

### Central mass, phase and shape

Write $L=\log N$, $k=\max(1,\lfloor L^2\rfloor)$ and $J=[3/8,5/8]$. The following evaluations have error $O_A(L^{-A})$ for each fixed $A$, by starting (8) at a larger exponent. They hold on one common set. We use the elementary bound $\mathfrak S(N)\ge9/8$: the telescoping product over all integers from 3 is $1/2$ and omitting the factor at 4 alone gains $9/8$.

* The [central mass](https://www.goldbach.tech/?lang=en&lemma=L-goldbach-alpoge-li-liu-nine-harmonic-zero-mode) equals $\mathfrak S(N)/4$ up to this error. At [multiples of three](https://www.goldbach.tech/?lang=en&lemma=L-goldbach-alpoge-li-liu-nine-harmonic-zero-mod3-multiple) the class 1 gets half the main term. When [three does not divide the target](https://www.goldbach.tech/?lang=en&lemma=L-goldbach-alpoge-li-liu-nine-harmonic-zero-mod3-unit), the class $2N\bmod3$ gets the entire main term. These exceed $1/4,1/8,1/4$ respectively for large $X$.
* Every nonconstant frequency $e(16kj u)$ integrates to zero on $J$ for integral $j\ne0$. Its variation there is $O(k|j|)$. Thus the conclusion holds simultaneously for $1\le|j|\le L^B$ with any fixed $B$ after increasing the initial exponent. In particular the [signed sum of nine moments](https://www.goldbach.tech/?lang=en&lemma=L-goldbach-alpoge-li-liu-nine-harmonic-signed-tail) is $O_A(L^{-A})$. The [nine-mode polynomial](https://www.goldbach.tech/?lang=en&lemma=L-goldbach-alpoge-li-liu-nine-harmonic-mass) has weighted mass $(1133955/8388608)\mathfrak S(N)/4+O_A(L^{-A})$, which exceeds $1/32$.
* On the two halves of $J$, $16k\min(u,1-u)$ traverses $2k$ full periods each. Its fractional part belongs to $J$ on a subset of total length $1/16$, the union of $O(k)$ intervals. Thus the [inner phase mass](https://www.goldbach.tech/?lang=en&lemma=L-goldbach-alpoge-li-liu-inner-phase-mass) is $\mathfrak S(N)/16+O_A(L^{-A})$, exceeding $1/32$.
* For the [reflected tiles](https://www.goldbach.tech/?lang=en&lemma=L-goldbach-alpoge-li-liu-bump-tile-phase), put $\rho(u)=\exp(-1/(u(1-u)))$ on $(0,1)$ and zero outside, and $M=\int\rho^2$. Put $w=1/(16k)$, $a_i=3/8+iw$ for $0\le i<2k$. The square of $(\rho((u-a_i)/w)+\rho((1-u-a_i)/w))/\sqrt{2wM}$ has integral 1 because the two pieces are disjoint in their interiors. Its height and variation are $O(k)$. Thus each such squared tile separately, their average, $4\mathbf1_J$ and $\rho(4u-3/2)^2/(M/4)$ all give $\mathfrak S(N)+O_A(L^{-A})$. In particular both the [central shape](https://www.goldbach.tech/?lang=en&lemma=L-goldbach-alpoge-li-liu-central-shape) and the [tile versus shape](https://www.goldbach.tech/?lang=en&lemma=L-goldbach-alpoge-li-liu-bump-central-discrepancy) discrepancies tend to zero on this set. The omitted prime 229 lies outside $J$ for large targets.

### A zero statistic with a determined leading term and constant term

For fixed real smooth $w$ supported inside $(0,1)$ with $w(u)=w(1-u)$ let
$$
 c_w=\int_0^1 w(u)^2\,du,\qquad
 b_w=\int_0^1 w(u)^2\log u\,du,\qquad
 \widehat w(s)=\int_0^1 w(u)u^{s-1}\,du.
$$
For characters modulo $N$, write $\chi^*$ for the primitive character inducing $\chi$. Define
$$
 C_w(N)=\frac{2}{\varphi(N)}\sum_{\chi(-1)=-1}
 \left|\sum_{\rho_{\chi^*}} N^{\rho_{\chi^*}-1/2}\widehat w(\rho_{\chi^*})\right|^2.
$$
The inner sum runs over nontrivial zeros **with multiplicity**, including the central point. We obtain the [parity zero law](https://www.goldbach.tech/?lang=en&lemma=L-goldbach-li-liu-parity-zero-law) on the same nonexceptional targets with the error
$$
 \boxed{C_w(N)=c_w\log N+b_w-c_w\mathfrak S(N)+O_{A,w}((\log N)^{-A}).} \tag{9}
$$

To prove it, replace the zero sum by $-N^{-1/2}\sum_m\Lambda(m)\chi(m)w(m/N)$ with an error $O_w(N^{-1/2}\log^2 N)$ uniform in $\chi$. Indeed shift the Mellin line for the primitive character from 2 to $-1/2$. Odd characters are nonprincipal, and their first trivial zero is at $-1$. The functional equation bounds the log derivative on the new line by $O(\log(2N(2+|t|)))$. Repeated integration by parts gives arbitrary power decay of the transform in the closed strip. One may choose the closing heights in each of $[j,j+1]$ and $[-j-1,-j]$ avoiding all zero ordinates by $\gg 1/\log(2N(2+j))$ for the given character, by the local zero bound of Section 2. Partial fractions then give a logarithmic power bound there. Hence the shift costs $O_w(N^{-1}\log N)$ after normalization, the residue sum converges absolutely, and replacing $\chi^*$ by $\chi$ costs only powers of primes dividing $N$. Missing Euler factors have no zeros on the critical line.

By orthogonality restricted to the odd characters the resulting second moment is exactly
$$
 D_w(N)-\frac1N\sum_{\substack{1\le m<N\\(m,N)=1}}
 \Lambda(m)\Lambda(N-m)w(m/N)^2,\qquad
 D_w(N)=\frac1N\sum_{\substack{1\le m<N\\(m,N)=1}}\Lambda(m)^2 w(m/N)^2 .
$$
Indeed the character kernel on units is the equality indicator minus the reflected equality indicator. The second moment is $O_w(\log^2 N)$, so the earlier approximation costs $O_w(N^{-1/2}\log^3 N)$ by Cauchy–Schwarz. By partial summation of the classical prime number theorem with error $O(\sqrt x\log^2 x)$ under the zeta case of the hypothesis, $D_w(N)=c_w\log N+b_w+O_w(N^{-1/2}\log^3 N)$. Prime powers and primes dividing $N$ fit this error. Apply (8) to the reflected term to obtain (9).

For the [fixed smooth window](https://www.goldbach.tech/?lang=en&lemma=L-goldbach-alpoge-li-liu-fixed-smooth-zero-moment-gap) take $w(u)=s(16(u-3/8))s(16(5/8-u))$, where $s$ is the standard smooth transition from zero to one on $[0,1]$ and $s(v)+s(1-v)=1$. The plateau has length $1/8$ and the two transition pieces give at least $2/(16\cdot4)$ in squared integral by Cauchy–Schwarz. Hence $c_w\ge5/32$ and $D_w-C_w\ge45/256-o(1)$. The [odd character moment](https://www.goldbach.tech/?lang=en&lemma=L-goldbach-alpoge-li-liu-fixed-smooth-odd-moment-floor) has the same gap. Truncating the absolutely convergent complex sum before squaring at $|\Im\rho|\le L^4$ while **retaining** zero ordinate costs $O_{A,w}(L^{-A})$ by the same decay argument. Removing the central term as well would require an additional estimate. We make no assertion on that question.

Finally use the prime indicator on $[1/3,2/3]$ instead of the Mangoldt weight. The difference of the two character energies with normalization $2/\varphi(N)$ in the [prime parity gap](https://www.goldbach.tech/?lang=en&lemma=L-goldbach-li-liu-parity-prime-gap) is twice the count of coprime ordered pairs in this interval. Dividing the weighted lower bound from (8) by $\log^2 N$ therefore gives at least $(3/4-o(1))N/\log^2 N$, above the requested $N/(16\log^2 N)$ on this set.

### What remains without the global zero hypothesis

All thirteen comparisons in this section have a second route with an exceptional count $O_{A,J}(X/(\log X)^J)$ for arbitrary fixed $J>0$. For the one comparison defined using **only** the critical line, keep the explicit local zero assumption in its question.

Indeed the weighted interval estimate for $\nu_{q,a}$ in [Section 2 of the local tests](Contact.md), based on [Halupczok's binary mean theorem](https://doi.org/10.5802/jtnb.839), gives (8) at $q=1,3$ after increasing its saving to absorb $\mathfrak S(N)\ll\log X$. Inadmissible prime pairs cost at most the contributions of the small prime divisors of $q$. The proof of (9) uses a contour shift across the **whole** critical strip and a sum over **all** its nontrivial zeros, retaining $N^{\rho-1/2}$. For this route take the closing heights as before using the usual unit-interval zero count, which follows at real part 2 from the same real-part identity since $0\le\Re\rho\le1$. The classical prime number theorem with its logarithmic power error suffices on the diagonal. For the fixed smooth statistic indexed just by critical-line zeros, the local hypothesis for characters of conductor dividing $N$ permits exactly that replacement. No central zero is discarded. The other twelve conclusions require no zero hypothesis with this larger exceptional set.

## 7. Sifting four neighbours up to a power of the target

A second application improves the size of the sieve and the exceptional set in [the simultaneous local tests](Contact.md), at the price of the stated analytic input. Fix $\epsilon>0$ and $0<\eta<1$. There exists $\delta>0$ such that outside $O_{\epsilon,\eta}(X^{1/2+\epsilon})$ even targets, the following holds simultaneously for every interval $I\subset[N/3,2N/3]$ of length at least $N^{1-\delta/2}$.

Take $z=N^\delta$. Count the ordered prime pairs $(p,p')$ of sum $N$ with $p\in I$, $p\equiv3\bmod4$, subject to all four further conditions:

1. $p-1$ and $p'-1$ have no odd prime square divisor.
2. $pp'-1$ has no square divisor of a prime at least 5.
3. No prime in $[7,z]$ divides $(p-1)(p+1)(p'-1)(p'+1)$.
4. $\gcd(p-1,N)\mid30$.

For odd $\ell\le z$, let $t_\ell$ be the proportion of $\Omega_N(\ell^2)$ satisfying the first three tests at $\ell$ with the indicated lower cutoffs. The count differs by a relative error at most $\eta$ from
$$
 \frac{\mathfrak S(N)|I|}{2\log^2 N}\prod_{3\le\ell\le z}t_\ell
 \gg_{\epsilon,\eta}\frac{\mathfrak S(N)|I|}{\log^6 N} . \tag{10}
$$
The product is over primes. In particular delete all factors $2,3,5$ from each neighbour. Each remaining integer has at most $\lceil 1/\delta\rceil$ prime factors with multiplicity, since its prime factors exceed $N^\delta$ and the neighbour is below $N$. This is a bounded almost-prime condition on four neighbours of the **same** prime pair.

Here are details of the parameter choices. First apply [the finite sieve, Section 4](Contact.md), taking the tolerance $\xi$ there small enough that both model bounds are within $\eta/4$ of the target in relative terms. It uses at most $2z^{C_0}$ congruence tests, each on an arbitrary subset of residues at modulus at most $4z^{2C_0}$, where $C_0=4K_0+6$ is fixed in terms of $\eta$. The local estimates there give $\prod t_\ell\gg(\log z)^{-4}$. Take
$$
 D=X^{(2C_0+1)\delta},\qquad \lambda=X^{-(C_0+2)\delta},
 \qquad 0<\delta<\min\left(\frac{\epsilon}{8C_0+7},\frac1{4(2C_0+1)},\frac18\right).
$$
All needed moduli lie below $D$ for large $X$. Equation (2) costs $O_{\epsilon,\eta}(X^{1/2+\epsilon})$ targets. By (3) the total error for the two sieve bounds with logarithmic prime weights is
$O_\eta(z^{C_0}\lambda X)=O_\eta(X^{1-2\delta})$, negligible relative to $|I|\prod t_\ell$. The class modulo 4 has probability $1/2$. The weights on the central third are uniformly $\log^2 N(1+O(1/\log N))$, so the conclusion for the positive sifted count passes to unweighted pairs.

Finally [Section 5 of the local estimates](Contact.md) removes the large square divisors and enforces the gcd restriction at total unweighted cost $O(N\log N/z+N^{3/4})$. This is $o(|I|/\log^6 N)$ uniformly in the stated intervals. Absorb the losses in the remaining tolerance. This proves (10). The same proof with $z=(\log N)^6$, the full middle third and polylogarithmic choices of $D,\lambda^{-1}$ gives the denser bound $\gg\mathfrak S(N)N/(\log^2 N(\log\log N)^4)$ with an exceptional set of size $O_\eta(\sqrt X(\log X)^{C_\eta})$.

## 8. Verification boundary

[Shifted.lean](Shifted.lean) proves the product comparison and Fourier coefficient estimate on the actual circle with normalized Haar measure, and the finite weighted-square and common-exception estimates. [Matched.lean](Matched.lean) proves the twisted finite Fourier identity, including coincident forbidden residues. [ContactSieve.lean](ContactSieve.lean) and [Contact.lean](Contact.lean) check parts of the finite sieve and square-divisor argument. Mellin inversion, the Dirichlet input, asymptotic estimates, the passage from continuous intervals to the products and the applications are paper arguments. [A separate script](verify_shifted.py) checks exact finite local identities and stress tests the truncation and phase arithmetic. Nothing in this note removes the exceptional set or establishes binary Goldbach for every even integer.
