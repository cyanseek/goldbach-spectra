# The predecessor sum-product set on almost all even targets

Let $S_N=\{1\le x<N:x,\ N-x\text{ prime}\}$ and $A_N=S_N-1$, with both orientations counted. We prove a version of the [predecessor expander question](https://www.goldbach.tech/?lang=en&lemma=L-goldbach-alpoge-research-predecessor-expander) with an exceptional set in the targets.

**Theorem.** For each $A>0$, outside $O_A(X/(\log X)^A)$ even targets $N\in[X,2X]$, for sufficiently large $X$,
$$
 \boxed{\quad
 |\{ab+c:a,b,c\in A_N\}| =
 \begin{cases}
 (1/2+o(1))N^2,&3\mid N,\\
 (1/6+o(1))N^2,&3\nmid N .
 \end{cases}\quad}
 \tag{1}
$$
More precisely the output set misses only $o(N^2)$ of the integers allowed by its local conditions at 2 and 3, and has only $o(N^2)$ outputs outside them. Section 4 first gives a direct lower bound $N^2/60$, already exceeding the requested $N^2/100$. Section 5 obtains the full density by Fourier inversion. The argument does not remove all exceptional targets. We use the prime uniformity estimate derived in [PacketModel, Section 2](PacketModel.md), as well as published estimates cited below. There is no zero hypothesis.

Here is the main difficulty. A uniform bound for the linear phase of the summands handles the minor arcs, by the small multiplicative collision count in [Predecessor](Predecessor.md). It gives major arcs of width about $1/N$ around small rationals, whereas the product $ab$ varies on scale $N^2$. We handle this discrepancy by proving a separate estimate for the **logarithmic phase at a frequency chosen for each target**. It controls the Fourier transform of the product distribution through a change of variables.

Use $L=\log X$, $e(t)=\exp(2\pi i t)$ and $\lambda(n)=\mathbf1_{\{n\ \mathrm{prime}\}}\log n$, zero at 1. In auxiliary estimates $N$ may also be odd. Constants may depend on fixed positive exponents. Put $\delta=1/20$.

## 1. The one-prime estimates

Two facts will be useful. First, given $H>0$, there exists $D>0$ such that
$$
 |\widehat\lambda(\alpha)|=
 \left|\sum_{1\le n\le2X}\lambda(n)e(\alpha n)\right|\ll XL^{-H}
 \tag{2}
$$
unless $\alpha=a/q+\beta\bmod 1$ with $q\le L^D$, $(a,q)=1$ and $|\beta|\le L^D/X$. This is the usual linear minor-arc bound. We include an argument which will apply also to the two-prime model.

By [Shao and Teräväinen, Corollary 1.9, p. 5](https://arxiv.org/pdf/2006.05954#page=5) at modulus one, as in [Kac, (2)](Kac.md), replace $\lambda$ with $C_w\mathbf1_{(n,W)=1}$ to within $O(XL^{-H-2})$ in (2), where $w=(\log(2X))^C$, $W=\prod_{p\le w}p$, $C_w=W/\varphi(W)\ll_C\log L$. This also absorbs proper prime powers.

For a model with one or two forbidden classes per prime $p\le w$, truncate inclusion-exclusion at order $\lceil\log L\rceil$. The absolute error, even with a phase of modulus one, is bounded by the unweighted width of the adjacent odd and even truncations. As in [PacketModel, (5)](PacketModel.md), this is smaller than $XL^{-R}$ on every subinterval for every fixed $R$, even with the factor $C_w^2$. There are at most $V=\exp(O_C((\log L)^2))$ signed progressions, each of squarefree step $d\le V$ supported on primes $\le w$, with at most $2^{\omega(d)}$ progressions for each step.

If $\|d\alpha\|> X^{-1/2}$ for all these steps, the geometric progression bound suffices. Otherwise write $\alpha=a/q+\beta$ in reduced form with $q\le V$ and $|\beta|\le X^{-1/2}$, meaning only that $a/q$ is reduced. All steps not divisible by $q$ have $\|d\alpha\|\ge1/(2V)$ and give negligible total contribution. For the other steps the sum on each progression is $O(\min(X,1/|\beta|)/d)$ with the usual convention at zero. Also
$$
 \sum_{\substack{d\mid W\\q\mid d}}\frac{2^{\omega(d)}}d
 \ll q^{-1/2}(\log L)^2.
$$
Indeed the sum is zero if $q\nmid W$. Otherwise extract $2^{\omega(q)}/q\ll q^{-1/2}$ and use the elementary harmonic prime bound in [Contact](Contact.md). Taking $D>2H+10$ proves (2) and the corresponding model statement for two forbidden classes. We obtain this bound for the two-class model on **every** interval.

The second fact is the following. Fix $D,H>0$. There is a $B>0$ such that for every interval $J\subset[\delta X,2X]$, integer $q\le L^D$, integer $a$ and $L^B\le|t|\le XL^D$,
$$
 \left|\sum_{n-1\in J}\lambda(n)e\big(a(n-1)/q\big)
                  \big((n-1)/X\big)^{it}\right|\ll XL^{-H}.
 \tag{3}
$$
The argument permits any fixed polylogarithmic exponent of the modulus and upper frequency bound by increasing $D$. An extra factor $e(\beta n)$ with $|\beta|\le L^D/X$ is allowed by partial summation.

We give the details. On this interval $((n-1)/n)^{it}$ is bounded and has variation $O_\delta(1+L^D)$. Remove it by partial summation, aiming for correspondingly stronger savings. Expand the periodic factor on units in Dirichlet characters modulo $q$, with at most $q$ coefficients of modulus at most 1. The primes here exceed $q$. Proper prime powers cost $O(\sqrt X L^2)$ per character. It therefore suffices to estimate the sum of $\Lambda(n)\chi(n)(n/X)^{it}$ on any subinterval of $[\delta X,3X]$ to any prescribed logarithmic accuracy $XL^{-R}$, taking $B$ sufficiently large.

Smooth the interval in $u=n/X$ by convolution with a smooth nonnegative function of integral one supported in $[-L^{-R-4},L^{-R-4}]$, obtained from a fixed compactly supported function by dilation. The error is $O(XL^{-R-2})$ by counting endpoints. The resulting cutoff $f$ is supported in $[\delta/2,4]$ with Mellin transform $\mathcal Mf(s)=\int f(u)u^{s-1}du$ satisfying
$$
 |\mathcal Mf(\sigma+iv)|\ll_{j,R}
    \min(1,L^{j(R+4)}(1+|v|)^{-j})\qquad (1/2\le\sigma\le2)
$$
by integrating by parts. The smoothed sum equals
$$
 \frac1{2\pi i}\int_{(1+1/L)}
 \mathcal Mf(s) X^s\frac{-L'}{L}(s-it,\chi)\,ds.
$$
Truncate at $|v|\le L^J$ with $J>2R+20$, using the absolutely convergent Dirichlet series bound $O(L^2)$ and sufficiently large $j$. Choose $B>J+3$.

By [Khale, Theorem 1.1, p. 1](https://arxiv.org/pdf/2210.06457#page=1), all the functions in use are free of zeros for real part at least $1-10L^{-3/4}$ and imaginary part of magnitude between $|t|/2$ and $2|t|$, for sufficiently large $X$. Indeed the denominator in that theorem is $O_D(\log L+L^{2/3}(\log L)^{1/3})=o(L^{3/4})$, and the height is above 10. For moduli 1 and 2 one may use the principal character modulo 3 and the zero-free Euler factors near real part one.

Here is a direct bound for the logarithmic derivative in the smaller strip. Write $\eta=L^{-3/4}$ and take the disc centered at $1+2\eta+i(v-t)$ of radius $5\eta$. It has no zeros or poles. At the center the logarithm from the Euler product has modulus $O(\log L)$. Throughout the disc $\log |L(s,\chi)|\ll_D L$. To see this last bound, subtract the periodic mean of $\chi$ and sum by parts, using partial sums $O(q)$ of the difference. The mean term is a multiple of $\zeta(s)$, bounded in this region by $O(1+|s|)$ by the integral formula with the fractional part. For the analytic logarithm subtract its center value to get $g$. With $R_0\gg_D L$ an upper bound on its real part, $g/(2R_0-g)$ maps the disc into the closed unit disc and vanishes at the center. Schwarz's lemma bounds $|g|$ by $O(R_0)$ on radius $4\eta$. Cauchy's estimate then gives $|L'/L|\ll_D L/\eta$ on radius $3\eta$. This covers the proposed shift of contour to $1-\eta$.

The horizontal sides of the truncated contour are negligible by the Mellin bound with large $j$, and the shifted integral is $O_D(Xe^{-L^{1/4}} L^{J+3})$. No pole was crossed, even for a principal character. This proves (3).

## 2. Controlling the logarithmic phase chosen at each target

**Lemma.** Fix $D,F,A>0$. For a sufficiently large fixed $B$, outside $O(XL^{-A})$ targets $N\in[X,2X]$ we have
$$
 \sup_{\substack{q\le L^D,\ b\bmod q\\L^B\le |t|\le XL^D\\
                   J\subset[\delta X,2X]\ {\rm interval}}}
 \left|\sum_{\substack{x\in S_N\\x-1\in J,\ x-1\equiv b\bmod q}}
       \log x\log(N-x)\big((x-1)/X\big)^{it}\right|\ll XL^{-F}.
 \tag{4}
$$
We extend the definition of $S_N$ to all integer targets for this lemma. First fix $q,b,J$, with the support also clipped to $1\le x\le2X$. Denote the sum by $R_t(N)$.

**A fixed frequency.** Given any $P>0$, by increasing $B$ we have
$$
 \sum_N|R_t(N)|^2\ll X^3 L^{-P}
 \tag{5}
$$
for every fixed allowed $t$. Indeed use Parseval for the convolution of the restricted left weight and $\lambda$ on $[1,2X]$. Each factor has squared norm $O(XL^2)$. Outside the arcs of (2) with saving $P+5$ use the supremum bound for the second transform. Inside, on writing $\alpha=a'/q'+\beta$, expand the class $b$ as a normalized sum of additive characters. The resulting rational frequencies have denominator at most $qq'$, bounded by a fixed power of $L$. Use (3), including the small $\beta$ factor, for the first transform with the same saving. These two regions give (5).

**Separated frequencies.** We record an oscillatory sum estimate. Given $K>0$, choose $B_1>8K+40$. If $n,m\in[X,2X]$ satisfy $|n-m|\ge XL^{-K}$ and
$$
 L^{B_1}\le V_1=\max(|\tau|,|\sigma|)\le 2XL^D,
$$
then on any interval of $y$ with $u=n-y-1$ and $v=m-y-1$ both in $[\delta X,2X]$ we have
$$
 \left|\sum_y\exp\big(i\tau\log(u/X)-i\sigma\log(v/X)\big)\right|
 \ll XL^{-K}.
 \tag{6}
$$
Write $\psi$ for the real phase. Suppose $|\tau|=V_1$ by symmetry. Then
$$
 \psi''(y)=\frac{V_1}{v^2}\left(\frac{\sigma}{V_1}
                            -\frac{\tau}{V_1}(v/u)^2\right).
$$
The bracket is bounded and monotone with absolute derivative $\gg_\delta L^{-K}/X$. Its absolute value is below $L^{-2K-4}$ only on a segment of length $O_\delta(XL^{-K-4})$. On the remaining intervals split its absolute value dyadically into $O_K(\log L)$ ranges. On each, $|\psi''|\asymp_\delta\lambda_0$ for a parameter between constant multiples of $V_1 L^{-2K-4}/X^2$ and $V_1/X^2$.

For completeness a sum on such an interval is $O_\delta(X\sqrt{\lambda_0}+\lambda_0^{-1/2})$. The derivative of $\psi/(2\pi)$ is monotone and crosses $O_\delta(1+X\lambda_0)$ integer neighborhoods of width $2\sqrt{\lambda_0}$. Inside them count $O_\delta(1+\lambda_0^{-1/2})$ integers per neighborhood using the lower derivative bound. On each intervening interval, drop at most two endpoints. The successive differences $\Delta_j=\psi(j+1)-\psi(j)$ lie monotonically between two consecutive multiples of $2\pi$, at distance $\gg\sqrt{\lambda_0}$ from both. Telescope the differences of $\exp(i\psi(j))$ divided by $\exp(i\Delta_j)-1$. The reciprocal factors have supremum and total variation $O(\lambda_0^{-1/2})$ by the cotangent formula. This proves the bound. In the present ranges $\lambda_0=o(1)$ and the sum of the resulting bounds gives (6).

**Adaptive choice.** Choose one violating $t_n$ for each $n$ with $|R_{t_n}(n)|> XL^{-F}$, and a factor $h_n$ of modulus one making $h_n R_{t_n}(n)$ real positive. Set $h_n=0$ elsewhere. Write
$$
 Q=\sum_n h_n R_{t_n}(n).
$$
Choose $K>4(A+F+6)$ and $B_1$ as in (6). In every interval of frequencies of length $2L^{B_1}$, there are at most $O(XL^{-K})$ selected indices. Indeed the sums are Lipschitz in $t$ with constant $O_\delta(XL^2)$. Cover the permitted part of that interval by a grid of mesh at most $L^{-F-4}$ with nodes in the permitted range. Every selected index retains at least half its threshold at some grid node. By (5) each node accounts for $O(XL^{2F-P})$ indices. Take $P>K+B_1+3F+10$, then $B$ sufficiently large for (5). This is a bound for each interval separately, with no union over its location.

Apply Cauchy–Schwarz in $x$ to $Q$, taking the restricted left prime weight out. We may drop its congruence restriction in the resulting nonnegative sum of squares. This leaves
$$
 |Q|^2\ll XL^2
 \sum_{\substack{x-1\in J\\1\le x\le2X}}
  \left|\sum_n h_n\lambda(n-x)((x-1)/X)^{it_n}\right|^2 .
 \tag{7}
$$
In expanding the square the pairs with $|t_n-t_{n'}|<L^{B_1}$ cost $O(X^3 L^{2-K})$ inside (7), by the preceding bound on selected indices and the trivial sum in $x$.

For the other pairs group by $d=n-n'$ and put $y=n-x$. For each fixed $d$ the resulting sum has the form
$$
 \sum_y \lambda(y)\lambda(y-d)
   \sum_{n\in E_d} h_n\overline{h_{n-d}}\,
     \mathbf1_{n-y-1\in J}
      \big((n-y-1)/X\big)^{i(t_n-t_{n-d})},
$$
with $E_d$ restricted to pairs of selected indices satisfying the separation, and the clipping $1\le n-y\le2X$ understood. In particular the inner sum is evaluated only where its bases are positive. By Cauchy–Schwarz in $y$, the first factor costs $O(X^{1/2}L^2)$. In the square of the second factor, a pair $n,m$ with $|n-m|\ge XL^{-K}$ gives $O(XL^{-K})$ by (6), since the intersection of the two supports is an interval. There are only $O(X^2L^{-K})$ nearer pairs, each costing $O(X)$. Thus the second factor is $O(X^{3/2} L^{-K/2})$. Summing over $O(X)$ shifts in (7) yields
$$
 |Q|^2\ll X^4 L^{4-K/2}.
$$
This implies $O(XL^{-A})$ violating indices.

Finally take all $q,b$ and a grid of intervals of mesh $XL^{-F-4}$. There are polynomially many in $L$, and rounding endpoints costs $O(XL^{-F-2})$. Use a sufficiently increased $A$ before choosing $K$ for the fixed-interval argument. This proves (4).

## 3. Product distribution on a whole major arc

Trim the predecessors to
$$
 \mathcal A=A_N\cap[\delta N,(1-\delta)N],\qquad M=|\mathcal A|.
$$
We work on the good targets from [Contact, Section 2](Contact.md) with sufficiently large fixed precision exponents. Then $M\gg X/L^2$ and the empirical position distribution of $a/N$ for $a\in\mathcal A$ in a residue $r\bmod q$ agrees, up to arbitrary fixed inverse powers of $L$ on every interval, with the measure
$$
 \nu_r(du)=\pi_q(r)\,w_N(u)\,du,\qquad
 \pi_q(r)=\frac{\mathbf1_{( (r+1)(N-1-r),\,q)=1}}{D_N(q)} ,
 \tag{8}
$$
where $D_N(q)$ is the number of admissible classes and $w_N$ is the probability density on $[\delta,1-\delta]$ proportional to
$$
     \frac1{\log(Nu+1)\log(N-Nu-1)}.
$$
All assertions are simultaneous for $q\le L^D$, any fixed $D$. Here the empirical measure is $\mu_r=M^{-1}\sum_{a\in\mathcal A,\ a\equiv r\bmod q}\delta_{a/N}$, so its mass is a fraction of the total. Formula (8) follows from the weighted interval estimate in that section after translating by $1/N$ and removing the logarithms on a fixed interior interval by bounded variation. In particular $\|w_N\|_\infty\le(1+o(1))/(1-2\delta)$, and its variation is bounded.

For any fixed $D,J>0$ and $T=N^2 L^D/X$, we claim that on good targets for all $q\le L^D$ and all $r,s\bmod q$,
$$
 \int_{-T}^T\left|
 \int e(tuv)\,d(\mu_r\otimes\mu_s-\nu_r\otimes\nu_s)(u,v)
 \right|^2 dt \ll_{D,J} L^{-J}.
 \tag{9}
$$
Write $\widetilde\mu_r(\xi)=\int u^{i\xi}d\mu_r(u)$ and likewise for $\nu_r$. Take $H>J+D+10$. By (4) with upper-frequency exponent $D+2$ and saving $H+5$, for a fixed sufficiently large $B$ we have
$$
 |\widetilde\mu_r(\xi)|+|\widetilde\nu_r(\xi)|\ll L^{-H}
 \qquad (L^B\le|\xi|\le 100T).
$$
For $\mu_r$, partial summation removes the prime weights on the trimmed interval since the reciprocal of their product has supremum and variation $O(L^{-2})$. The basis $a/X$ rather than $a/N$ changes only a constant of modulus one. For $\nu_r$ use integration by parts and increase $B$ if necessary. For $|\xi|\le L^B$, (8) with accuracy power $>B+H+B+5$ gives $|\widetilde\mu_r-\widetilde\nu_r|\ll L^{-H-B}$ by partial summation.

The direct second-moment estimate
$$
 \int_{-100T}^{100T}|\widetilde\mu_r(\xi)|^2\,d\xi
 \ll (T+N\log N)/M\ll L^{D+3}
$$
follows by expansion, using $|\log(a/a')|\ge |a-a'|/N$ off the diagonal. For $\widetilde\nu_r$ the integral is $O(1)$ by bounded variation after the logarithmic change of variables. Hence
$$
 \int_{-100T}^{100T}
 \left|\widetilde\mu_r\widetilde\mu_s-\widetilde\nu_r\widetilde\nu_s\right|^2d\xi
 \ll L^{-J}.
 \tag{10}
$$

Here is the change-of-variables argument passing from (10) to (9). Push the difference of the two product measures forward by $z=\log(uv)$, obtaining a signed measure $\sigma$ of total variation at most two on $[\log(\delta^2),0]$. Its transform $\int\exp(i\xi z)\,d\sigma(z)$ is exactly the difference in (10). Choose a fixed smooth cutoff $\psi(z)$ equal to one on this interval and supported on $[\log(\delta^2)-1,1]$. For $|t|\le T$, the transform of $\psi(z)e(t e^z)$ at $|\xi|>100T$ is $O_j(|\xi|^{-j})$ for every fixed $j$. Indeed the phase derivative has magnitude $\gg|\xi|$, and all higher derivatives are $O(|\xi|)$ on this fixed support. Repeated integration by parts proves the assertion.

Fourier inversion and integration against $\sigma$ now permit replacing $\sigma$ by the inverse transform of its restriction in frequency to $[-100T,100T]$, at cost $O(T^{-2})$ per $t$. Denote the resulting density by $g$. Its squared $L^2$ norm is $O(L^{-J})$ by Plancherel and (10). The remaining integral $\int e(t e^z)\psi(z)g(z)dz$ is the ordinary Fourier transform of $\psi(\log v)g(\log v)/v$ on $v>0$. Its squared integral over all $t$ is $O_\delta(\|g\|_2^2)$ by the support of $\psi$. This proves (9).

## 4. The third summand and the small rational factors

Define the normalized transforms
$$
 C(\alpha)=\frac1M\sum_{c\in\mathcal A}e(\alpha c),\qquad
 B(\alpha)=\frac1{M^2}\sum_{a,b\in\mathcal A}e(\alpha ab).
$$
On the minor arcs, meaning outside
$$
 \alpha=b/q+\beta,\quad (b,q)=1,\quad q\le L^D,\quad
               |\beta|\le L^D/X ,
 \tag{11}
$$
we have $|C(\alpha)|\ll L^{-6}$ for sufficiently large fixed $D$, outside $O_A(XL^{-A})$ targets. To see this apply [PacketModel, (7a)](PacketModel.md) with degree one, constant gap mask 1 and accuracy exponent 12. For the needed norm estimate, one may use the full-interval argument there from [Matthiesen, Teräväinen and Wang, Proposition 4.6](https://arxiv.org/pdf/2405.12190#page=12). The two-class model obeys the minor-arc bound with the same saving by the first argument of Section 1, uniformly on every interval. Remove the prime weights by partial summation on the trimmed interval. This proves the claim. The parameter $D$ is chosen here first, before applying Sections 2–3 with this $D$.

By the product collision bound of [Predecessor, (2)](Predecessor.md),
$$
 \int_0^1 |B(\alpha)|^2d\alpha\le (2+o(1))/M^2.
$$
Indeed there are at most $2M^2$ permutation collisions and all the others contribute $o(M^2)$ on these targets. Consequently the minor-arc contribution to $\int_0^1 |BC|^2$ is $o(N^{-2})$.

On a major arc (11) put $t=N^2\beta$ and use the quantities
$$
 c_q(b)=\sum_r\pi_q(r)e(br/q),\qquad
 b_q(b)=\sum_{r,s}\pi_q(r)\pi_q(s)e(brs/q),\qquad
 F_N(t)=\int e(tuv) w_N(u)w_N(v)\,du\,dv .
$$
By (8) and the variation bound $O(1+|\beta|N)$,
$$
 C(\alpha)=c_q(b)\int e(\beta N u)w_N(u)\,du+O(L^{-J})
$$
for arbitrarily large fixed $J$ on the corresponding good targets. By (9) on the same arc,
$$
 \int_{-T}^T |B(b/q+t/N^2)-b_q(b)F_N(t)|^2dt\ll q^4L^{-J}.
$$
This follows by summing the $q^2$ residue-pair estimates in $L^2$. The product of two independent random variables of density $w_N$ has density
$$
 f_N(v)=\int_0^1 w_N(u)w_N(v/u)\frac{du}{u}
 \le \|w_N\|_\infty^2\log(1/v)\quad(0<v<1).
$$
Thus by Plancherel
$$
 \int_\mathbb R|F_N(t)|^2dt\le 2\|w_N\|_\infty^4
 \le \frac{2+o(1)}{(1-2\delta)^4}.
 \tag{12}
$$
The arcs are disjoint for large $X$. On their union first replace $B$ in $BC$ using $|C|\le1$, then replace $C$ using (12). Summing the squared errors in the variable $t$ costs $O(L^{6D-J})=o(1)$ by taking $J>6D+5$. Since $\left|\int e(\beta Nu)w_N(u)\,du\right|\le1$, the triangle inequality gives
$$
 N^2\int_0^1 |BC|^2d\alpha\le
 \left(\left(\frac{2+o(1)}{(1-2\delta)^4}
 \sum_{q\le L^D}\ \sum_{\substack{b\bmod q\\(b,q)=1}}|b_q(b)c_q(b)|^2\right)^{1/2}+o(1)\right)^2 .
 \tag{13}
$$

The inner sum over primitive numerators is multiplicative in $q$, including value one at $q=1$. This follows directly by the Chinese remainder theorem, since $\pi_q$ is uniform on the allowed classes and the two additive phases split with the same coprime reindexing. At a prime power $p^j$, $j\ge2$, $c_{p^j}(b)=0$ for primitive $b$ by summing the lifts of a class modulo $p$. It remains to bound the prime factors.

For $p=2,3$ the Euler factors are at most 2 and 3 by the trivial bound. For $p\ge5$ there are $m_p\ge p-2$ admissible classes, obtained by removing $-1,N-1$ from the field. For $b\ne0$,
$$
 |c_p(b)|\le 2/m_p,\qquad
 |b_p(b)|\le 1/m_p+2/m_p=3/m_p .
$$
For the second estimate condition on the first variable. It can vanish with probability at most $1/m_p$, and otherwise the inner average is a nonzero additive frequency. Parseval gives $\sum_{b\ne0}|c_p(b)|^2=p/m_p-1\le 2/(p-2)$. Each prime factor is therefore at most $1+18/(p-2)^3$. Hence the sum in (13) is at most
$$
 6\exp\left(18\sum_{j\ge0}(3+2j)^{-3}\right)
 \le6\exp\left(18\left(\frac1{27}+\frac1{36}\right)\right)=6e^{7/6}.
$$
In the inequality we bounded the terms after the first by the integral on $[0,\infty)$. Because $\delta=1/20$,
$$
 12e^{7/6}/(1-2\delta)^4<60 .
$$
Thus (13) is strictly less than 60 for all sufficiently large good targets.

Finally $\int_0^1|BC|^2$ is the collision probability of two independent uniform triples in $\mathcal A^3$ under the map $(a,b,c)\mapsto ab+c$. Cauchy–Schwarz gives support size at least its reciprocal. This proves the direct lower bound $N^2/60$. Only finitely many estimates with fixed accuracy powers have been intersected, preserving the stated exceptional count.

## 5. Recovering almost every locally allowed integer

We now prove the sharper support asymptotic. We may take **any** fixed $0<\delta<1/20$ in the previous sections, with the constants allowed to depend on $\delta$. Write
$$
 r(n)=\#\{(a,b,c)\in\mathcal A^3:ab+c=n\},\qquad
 H_q(b)=c_q(b)b_q(b),\qquad
 Q_Z=\prod_{p\le Z}p
$$
for a fixed $Z\ge5$. Let $f_\delta$ be the density of the product of two independent uniform variables on $[\delta,1-\delta]$, and $F_\delta$ its Fourier transform with positive sign. Define
$$
 h_{N,Z}(n)=
 \sum_{q\mid Q_Z}\ \sum_{\substack{b\bmod q\\ (b,q)=1}}
 H_q(b)e(-bn/q).
$$
We show that on the retained targets
$$
 N^2\sum_{1\le n\le N^2}
 \left|\frac{r(n)}{M^3}
  -\frac1{N^2}f_\delta(n/N^2)\,h_{N,Z}(n)\right|^2
 \ll_\delta Z^{-2}+o_{\delta,Z}(1).
 \tag{14}
$$
The leading implied constant is independent of $Z$.

To prove (14), retain only the arcs in (11) with denominator dividing $Q_Z$. This includes every such denominator for large $X$ since $Z$ is fixed. The discarded arcs together have scaled squared integral bounded by
$$
 \ll_\delta
 \sum_{q\nmid Q_Z}\ \sum_{\substack{b\bmod q\\(b,q)=1}} |H_q(b)|^2+o_\delta(1)
 \ll_\delta Z^{-2}+o_\delta(1).
$$
Indeed the first step is the proof of (13) restricted to those arcs, including the negligible minor arcs. The second uses multiplicativity, vanishing at higher prime powers and the convergent product bound there. Every remaining nonzero term has a prime divisor greater than $Z$, and $\sum_{p>Z}(p-2)^{-3}\ll Z^{-2}$.

On each retained arc we have
$$
 \int_{-T}^T
 |B(b/q+t/N^2)C(b/q+t/N^2)-H_q(b)F_\delta(t)|^2\,dt=o_{\delta,Z}(1).
$$
In fact the preceding estimates reduced the integral to replacing $F_N(t)\int e(tu/N) w_N(u)\,du$ by $F_\delta(t)$. By the explicit formula for $w_N$, it converges uniformly on $[\delta,1-\delta]$ to the constant $1/(1-2\delta)$. The product densities consequently converge in $L^2$ by the bound with $\log(1/v)$ in (12). Plancherel and dominated convergence now give the required assertion. It also holds summed over the finitely many retained arcs.

Take Fourier coefficients in $\alpha$ of this approximating function, set to zero outside those arcs. The coefficient at $n$ is
$$
 N^{-2}h_{N,Z}(n)\int_{-T}^T F_\delta(t)e(-tn/N^2)\,dt .
$$
Here $F_\delta(t)\ll_\delta(1+|t|)^{-2}$. Indeed integrate $e(tuv)$ explicitly first in $v$, and then integrate by parts in $u$ against $1/u$ on $[\delta,1-\delta]$, with both endpoints positive. The continuous density is
$$
 f_\delta(v)=\frac1{(1-2\delta)^2}
 \int_{\substack{\delta\le u\le1-\delta\\\delta\le v/u\le1-\delta}}\frac{du}{u}.
$$
Fourier inversion gives $f_\delta(n/N^2)$ in the coefficient formula up to an error $O_\delta(1/T)$ in the integral. Since $h_{N,Z}$ is bounded in terms of $Z$ alone, this replacement has negligible scaled squared error over the stated $n$. Parseval on the circle, with the coefficients of $BC$ equal to $r(n)/M^3$, proves (14).

### Which residues are possible?

The local factorization of the partial main term is exact:
$$
 h_{N,Z}(n)=\prod_{p\le Z} h_p(n),\qquad
 h_p(n)=p\,\mathbb P(UV+W=n\bmod p),
$$
where $U,V,W$ are independent with law $\pi_p$. This follows by additive orthogonality modulo $Q_Z$ and the Chinese remainder theorem, reducing each additive character to its primitive denominator.

At $p=2$ only $n=0\bmod2$ is allowed. At $p=3$ consider $N\bmod3$.

| $N\bmod3$ | Allowed predecessors | Allowed $n\bmod3$ |
|---|---|---|
| 0 | 0, 1 | 0, 1, 2 |
| 1 | 1 | 2 |
| 2 | 0 | 0 |

Thus the positive factors at 2 and 3 are bounded below by absolute constants. At every $p\ge5$, use the $m_p\ge p-2$ admissible predecessor classes. The first variable $U$ has at least $m_p-1$ nonzero choices. For each of these, among the $m_p$ choices of $V$ at most two give a forbidden value of $W=n-UV$. Hence for **every** residue $n$,
$$
 h_p(n)\ge\frac{p(m_p-1)(m_p-2)}{m_p^3}
 \ge\left(1-\frac1{p-2}\right)\left(1-\frac2{p-2}\right)>0.
$$
The logarithm of the last expression is $-3/p+O(1/p^2)$. By the elementary prime harmonic bound, every $n$ meeting the displayed requirements at 2 and 3 has
$$
 h_{N,Z}(n)\gg (\log Z)^{-3}.
 \tag{15}
$$

Fix $0<\eta<1/4$ and choose $\delta$ small enough that $[\eta,1-\eta]$ is contained in $(\delta^2,(1-\delta)^2)$. On this closed interval $f_\delta$ has a strictly positive minimum. Therefore by (14) and (15) the proportion, relative to $N^2$, of locally allowed integers in this interval after scaling that have $r(n)=0$ is at most
$$
 O_{\delta,\eta}\big((\log Z)^6/Z^2\big)+o_{\delta,\eta,Z}(1).
$$
Let $X$ grow, then let $Z$ grow for fixed $\eta,\delta$. The missing proportion in this interior interval tends to zero. The omitted end intervals contain at most $2\eta N^2+O(1)$ integers.

The untrimmed set $A_N$ has at most four predecessors with an endpoint divisible by 2 or 3, since a prime endpoint would have to equal one of these primes. The number of outputs involving any such predecessor is $O(|A_N|^2)=o(N^2)$, using the elementary prime upper bound $|A_N|\ll N/\log N$ (also immediate from the weighted interval estimate on our good targets). All other outputs satisfy the stated local restrictions. All outputs are in $[1,N^2]$ by the trivial size bounds. Taking $\eta$ arbitrarily small proves that the symmetric difference between the actual image and the locally allowed integers through $N^2$ is $o(N^2)$.

For completeness, the exceptional set for this last limit can be chosen once for each desired exponent $A$. Take a sequence $\eta_j\downarrow0$, suitable fixed $\delta_j$ and then fixed $Z_j$ giving the displayed $O$-term at most $\eta_j$. Use exponent $A+1$ in the preceding estimates. Choose increasing thresholds tending to infinity above which all the $o(1)$ errors in the missing proportion are at most $\eta_j$ and the exceptional count is at most $X/L^A$. Use the largest available $j$ for each $X$. This proves the asymptotic with the claimed exceptional count.

## 6. Checks and limits

[PrimeExpansion.lean](PrimeExpansion.lean) proves the support inequality for arbitrary finite triples, the count of missing points from a squared error, the two forbidden classes bound, the local square bound from the two local estimates and the numerical implication from $e^{7/6}\le13/4$. [verify_sumproduct.py](verify_sumproduct.py) tests the finite collision identity, the local primitive-numerator sums, their factorization, the support and inversion formulas at small moduli, and the final strict inequality. Numerical examples for actual small targets are included separately. The analysis, in particular the uniformity in the logarithmic frequency, is a paper proof. The estimate leaves exceptional targets.

Original text released under the [Apache License 2.0](https://www.apache.org/licenses/LICENSE-2.0).
