# Three primes close to a cube and Defant's second conjecture

See also the [unconditional proof for every order](DEFANT-CUBE-UNCONDITIONAL.md) using a mixed interval of primes.

**Dependency.** The analytic argument below uses the classical Riemann
hypothesis for $\zeta(s)$ (RH). It requires no assertion about Dirichlet
$L$-functions. For the external status of this input, see the
[21 November 2026 statement by the Lean FRO and the Mathlib Initiative](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/).
We state the dependence explicitly throughout. This is a paper argument
with a finite integer verification. Its analytic steps have not been
formalized in Lean.

**Prime product theorem (using RH).** For every real $x\ge 3\cdot10^9$
there exist three distinct primes $w,q,q'$ such that
$$
 \frac{9x}{16}<w<x<q<q'\le\frac43x,\qquad
 0<\log\frac{qq'w}{x^3}<\frac{12}{25x}. \tag{1}
$$

**Application (using RH).** For every positive integer $r$, every
$n>1$ in $F_r$, and its largest prime divisor $p$, we have $p^3\nmid n$.
This is [Defant, *INTEGERS* 15 (2015), A18, Conjecture 2](https://math.colgate.edu/~integers/p18/p18.pdf#page=12),
numbered [Conjecture 3.2 in arXiv:1412.3080](https://arxiv.org/pdf/1412.3080#page=12).

Here $B_r$ comprises the positive integers with no prime factor at most $r$,
and $S_r(n)=n\prod_{\ell\mid n}(1-r/\ell)$ on $B_r$, over distinct prime
divisors. The set $F_r$ consists of the $n\in B_r$ for which
$S_r(n)<S_r(m)$ whenever $m>n$ and $m\in B_r$.

## 1. The comparison

Suppose $p^3\mid n$, so $p>r$. If a prime $q$ satisfies $p<q\le p+r$,
then $qn/p$ is an admissible larger argument with totient
$(q-r)S_r(n)/p\le S_r(n)$. For $p\ge3\cdot10^9$ this handles all
$r\ge p/100$. Indeed, writing $L=\log p\ge21$, the bounds of
[Dusart, Theorem 6.9, (6.6)](https://arxiv.org/pdf/1002.0442#page=9)
give
$$
 \frac{\pi(1.01p)-\pi(p)}{p}
 \ge\frac{1.01}{L-0.99}-\frac{1}{L-1.1}>0.
$$

For $p\ge3\cdot10^9$ and $r<p/100$, apply (1) with $x=p$. Put $u=r/p$.
We have
$$
 \log\frac{1-u}{(1-r/q)(1-r/q')}
 \ge -\frac{u}{1-u}+\frac32u
 >\frac{12}{25p}.
$$
Consequently $qq'w>p^3$ and $(q-r)(q'-r)w<p^2(p-r)$.
Writing $b=n/p^3$, we have $S_r(n)\ge p^2(p-r)S_r(b)$ and
$$
 S_r(bqq'w)\le(q-r)(q'-r)w S_r(b)<S_r(n).
$$
Both $q,q'$ are new prime divisors, and $w>r$ need not be new.
This again contradicts membership in $F_r$.

For $p\le3\cdot10^9$ the independent [integer verification](check_defant_cube.cpp)
uses a single new prime. For $p<q$ and $w\in B_r$ it checks
$p^2<qw$ and $(q-r)w\le p^2$. These suffice since $n/p^2$ still has
a factor $p$. The details and full output are in
[the finite-range argument](DEFANT-CUBE.md#the-finite-range).
All values of $r$ are covered, regardless of the size of $n$.

## 2. A smoothed explicit formula

Write $\Lambda$ for the von Mangoldt function and set
$$
 F(u)=e^{-3|u|/2},\qquad H(z)=\frac{3}{9/4-z^2}.
$$
Thus $H(z)=\int_{\mathbb R}F(u)e^{zu}\,du$ for $|\Re z|<3/2$.
For $X\ge 10^9$ and real $t$ put
$$
 A(t)=\sum_{m\ge1}\frac{\Lambda(m)}{\sqrt m}
                F(\log(m/X))e^{it\log(m/X)} .
$$
This sum converges absolutely. We prove under RH that
$$
 \left|A(t)-\sqrt X H(1/2+it)\right|
 \le \log(|t|+2)+8+\frac{2}{X}\big(\log(|t|+2)+15\big). \tag{2}
$$

For clarity, the zero and contour bounds are given here. Write
$\Psi=\Gamma'/\Gamma$ and use the principal logarithm in the right
half-plane. For $\Re z>0$ one has
$$
 |\Psi(z)-\log z|\le\frac1{\Re z}.
$$
Indeed, by the [series for $\Psi$](https://dlmf.nist.gov/5.7.E6),
$\Psi(z)=\lim_{N\to\infty}(\log N-\sum_{0\le k<N}(z+k)^{-1})$.
Replacing the sum by the integral from 0 to $N$ costs at most
$\int_0^\infty|z+v|^{-2}\,dv\le1/\Re z$.

Use the [completed function and its symmetry](https://dlmf.nist.gov/25.4.E4)
$$
 \xi(s)=\tfrac12s(s-1)\pi^{-s/2}\Gamma(s/2)\zeta(s)=\xi(1-s).
$$
The Hadamard factorization of $\xi(1/2+z)$ pairs the roots at $z$ and
$-z$. In detail, this even entire function has order at most one.
In $\Re s\ge1/2$ this follows from
$\zeta(s)=s/(s-1)-s\int_1^\infty\{v\}v^{-s-1}\,dv$ and
$|\Gamma(s/2)|\le\Gamma(\Re s/2)$ with Stirling's bound. Reflection
handles the other half-plane. The paired genus-one factors cancel their
linear exponentials, and evenness excludes any remaining nonconstant
exponential. Hence under RH, writing the nontrivial zeros with multiplicity
as $1/2+i\gamma$, we have at $s=2+iv$
$$
 \sum_\gamma\frac{3/2}{9/4+(v-\gamma)^2}
 =\Re\frac{\xi'}{\xi}(s)
 =\Re\left(\frac1s+\frac1{s-1}-\frac{\log\pi}{2}
        +\frac{\Psi(s/2)}2+\frac{\zeta'}{\zeta}(s)\right)
 \le\tfrac12\log(|v|+2)+4 . \tag{3}
$$
Here $|\zeta'/\zeta(2+iv)|\le\sum_{m\ge2}\log m/m^2<2$.
The analogous bound at real part $3/2$ is 5. Both follow from
$\sum_{m\ge1}(\log m)m^{-\sigma}\le
(\sigma-1)^{-2}+1/(e\sigma)$ by comparison of the unimodal summand
with its integral.

Mellin inversion expresses $A(t)$ as
$$
 \frac1{2\pi i}\int_{\Re s=3/2}
    -\frac{\zeta'}{\zeta}(s) X^{s-1/2}H(s-1/2+it)\,ds .
$$
Moving to $\Re s=-1/2$ contributes the main term from $s=1$ and the
negative sum over the zeros. The latter has modulus at most
$\sum_\gamma 3/(9/4+(\gamma+t)^2)\le\log(|t|+2)+8$ by (3).
Neither pole of $H(s-1/2+it)$ is crossed.

Here are details justifying the move. By (3) every interval of length 3
near height $Y$ contains $O(\log Y)$ ordinates. Choose $T\in[Y,Y+1]$
at distance $\gg1/\log Y$ from all ordinates, by deleting sufficiently
short intervals around them. On $\Im s=T$, $-1/2\le\Re s\le3/2$,
subtract the paired logarithmic derivatives of $\xi$ at $s$ and $2+iT$.
The zeros with $|\gamma-T|\le1$ cost $O(\log^2 T)$ by the distance bound.
All others contribute $O(\sum_\gamma(1+(T-\gamma)^2)^{-1})=O(\log T)$.
The gamma terms are $O(\log T)$ by the recurrence for $\Psi$ and its
bound above. Thus $\zeta'/\zeta=O(\log^2 T)$ on both horizontal sides.
Their integrals tend to zero for fixed $X,t$ since the kernel decays
quadratically.

On $s=-1/2+iv$ the [functional equation](https://dlmf.nist.gov/25.4.E2)
gives
$$
 \frac{\zeta'}{\zeta}(s)=\log(2\pi)+\tfrac\pi2\cot(\pi s/2)
      -\Psi(1-s)-\frac{\zeta'}{\zeta}(1-s).
$$
The cotangent has modulus 1. Thus the logarithmic derivative is bounded
by $\log(|v|+2)+12$ in modulus. Also
$|H(-1+i(v+t))|\le3/(1+(v+t)^2)$.
Using $|v|+2\le(|t|+2)(1+|v+t|)$ and
$\int_{\mathbb R}\log(1+|u|)/(1+u^2)\,du\le5$
by splitting at $|u|=1$, the remaining vertical integral has modulus at
most $2(\log(|t|+2)+15)/X$. This proves (2).

## 3. The prime product theorem

Write $L=\log x$, $X=3x/4$, $d=6/(25x)$ and
$Q=\{q\text{ prime}:x<q\le4x/3\}$. Set $M=|Q|$.
Again by [Dusart (6.6)](https://arxiv.org/pdf/1002.0442#page=9),
$$
 \frac Mx\ge \frac{4/3}{L-2/3}-\frac1{L-11/10}
 > \frac{31}{100L},
$$
where we used $\log(4/3)<1/3$ and $L\ge21$. In particular
$M-1>3x/(10L)$ and $M>10^4$.

Use the triangular function $K(z)=(1-|z-d|/d)_+$. Its Fourier transform
in the convention $\widehat K(t)=\int K(z)e^{-itz}\,dz$ satisfies
$$
 \widehat K(t)=e^{-idt}d\left(\frac{\sin(dt/2)}{dt/2}\right)^2,
 \qquad
 |\widehat K(t)|\le \min\{d,4/(dt^2)\}.
$$
If $q,q'\in Q$ are distinct and $K(\log(qq'm/x^3))>0$, then
$9x/16<m<x$. The lower bound follows from $q,q'\le4x/3$.
For the upper bound use $qq'>x(x+2)$ since the primes differ by at
least 2, and $\log(1+2/x)>2d$.

To count only primes, subtract from $A(t)$ exactly the terms with
$m=\ell^k$ for primes $\ell$, $k\ge2$, and $9x/16<m<x$. Call the
result $B(t)$. The subtracted terms have total absolute value below 3.
Indeed, using the elementary Chebyshev bound
$\theta(y)=\sum_{\ell\le y}\log\ell\le y\log4$ with $\ell$ prime,
the squares contribute at most $(4/3)\log4$. For $k\ge3$ there are at
most $x^{1/3}$ possible bases, and each contributes at most $L$ before
multiplication by $F(\log(m/X))/\sqrt m\le4/(3\sqrt x)$.
Thus the combined bound is $(4/3)(\log4+L/x^{1/6})<3$,
since $L/x^{1/6}$ is decreasing and below $0.6$ here.

Put
$$
 S(t)=\sum_{q\in Q}e^{it\log(q/x)},\qquad
 P(t)=S(t)^2-S(2t).
$$
The subtraction removes all pairs with equal primes. By Fourier inversion
and absolute convergence the nonnegative real quantity
$$
 \mathcal N
 =\sum_{\substack{q,q'\in Q\\q\ne q'}}
    \sum_{w\text{ prime}}\frac{\log w}{\sqrt w}F(\log(w/X))
          K\left(\log\frac{qq'w}{x^3}\right)
$$
equals
$$
 \frac1{2\pi}\int_{\mathbb R}
    \widehat K(t)e^{it\log(X/x)}P(t)B(t)\,dt. \tag{4}
$$
The unsuppressed higher prime powers outside $(9x/16,x)$ make no
contribution by the support calculation.

### The main term

Replace $B(t)$ by $\sqrt X H(1/2+it)$ in (4) and use the integral
definition of $H$. For each ordered distinct pair the resulting term is
$$
 \int_{\mathbb R} \sqrt{y(z)}\,F(\log(y(z)/X))K(z)\,dz,\qquad
 y(z)=\frac{x^3e^z}{qq'} .
$$
On the open support of $K$ we have $9x/16<y(z)<x$ and
$3/4<y(z)/X<4/3$. Therefore the factor multiplying $K$ is at least
$(3/4)^{5/2}\sqrt x>(12/25)\sqrt x$. Since $\int K=d$, the
main term divided by $M$ is larger than
$$
 (M-1)\frac{12}{25}\sqrt x\,d
 > 0.03456\,\frac{\sqrt x}{L}>3.8L. \tag{5}
$$
For the last inequality use the monotonicity of $\sqrt x/L^2$ and
$\sqrt{3\cdot10^9}>54000$, $\log(3\cdot10^9)<22$.

### The error

The positive measure $d\nu(t)=|\widehat K(t)|\,dt/(2\pi)$ has total
mass 1 and Fourier transform $(1-|z|/d)_+$. The distinct frequencies
$\log(q/x)$ are separated by at least $3/(2x)>d$. Hence exactly
$$
 \int |S(t)|^2\,d\nu(t)=\int |S(2t)|^2\,d\nu(t)=M,\qquad
 \int |P(t)|\,d\nu(t)\le M+\sqrt M. \tag{6}
$$
The last step is Cauchy–Schwarz.

Set $T=x^{5/2}$. On $|t|\le T$, (2) and the prime-power subtraction
bound give
$$
 \left|B(t)-\sqrt X H(1/2+it)\right|\le 2.5L+13 .
$$
Indeed $\log(T+2)\le2.5L+1$ and the term with factor $2/X$ is below 1.
By (6) the error from this range divided by $M$ is at most
$1.01(2.5L+13)$.

On $|t|>T$, use the bound $2(\log|t|+16)$ from (2) after the same
subtraction, together with $|P(t)|\le M^2$. By the quadratic decay
of $\widehat K$ this part of the error divided by $M$ is at most
$$
 \frac{8M}{\pi d}\,\frac{\log T+17}{T}
 \le 11\,\frac{2.5L+17}{\sqrt x}<1 .
$$
Here $M\le x$, and the last expression decreases throughout the range.
The full error divided by $M$ is at most
$1.01(2.5L+13)+1<3.3L$ for $L\ge21$. Comparing with (5) proves
$\mathcal N>0$. Any nonzero summand, with the two larger primes
interchanged if needed, proves (1).

The use of RH is confined to the smoothed explicit formula. The finite
test and the independent [small-order result](DEFANT-CUBE.md) do not
use it.


## 4. Verification boundary and a stronger count

The two explicit hypotheses of [Defant.cube_of_inputs](DefantCube.lean) are `FiniteInput` and `LargeInput` at the common limit 3,000,000,000. The theorem checks the arithmetic comparisons, including the real logarithmic discount. The [segmented sieve](check_defant_cube.cpp) supplies the first input externally. The prime product theorem above together with Dusart's estimate supplies the second on paper. [The audit](Audit.lean) checks ten declarations for this reduction.

Two runs of the C++ test on Linux and Windows gave the same counts. For a reproducible list of numerical margins run `python -B verify_defant_bounds.py` with assertions enabled. These rational comparisons do not certify the contour shift or the external RH result. The [quantitative version](PRIME-PRODUCT-WINDOWS.md) counts distinct products even when the logarithmic window has length $48\log^2(x)/x^{3/2}$.
