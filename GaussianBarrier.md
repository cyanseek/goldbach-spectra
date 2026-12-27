# A height below one and an obstruction to vanishing height

We retain the $q/8$ odd primitive characters modulo $q=2^s$ and their
actual nontrivial zeros, with all multiplicities. The two statements
below concern a reconstruction method and the restrictions on such a
method, respectively.

* Height $19/20$ suffices for all odd integers through $q/2^{20}$ when
  $s\ge6000$. The large constants make this an asymptotic result with
  explicit parameters. The test is a positive sum of Gaussian translates.
* In a class of nonnegative tests with polynomially bounded transforms
  and uniform strip tail bounds, the required height is bounded away
  from zero. With the growth exponent $201/200$ allowed by our test,
  any such height must exceed $16/25$.

We use [the bilateral explicit formula and inverse projection](Gaussian.md#1-the-bilateral-formula).
The lower bound does not apply to a procedure controlling only the
actual ordinates, or one using cancellation in the omitted sum.

## 1. A positive test

Set
$$
 X=q/2^{20},\quad x=\log X\ge4096,\qquad
 \beta=499/1000,\quad p=201/200,\quad u=p-\beta=253/500,\qquad
 D=3/10,\quad h=5/2 .
$$
Write
$$
 H(z)=\frac{2+\cosh(hz)}3,\quad C=\cosh(hu),\quad
 \mu=\frac{h\sinh(hu)}{2+C},\qquad c=\frac{1-2Du}{\mu}.
$$
Here $C<2$ and $0<c<0.669$. Choose any integer $r$ within one of
$cx$, for instance by rounding an approximation with error below $1/4$.
Let $S$ be the sum of $r$ independent variables taking $0,h,-h$ with
probabilities $2/3,1/6,1/6$, respectively. Put
$$
 f(t)=\frac{e^{-\beta t}}{\sqrt{4\pi D x}}
       \mathbb E \exp\!\left(-\frac{(t-S)^2}{4Dx}\right),\qquad
 F(z)=e^{Dx(z-\beta)^2} H(z-\beta)^r .
 \tag{1}
$$
Then $F(z)=\int_{\mathbb R}f(t)e^{zt}\,dt$. This is the positive
translation operation of
[*Artin holomorphy and positive interpolation*, Lemma 6.7](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Artin-holomorphy-and-positive-interpolation-December-25-2026/paper.pdf)
combined with a mass at zero and an exponential tilt. It is used to
attenuate an interval of frequencies. We do not prescribe individual
zeros of $F$.

**Reconstruction.** Use one packet
$-\sum_{|\Im\rho_\chi|\le19/20}F(\rho_\chi)$ per character. In
[Gaussian, (3)](Gaussian.md#2-removing-the-inverse-residue) take
$\delta=1-2\beta=1/500$, and accept an odd $3\le a\le X$ exactly when
$P(a)>(3/4)(\log a)f(\log a)$. The allowed additional mean absolute
packet error is $B/64$, where
$$
 B=e^{-2}\sqrt{\frac{x}{4\pi D}}\,F(p)e^{-p x}.
 \tag{2}
$$
This is inverse-polynomial tolerance since $F(p)\ge1$. All packet sizes
are polynomially bounded in $X$. The symmetry of $S$ gives
$f(-t)e^{-t}=f(t)e^{-\delta t}$, so the same bilateral formula and
inverse removal apply. For $a,b\ge3$ with $ab\equiv\pm1\bmod q/2$
we have $ab\ge q/2-1>X$, so the error amplification is at most
$2/(1-e^{-x/500})<3$.

## 2. The arithmetic terms

Write $g(n)=(\log n)f(\log n)$. Under exponential tilting of $S$ by
$u$, each step has mean $\mu$ and second moment $h^2 C/(2+C)$.
Completing the square gives
$$
 \frac{\sqrt{4\pi Dx}\,e^{pt} f(t)}{F(p)}
 =\mathbb E_u\exp\left(-\frac{(t-S-2Du x)^2}{4Dx}\right)\le1 .
$$
For $\log3\le t\le x$, write $y=x-t$. Since
$|r\mu+2Du x-x|\le h$, Jensen's inequality bounds the same ratio below by
$$
 \exp\!\left(-\frac{(y+h)^2+r h^2/2}{4Dx}\right)
 \ge \exp\!\left(-2-\frac{1+2h/x}{4D}\,y\right).
$$
Indeed $(c+1/x)h^2/(8D)+h^2/(4Dx)<2$. Also
$p-(1+2h/x)/(4D)>4/25$. The concave function
$\log(t/x)+(4/25)(x-t)$ is nonnegative at $1$ and $x$. Consequently
$g(a)\ge B$ for every $3\le a\le X$.
For $n\ge X$, the upper bound and $x\ge400$ give
$$
 g(n)\le e^2 B(n/X)^{-p}(1+\log(n/X)/x)
 \le e^2B(n/X)^{-1-1/400}.
$$
The $k$th term above the first representative in either progression
has $n\ge kq/4=2^{18}kX$. Thus both arithmetic tails together cost at
most $2e^2 B\cdot401/2^{18}<B/32$, using integral comparison.

## 3. Uniform decay outside the retained heights

Write $z=\sigma+i\tau$ with $0\le\sigma\le1$ and $t=|\tau|$. Put
$C'=\cosh(h(\sigma-\beta))$, $w=\cos(ht)$. Then $1\le C'\le C$ and
$$
 \frac{|H(z-\beta)|^2}{H(u)^2}
   =\frac{3+4C'w+(C')^2+w^2}{(2+C)^2}.
$$
The numerator increases with $w$ and is convex in $C'$. On each of the
three intervals $[v,v']$ below, the largest $w$ occurs at an endpoint
since $0<hv<hv'<2\pi$. Take $R$ to be the maximum of the square roots
of the four ratios at the choices $t=v,v'$ and $C'=1,C$.
The following lower bounds use only elementary functions.

| $[v,v']$ | Lower bound for $Dv^2-c\log R$ |
| --- | ---: |
| $[0.95,1.50]$ | $1.012$ |
| $[1.50,1.70]$ | $1.173$ |
| $[1.70,1.85]$ | $1.180$ |

In each row $1/4<R<1$ since $C<2$ and the choice $C'=1$ is included.
As $|\sigma-\beta|<u$ and $r\ge cx-1$, we obtain
$|F(z)|\le4F(p)e^{-1.01x}$ on these intervals.
For $t\ge1.85$, use $|H(z-\beta)|\le H(u)$ and $Dt^2>1.01$.
More precisely, for $j\ge0$ integral and
$0.95+j\le t<1.95+j$,
$$
 |F(z)|\le4F(p)\exp(-(1.01+j/10)x).
 \tag{3}
$$
For $j\ge1$ this follows from $D(1.95)^2>1.11$ and the increasing
increments of the quadratic.

Each such strip meets at most two integer strips. By the
[unit-height bound](FiniteHeight.md#3-an-explicit-tail-bound) their
combined count is at most $8(\log q+\log(j+3)+9)\le16x(1+j)$.
For the first two integer strips the same proof applies directly to
odd primitive characters. At the test ordinates $1/2,3/2$ the
digamma split still satisfies $J\le v+2$. Thus the omitted sum per
character is bounded by
$$
 64x F(p)e^{-1.01x}(1-e^{-x/10})^{-2}
 \le128 xF(p)e^{-1.01x}<B/64.
$$
The last quotient is bounded by
$128 e^2\sqrt{4\pi D x}\, e^{-x/200}$, decreasing for $x\ge4096$.
Averaging, solving the two equations and dividing by $g(a)$ gives an
error below $3(1/32+1/64+1/64)=3/16$. The threshold therefore recovers
all prime labels, hence every ordered Goldbach pair through $X$ after
including $2$. This uses neither GRH nor a nonvanishing assumption
on any representation count.

## 4. A height obstruction for positive tests

Let $X\to\infty$, $x=\log X$, and allow the nonnegative continuous
test $f=f_X$ to depend on $X$. Suppose $f(x)>0$ and its bilateral
Laplace transform $F$ is absolutely convergent in the closed strip
$0\le\Re z\le1$. For some fixed $\kappa<\infty$ and height $T>0$
assume
$$
 \begin{aligned}
 \max(F(0),F(1)) &\le X^{\kappa+o(1)} f(x),\\
 \sup_{0\le v\le1}
 \left(\sup_{|t|\ge T}|F(v+it)|
       +\int_{|t|\ge T}|F(v+it)|\,dt\right)
       &\le X^{o(1)}f(x).
 \end{aligned} \tag{4}
$$
These hypotheses mean that the transform size is polynomial relative
to the tested weight and that the omitted tail is controlled uniformly
in the full strip at the scale of that weight, up to subpolynomial
factors. The test (1) satisfies (4) with $\kappa=p$. Indeed
$\max(F(0),F(1))\le F(p)$, $xf(x)\ge B$, and (3) bounds both tail
quantities. The following result therefore constrains a class containing
the construction above.

**Necessary condition.** For every $0<v<1$,
$$
 v\le \kappa(1-U_T(v)),\qquad
 U_T(v)=\sum_{\substack{j\ge1\\j\ \mathrm{odd}}}
        \frac{4\sin(j\pi v)}{j\pi\cosh(j\pi T)}.
 \tag{5}
$$
In particular $\kappa\ge1$ and
$$
 T\ge\frac{\pi}{8\operatorname{arcosh}(2\sqrt2\,\kappa)}.
 \tag{6}
$$
For $\kappa=201/200$ one must have $T>0.64$. If $\kappa=1$ then
$T>0.662$.

**Proof.** Positivity gives $|F(v+it)|\le F(v)\le\max(F(0),F(1))$,
the second inequality by convexity. Fourier inversion and (4) give
$$
 X^v f(x)
 \le (T/\pi)F(v)+X^{o(1)} f(x),
 \qquad F(v)\ge X^{v-o(1)} f(x).
$$
The harmonic measure of the horizontal sides in the rectangle
$0<v<1$, $|t|<T$ is
$$
 U(v,t)=
   \sum_{j\ge1,\ j\ {\rm odd}}
       \frac{4\sin(j\pi v)\cosh(j\pi t)}{j\pi\cosh(j\pi T)}.
$$
This is the sine-series solution for boundary value one on the
horizontal sides and zero on the vertical sides.
Apply the maximum principle to $\log |F(v+it)/f(x)|$ using (4) on
the boundary. At the corners one may use continuity and the smaller
horizontal bound. The upper bound at $t=0$ is
$(\kappa(1-U_T(v))+o(1))x$. Comparing with the inversion lower bound
gives (5). Letting $v$ tend to one gives $\kappa\ge1$.

For $\lambda=\pi/(4T)$, the harmonic function
$$
 \frac{\cosh(\lambda(v-1/2))\cos(\lambda t)}
      {\cosh(\lambda/2)\cos(\lambda T)}
$$
majorizes $1-U(v,t)$ on the boundary and therefore throughout the
rectangle. Taking $v=1/2,t=0$ in (5) yields (6). In particular a
sequence of heights tending to zero is impossible at bounded $\kappa$,
since its bounds would eventually hold at every fixed positive height.

For $\kappa=201/200$, set $v=9/10$, $T=16/25$. The first three odd
terms in (5), with the absolute remainder bounded by
$$
 \frac{8e^{-7\pi T}}{7\pi(1-e^{-2\pi T})},
$$
give $v-\kappa(1-U_T(v))>0.0007$. Bounds at a smaller height would
also apply at this one. For $\kappa=1$, divide $U_T(v)\le1-v$ by
$1-v$ and let $v$ tend to one. Absolute convergence of the differentiated
series gives
$$
 4\sum_{j\ge1,\ j\ {\rm odd}}\operatorname{sech}(j\pi T)\le1.
$$
The first three positive summands including the factor four already
exceed $1.00019$ at $T=331/500$. This proves the stated restrictions.

## 5. What can be verified separately

The [interval script](verify_band.py) checks the numerical inequalities
for the translation law, the frequency table, the endpoint constants
in the tail bounds and the two harmonic estimates. The
[recorded checks](verify_band.log) use one thread and 128-bit Arb
arithmetic. To reproduce them run

~~~sh
python -m pip install python-flint==0.9.0
python -B verify_band.py > verify_band.log
~~~

No zeros of a modulus of this size were computed. The parameter bounds
are independent of the example root checks for height eight. The
obstruction is specific to (4). It does not show that every possible
recovery procedure must use nonzero height.
