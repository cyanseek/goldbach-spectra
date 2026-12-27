# Height seven eighths with a product of positive translations

**Theorem.** The conclusions of [LogPeriod](LogPeriod.md), including
the range $1\le K\le10^{-14}\log q$, hold with the height **$7/8$**.
The conductor is the single power of two $q$, the arithmetic cutoff
is $X=Kq$, and the bit count for the aggregated data is $O(X)$.
No restriction on zero locations within the critical strip is imposed.
The variant without a preliminary sieve also holds at this height with
its original bit count.

This note changes the base test. It uses seven different translation
distributions to reduce the maximum of the transform on a half-strip.
After integer multiplicities are chosen, the maximum modulus principle
allows one to verify just two one-dimensional inequalities. A separate
variance estimate keeps the successive rounding argument valid. We
make no optimality claim for this height. A [lower bound for this
base-test method](TranslationLimit.md) excludes uniform strip estimates
at height $71/100$ under its hypotheses.

## 1. Parameters and test

Use $Z=2X$, $x=\log Z$ and put
$$
 \beta=499/1000,\quad \delta=1-2\beta=1/500,\quad
 p=1001/1000,\quad u=p-\beta=251/500,\quad D_g=3/20 .
$$
In the following table the decimal values are exact rationals.

| $h_i$ | $A_i$ | $b_i$ |
| ---: | ---: | ---: |
| 1.75 | 1.100 | 13790 |
| 2.05 | 1.000 | 16235 |
| 2.65 | 1.400 | 14862 |
| 2.95 | 1.520 | 3972 |
| 3.25 | 2.175 | 9837 |
| 3.55 | 2.430 | 1550 |
| 3.55 | 3.037 | 8221 |

Set
$$
 \begin{aligned}
 H_i(z)&=\frac{A_i+\cosh(h_i z)}{A_i+1},\quad C_i=\cosh(h_i u),\quad
 \mu_i=\frac{h_i\sinh(h_i u)}{A_i+C_i},\\
 \alpha&=\frac{1-2D_g u}{\sum_i b_i\mu_i},\qquad c_i=\alpha b_i .
 \end{aligned}
$$
Choose integers $r_i$ with $c_i x\le r_i\le c_i x+2$. One definite
rule is to take the ceiling after adding $1/2$ to a rational
approximation of $c_i x$ within $1/4$. Let $S$ be a sum of independent
steps with $r_i$ steps of type $i$. Each type has probabilities
$A_i/(A_i+1)$ at zero and $1/(2(A_i+1))$ at each of $\pm h_i$.
Replace the base test and its transform by
$$
 \begin{aligned}
 f_0(t)&=\frac{e^{-\beta t}}{\sqrt{4\pi D_g x}}
                \mathbb E\exp(-(t-S)^2/(4D_g x)),\\
 F_0(z)&=e^{D_g x(z-\beta)^2}\prod_i H_i(z-\beta)^{r_i}.
 \end{aligned}                                                \tag{1}
$$
These are the positive Gaussian translations used in
[GaussianBarrier](GaussianBarrier.md#1-a-positive-test), now with
several step sizes and masses. Take the packet error budget to be
$$
 B=e^{-5}\sqrt{\frac{x}{4\pi D_g}} F_0(p)e^{-px}.
$$
All the other factors and polynomials in [LogPeriod, §1](LogPeriod.md#1-shifted-moments-with-controlled-tails)
are unchanged.

## 2. Spectral estimate on a half-strip

Put $T_0=0.8749$, $T_1=2.6$ and define
$$
 \mathcal L(v,t)=D_g(u^2-v^2+t^2)
   -\sum_i c_i\log\left|\frac{A_i+\cosh(h_i(v+it))}{A_i+C_i}\right|,
$$
with a zero factor interpreted as infinite loss. The two verified
inequalities are
$$
 \begin{aligned}
 \mathcal L(v,T_0)&>1.002&& (0\le v\le u),\\
 \mathcal L(u,t)&>1.002&& (T_0\le t\le T_1).
 \end{aligned}                                                \tag{2}
$$
Here is the complete interval rule used to certify (2). The squared
modulus of the numerator with $B_i=\cosh(h_i v)$ and $w_i=\cos(h_i t)$
equals
$$
 A_i^2-1+B_i^2+2A_i B_i w_i+w_i^2.
$$
It is convex in $B_i$, and nondecreasing in $w_i$ for
$-1\le w_i\le1$ since $A_i B_i\ge1$. On a horizontal subinterval,
take the larger value at its two endpoints for each numerator. On a
vertical subinterval take an upper bound on the cosine over the full
subinterval by interval arithmetic. For the Gaussian term use the
largest $v$ and smallest $t$. Insert these bounds in the loss and bisect
any interval not certified. The [verification script](verify_seven_eighths.py)
uses 128-bit Arb balls. It terminates with 233 horizontal and 366
vertical subintervals, of depths at most 11 and 12 respectively.
A second calculation evaluates the factors directly in 224-bit complex
balls on 327 horizontal and 487 vertical subintervals. The
[log](verify_seven_eighths.log) records both checks. No optimizer or floating-point grid is used for the verification.

For $|v|\le u$, every normalized factor has modulus at most one,
by its interpretation as a positive Laplace transform. Consequently
$$
 |F_0(\beta+v+it)|/F_0(p)\le e^{-x\mathcal L(v,t)}
$$
using $r_i\ge c_i x$. At $t\ge T_1$ the Gaussian term alone supplies
loss $D_g T_1^2=1.014$. By symmetry (2) also handles the other
vertical boundary and the other half of the horizontal boundary.
Apply the maximum modulus principle to the **entire transform** on
the rectangle $|v|\le u$, $T_0\le t\le T_1$. This gives
$$
 |F_0(\beta+v+it)|\le F_0(p)e^{-1.002x},
      \qquad |v|\le u,\quad |t|\ge T_0.                       \tag{3}
$$
For $|t|\ge T_1$ one may retain the stronger Gaussian factor
$e^{-D_g x t^2}$.

For $0\le\Re z\le1$ and $|\Im z|\ge7/8$, a frequency translation
by at most $8\cdot10^{-5}$ followed by a Cauchy circle of radius $1/x$
stays within (3) for large $x$. The total mass factor of the positive
translation measures for the two interior factors is
$\le e^{8\cdot10^{-5}x}$, and the moment cost has logarithm
$O(\sqrt x\log x)=o(x)$. For the finitely many unit strips meeting
$7/8\le|\Im z|\le 3$ use (3). Above that, on strips
$j\le|\Im z|<j+1$, $j\ge3$, use loss $D_g(j-0.001)^2$. Together
with the unit-height zero count of [BeyondPeriod, §3](BeyondPeriod.md#3-a-spectral-bound-uniform-in-the-moment-order)
this bounds the omitted sum by $B$ for sufficiently large $x$ since
$$
 1.002-8\cdot10^{-5}>p.
$$
All finite packet magnitudes are $\exp(O(x))$ and $F_0(p)\ge1$,
so the precision and zero-evaluation counts are unchanged.

## 3. Arithmetic estimates

Tilt $S$ by $e^{wS}/\mathbb E e^{wS}$ for $w\ge0$. A step of type $i$
has tilted variance
$$
 h_i^2\frac{A_i\cosh(h_i w)+1}{(A_i+\cosh(h_i w))^2}
 \le \frac{h_i^2}{\min(1+A_i,3)}.
$$
Indeed the derivative of $(A b+1)/(A+b)^2$ in $b\ge1$ has the sign
of $A^2-A b-2$. For $A\le2$ the maximum is at one, and otherwise it
is $A^2/(4(A^2-1))\le1/3$. The same script verifies
$$
 \sum_i \frac{c_i h_i^2}{\min(1+A_i,3)}<1.9 .
$$
Since the rounding adds $O(1)$ to the sum of the variance bounds, we
have $\operatorname{Var}_w S\le1.9x$ for all sufficiently large $x$,
uniformly in $w$.

For $1\le t\le x$ choose $w\ge0$ so
$2D_g xw+\mathbb E_w S=t$. The left side starts at zero and has
derivative at least $2D_g x$. At $w=u$ it is at least $x$ by the
choice of $r_i$, so $0\le w\le u$. Completing the square gives
$$
 \frac{\sqrt{4\pi D_g x}\,e^{(\beta+w)t} f_0(t)}{F_0(\beta+w)}
 = \mathbb E_w e^{-(t-S-2D_g xw)^2/(4D_g x)}
 \ge e^{-1.9/(4D_g)}>e^{-4}
$$
by Jensen's inequality. For the same $w$, replacing $t$ by any $t'\ge t$
on both sides of the equality gives an upper bound of one. Thus
$$
 f_0(t')/f_0(t)\le e^{1.9/(4D_g)}e^{-\beta(t'-t)} .
$$
This implies the comparison [LogPeriod, (6)](LogPeriod.md#arithmetic-bounds),
because $(1+v)e^{-\beta v}<2$ for $v\ge0$ and $2e^{1.9/(4D_g)}<128$.

To compare the interior with $B$, note that
$(\log F_0)'(p)=x+O(1)$ with nonnegative rounding excess bounded by
$C_0=2\sum_i h_i$. By convexity of $\log F_0$,
$$
 F_0(\beta+w)e^{-(\beta+w)t}
 \ge F_0(p)e^{-pt-(u-w)(x+C_0-t)}.
$$
Also $u-w\le(x+C_0-t)/(2D_g x)$. Writing $y=x-t$, the difference
between the exponent in the last display and $-p x$ is
$$
 (\beta+w)y-(u-w)C_0\ge
 \left(\beta-\frac{C_0}{2D_gx}\right)y-\frac{C_0^2}{2D_gx}
 \ge \tfrac12\beta y-1
$$
for large $x$. The concave function $\log(t/x)+\tfrac12\beta(x-t)$
is nonnegative at $1$ and $x$ for large $x$, hence throughout the
interval. We have proved $t f_0(t)\ge B$ for $1\le t\le x$.
This supplies [LogPeriod, (3)](LogPeriod.md#arithmetic-bounds).

Finally use the completed-square upper bound with $w=u$ to obtain
$$
 (x+y) f_0(x+y)\le e^5 B(1+y/x)e^{-py},\qquad y\ge0.
$$
In [LogPeriod, (5)](LogPeriod.md#arithmetic-bounds) replace $e^2$
by $e^5$ and $1/400$ by $1/2000$, using
$1+y/x\le e^{y/2000}$ for $x\ge2000$. The progression tail is still
$O(KB)$. The reflection factor $e^{-\delta t}$ is unchanged by
symmetry. Thus all inputs to the sampling, localization and rounding
parts of [LogPeriod](LogPeriod.md) hold at the asserted height.

## 4. Reproducing the interval proof

~~~sh
python -m pip install python-flint==0.9.0
python -B verify_seven_eighths.py > verify_seven_eighths.log
~~~

The interval proof concerns only the fixed constants, boundary losses
and variance bound. It does not verify individual zeros or enumerate
conductors. The choice of parameters came from exploratory optimization
of finitely many linear constraints on step multiplicities. The proof
uses the displayed rational choices independently of that search.
