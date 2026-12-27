# Recovering a logarithmic number of periods at height below one

Let $q=2^s$. All characters used below are primitive of conductor
exactly $q$. The zero data consist of the actual complex nontrivial
zeros, with multiplicities. No location hypothesis in the critical
strip is imposed.

**Theorem.** For all sufficiently large $q$ and every integer
$$
 1\le K\le 10^{-14}\log q,\qquad X=Kq,
$$
one can determine every prime through $X$, hence every ordered
Goldbach pair of sum through $X$, using height at most $19/20$.
The [seven-factor refinement](HeightSevenEighths.md) lowers this
height to $7/8$ with the same range and counts.
At most $O(X/\log X)$ character and test pairs are required, with
$O(\log X)$ bits per real and imaginary part of each aggregated sum.
This is $O(X)$ aggregate bits and $O(X)$ zero evaluations, charging
each repeated use of a zero. The constants are absolute. The
preparation uses divisibility tests by integers at most $(2X)^{1/8}$,
as in [BeyondPeriod, §5](BeyondPeriod.md#5-a-bound-on-the-number-of-surviving-positions).
No primality labels are supplied.

At the upper end of this range $q$ has order $X/\log X$. This
statement concerns the amount of data. It gives no practical cutoff
or speed advantage over sieving. Decoding proceeds by successive rounding.
It gives no uniform nonvanishing assertion for the representation counts.

Here are the changes to the argument of [BeyondPeriod](BeyondPeriod.md).

* After elementary division the remaining arithmetic amplitudes
  belong to a fixed finite alphabet times known positive weights.
  At the first remaining place, a squared Fejér kernel suppresses
  all later terms using at most $O(\sqrt K)$ moments.
* For the moments use powers of $\log(2X/n)$. A positive translation
  factor damps the growth of those powers beyond the cutoff. This
  keeps the error cost exponential in the number of moments without
  a further factor of $\log\log X$ in the exponent.
* The closest pair in a progression determines the necessary order.
  A two-dimensional upper sieve bounds the total cost of short gaps.
  A stopping criterion controls errors carried to later stages.

## 1. Shifted moments with controlled tails

Write
$$
 Z=2X,\quad x=\log Z,\quad L=q/2,\quad N=q/8,\quad
 \lambda_1=6\cdot10^{-5},\quad \lambda_2=2\cdot10^{-5},\qquad
 M=2^{\lceil\log_2(30\sqrt K)\rceil},\quad D=2M .
$$
In particular $D\le120\sqrt K$ and $K\le10^{-14}x$.
Use the base test $f_0$ and transform $F_0$ of
[GaussianBarrier, (1)](GaussianBarrier.md#1-a-positive-test),
with $x=\log Z$. To avoid ambiguity denote its Gaussian parameter
by $D_g=3/10$. Recall $\beta=499/1000$, $\delta=1-2\beta=1/500$,
$p=201/200$, $h=5/2$, and put
$$
 B=e^{-2}\sqrt{x/(4\pi D_g)}\,F_0(p)e^{-px}.
$$
The distribution underlying $f_0$ is a sum $S$ of $r$ independent
steps $0,\pm h$ with respective probabilities $2/3,1/6,1/6$,
where $r\le0.67x$ for large $x$. Explicitly
$$
 f_0(t)=\frac{e^{-\beta t}}{\sqrt{4\pi D_g x}}
          \mathbb E \exp(-(t-S)^2/(4D_g x)).
$$

Use the following entire even factors, with removable values at zero
arguments. Their expressions are independent of the square-root branch.
$$
 \begin{aligned}
 C(t)&=\cosh^2\left(\frac{\lambda_1}{2}\sqrt{x^2-t^2}\right),\\
 R(t)&=\left(\frac{\sinh(a\sqrt{x^2-t^2})}
                    {a\sqrt{x^2-t^2}}\right)^{2D},
       \qquad a=\frac{\lambda_2}{2D},\\
 f(t)&=C(t)R(t)f_0(t),\qquad
 g(n)=(\log n)f(\log n).
 \end{aligned}                                                   \tag{1}
$$
For each requested order $0\le j<D$, use the test
$\phi(t)=(x-t)^j f(t)$. Supply
$$
 -\sum_{|\Im\rho_\chi|\le19/20}\widehat\phi(\rho_\chi),
 \qquad \widehat\phi(z)=\int_{\mathbb R}\phi(t)e^{zt}\,dt,
 \tag{2}
$$
to absolute complex error at most $B$.

### Spectral bounds

Both $C$ and $R$ are Fourier transforms of finite positive measures,
using the angular-frequency convention. In fact
$\cosh(b\sqrt{x^2-t^2})$ has this property with support in $[-b,b]$
by the positive integral equation in
[BeyondPeriod, §3](BeyondPeriod.md#3-a-spectral-bound-uniform-in-the-moment-order).
For the unsquared factor inside $R$, average that equation's solution
over $0\le b\le a$, using
$$
 \frac{\sinh(a z)}{az}=\frac1a\int_0^a\cosh(bz)\,db.
$$
Consequently $C R$ has a positive representing measure with support
in $[-\lambda_1-\lambda_2,\lambda_1+\lambda_2]$ and mass at most
$e^{(\lambda_1+\lambda_2)x}$. The bandwidth is $8\cdot10^{-5}$.

For $0\le\Re z\le1$ and $0.95+l\le|\Im z|<1.95+l$, $l\ge0$
integral, use the enlarged-strip estimate of the same section and
Cauchy's formula on radius $1/x$. Indeed
$0.95-8\cdot10^{-5}-1/x\ge0.9499$ and $1/x\le0.001$ for large $x$.
For the transform of $t^i f(t)$ the bound is
$$
 4i!x^i e^{(\lambda_1+\lambda_2)x}F_0(p)e^{-(1.01+l/10)x}.
$$
For $(x-t)^j f(t)$ the binomial theorem replaces $i!x^i$ by at most
$j!(2x)^j$. The logarithm of this extra factor is $o(x)$
uniformly here. Since $1.01-\lambda_1-\lambda_2>p$, the
unit-strip zero count bounds the omitted sum by $B$ for sufficiently
large $x$. The retained terms have total size $\exp(O(x))$ per test
and $F_0(p)\ge1$. Thus $O(x)$ bits per component suffice after
aggregation. The same estimates give ordinary Gaussian decay on any
fixed strip with constants depending on $x$.

### Arithmetic bounds

For $0\le t\le x$ both factors in (1) are at least one and are
nonincreasing as functions of $t$. From
[GaussianBarrier, §2](GaussianBarrier.md#2-the-arithmetic-terms)
and $x^2-(x-\log2)^2\ge x$ we obtain
$$
 g(n)\ge\tfrac14 B e^{\lambda_1\sqrt x}\qquad(3\le n\le X).
 \tag{3}
$$
For $t=x+u$, $u>0$, the factors are squares or even powers of a
cosine or a sinc. In particular $C(t)\le1$ and
$$
 0\le R(t)\le\min\left(1,\left(\frac{2D^2}{\lambda_2^2xu}\right)^D\right)
                \le\min(1,u^{-D}).
 \tag{4}
$$
Indeed $t^2-x^2\ge2xu$ and
$2\cdot120^2\cdot10^{-14}<\lambda_2^2$.
For $0\le j<D$, (4) gives
$$
 u^jR(t)\le1,\qquad
 e^{-\delta t}(2x+u)^jR(t)\le e^{-\delta x}(2x+1)^D\le1
$$
for large $x$. These are precisely the direct and reflected factors
needed for the moments.
Using $(1+u/x)\le e^{u/400}$ for large $x$ and the bound
$t f_0(t)\le e^2 B(1+u/x)e^{-pu}$, each direct or reflected term
at $n\ge Z$ costs at most
$$
 e^2 B(n/Z)^{-1-1/400}.                                    \tag{5}
$$
Thus every progression of step $L$ has total tail $O(KB)$, since
$Z/L=4K$. This is a bound in the spatial coordinates before Fourier
sampling.

We will need a comparison between two interior weights. Uniformly
for $3\le n\le n'\le Z$,
$$
 g(n')\le128g(n).                                            \tag{6}
$$
To see this, put $t=\log n$. Write $H(w)=(2+\cosh(hw))/3$,
so $F_0(z)=e^{D_gx(z-\beta)^2}H(z-\beta)^r$. Tilt the distribution
of $S$ by $e^{w S}/H(w)^r$, with $w\ge0$ chosen so
$2D_g xw+\mathbb E_w S=t$. Such $w$ exists uniquely since the left
side starts at zero and its derivative is $2D_g x+\operatorname{Var}_w S$.
Completing a square gives
$$
 \frac{\sqrt{4\pi D_gx}\,e^{(\beta+w)y}f_0(y)}{F_0(\beta+w)}
 =\mathbb E_w \exp\left(-\frac{(y-S-2D_g xw)^2}{4D_gx}\right).
$$
The right side is at most one for all real $y$. At $y=t$ it is at
least $\exp(-r h^2/(4D_gx))$ by Jensen's inequality and the variance
bound for the tilted independent steps. For $v\ge0$ and $t\ge1$ we
have $(1+v/t)e^{-\beta v}<2$. Now use monotonicity of $C,R$ and
$2\exp(0.67 h^2/(4D_g))<128$.

## 2. Rows, arithmetic restrictions and occupancies

For odd $1\le a<L$ put $I_a=\{n\ge3:n\equiv a\bmod L\}$,
let $b$ be the corresponding inverse representative, and put
$\epsilon_a=1$ or $-1$ when $ab\equiv1$ or $1+L\bmod q$ respectively.
Let $\theta_n=(-1)^{\lfloor n/L\rfloor}$ and
$z_n=\theta_n g(n)\Lambda(n)/\log n$. For $P(t)=(x-t)^j$
the uncombined rows are
$$
 A_a(P)=\sum_{n\in I_a} z_n P(\log n)
       +\epsilon_a\sum_{n\in I_b} z_n n^{-\delta}P(-\log n). \tag{7}
$$
Indeed $e^{-t}f(-t)=e^{-\delta t}f(t)$. The formula of
[BeyondPeriod, §4](BeyondPeriod.md#4-the-two-parities-and-the-inverse-progression)
applies by linearity to these polynomials. For clarity, to (2) one adds
$$
 \int_{\Re z=-1/2}
  \widehat\phi(z)
  \left(\log(q/\pi)+\tfrac12\psi((z+\nu)/2)
        +\tfrac12\psi((1-z+\nu)/2)\right)\frac{dz}{2\pi i}
   -\mathbf1_{\nu=0}\widehat\phi(0)
$$
in parity $\nu$, where $\psi$ is the digamma function. The last
subtraction is required for even characters. The corrected values
are samples of the unnormalized length-$N$ Fourier transform of
$$
 \chi_*(a)\big(A_a(P)-(-1)^\nu A_{L-a}(P)\big),
 \qquad 1\le a<L/2,\quad a\ \text{odd}.
$$
Here $\chi_*$ is a fixed primitive character of that parity and the
coordinates are indexed by powers of $5$ in the quotient by
$\{1,-1,1+L,L-1\}$. Remove the phases, take real parts, and use half
the sum and half the difference after Fourier recovery. By (5), the
tails $n\ge Z$ cost $O(KB)$ per spatial coordinate in this formula.
The archimedean correction and finite known subtractions may each be
computed to error $B$ per selected Fourier sample. Together with (2)
and the discarded zeros the measurement error is $O(B)$ per sample.

For $3\le n<Z$ odd, test divisibility by all $2\le d\le D_0$ with
$D_0=\lfloor Z^{1/8}\rfloor$. When a divisor occurs, its least value
is a prime $p'$ and $\Lambda(n)$ is $\log p'$ for a power of $p'$,
zero otherwise. Remove these known terms. Each remaining integer is
called a candidate. Write $r_a$ for the number in $I_a$. The elementary
sieve of [BeyondPeriod, §5](BeyondPeriod.md#5-a-bound-on-the-number-of-surviving-positions)
gives $\sum_a r_a\ll X/x$, and trivially $J=\max_a r_a\le4K$.
The estimate for the sum uses only $Z$ and the sieve cutoff, so it
applies in the enlarged range. Two further properties are crucial.
$$
 n^{-\delta}\le e^{-x/4000},\qquad
 \Lambda(n)/\log n\in\mathcal B=\{0,1,1/2,\ldots,1/7\}
                 \quad\text{on candidates}.               \tag{8}
$$
Indeed $n>Z^{1/8}$, and if $n$ is a power of a prime $p'$ then
$p'>Z^{1/8}$ and $(p')^8>Z$. Distinct digits differ by at least $1/42$.

### Counting pairs in a common progression

Uniformly over the range in the theorem,
$$
 \sum_{\ell\le4K} C_\ell\ll K Z/x^2,\qquad
 \sum_{\ell\le4K} C_\ell/\sqrt\ell\ll\sqrt K\,Z/x^2,         \tag{9}
$$
where $C_\ell$ counts candidate pairs $n,n+\ell L$.
For a fixed $1\le\ell\le4K$, bound the number of
$n<Z$ for which both $n$ and $n+\ell L$ have no prime divisor at
most $D_0$. At each odd prime $p'\nmid \ell$ this excludes two classes.
Use the divisor set $\mathcal D$ of squarefree $d\le D_0$ coprime
to $2\ell$, and set
$$
 \kappa(d)=2^{\omega(d)}/d,\quad
 V(d)=\prod_{p'\mid d}\frac{p'-2}{2},\quad
 G_\ell=\sum_{d\in\mathcal D}\frac1{V(d)},\qquad
 y_d=\frac{\mu(d)}{V(d)G_\ell}.
$$
Extend the product definitions to the squarefree least common multiples.
Take $\eta_d=\kappa(d)^{-1}\sum_{d\mid v,\,v\in\mathcal D}\mu(v/d)y_v$.
Then $\eta_1=1$ and $|\eta_d|\le d$. Majorize the indicator by
$(\sum_{d\in\mathcal D,\,d\mid n(n+\ell L)}\eta_d)^2$. For $d,e$
the count for $[d,e]\mid n(n+\ell L)$ is
$Z\kappa([d,e])+O(2^{\omega([d,e])})$ by the Chinese remainder theorem.
The main quadratic form is
$$
 \sum_{d,e\in\mathcal D}\eta_d\eta_e\kappa([d,e])
   =\sum_{v\in\mathcal D} V(v)y_v^2=1/G_\ell,
$$
since $\kappa([d,e])/(\kappa(d)\kappa(e))=\sum_{v\mid(d,e)}V(v)$
and $\sum_{v\mid d,\,d\in\mathcal D}\kappa(d)\eta_d=y_v$.
The total error is $O(D_0^6)$ by $2^{\omega([d,e])}\le de$.

For $\ell=1$, ordered factorizations of a squarefree integer give
$$
 G_1\ge\sum_{\substack{u,v\le\sqrt{D_0}\\u,v\ {\rm odd}}}
            \frac{\mu^2(uv)}{uv}\gg x^2 .
$$
Indeed, the odd harmonic sum is at least half the full harmonic sum.
The fraction removed by $p'^2\mid u$, $p'^2\mid v$, or $p'\mid(u,v)$
over odd primes is at most
$3\sum_{j\ge1}(2j+1)^{-2}\le3(1/9+1/6)=5/6$ by the union bound.
For a general shift, separating prime factors dividing $\ell$ gives
$$
 G_1\le G_\ell\Xi(\ell),\qquad
 \Xi(\ell)=\prod_{p'\mid\ell,\,p'>2}\left(1+\frac2{p'-2}\right).
$$
Expanding the product and counting multiples shows
$\sum_{\ell\le T}\Xi(\ell)\le T\prod_{p'>2}(1+2/(p'(p'-2)))\ll T$.
By partial summation $\sum_{\ell\le4K}\Xi(\ell)/\sqrt\ell\ll\sqrt K$.
Now (9) follows since $C_\ell\ll Z\Xi(\ell)/x^2+Z^{3/4}$.

## 3. Choosing the moment orders from the actual gaps

Group the odd rows into orbits $\mathcal O$ under sign and inversion
modulo $L$. There are at most four rows in each orbit. Ignore empty
orbits. Let $\ell_{\mathcal O}$ be the smallest positive integer
$\ell$ such that an individual row in this orbit contains two
candidates at distance $\ell L$. If no such pair exists set
$m_{\mathcal O}=1$. Otherwise choose $m_{\mathcal O}$ to be the
smallest power of two at least $30\sqrt{K/\ell_{\mathcal O}}$.
In particular $m_{\mathcal O}\le M$. Charging each closest pair once
and using (9) gives
$$
 \begin{aligned}
 \sum_{\mathcal O}m_{\mathcal O}
 &\le\sum_a r_a+60\sqrt K\sum_{\ell\le4K}C_\ell/\sqrt\ell\\
 &\ll X/x+KX/x^2\ll X/x .                                \tag{10}
 \end{aligned}
$$
Only the elementary divisibility checks are used to determine these
orders.

For each stage $m=1,2,4,\ldots,M$ include all orbits with
$m_{\mathcal O}\ge m$. Project them onto representatives
$1\le a<L/2$ odd and, if necessary, pad with the first unused
representatives to size at least $\lceil N/x\rceil$. Write $k_m$
for the resulting size. For both parities and $0\le j<2m$, select
the [deterministic Fourier samples](SparseFourier.md) for this
support. There are at most $4100 k_m$ samples per parity and moment.
The schedule depends on no labels. Since
$$
 \sum_{m\ {\rm dyadic}\le M}m k_m
 \le8\sum_{\mathcal O}m_{\mathcal O}+2M(1+N/x)\ll X/x ,
 \tag{11}
$$
the total cost is as claimed. Here an orbit contributes at most
four coordinates at every stage through its order, and $M\ll K$.
In particular repeated use of a sample at different orders or stages
has already been charged. A [separate estimate](SievedGains.md)
controls Fourier error gains over the actual candidate integers across
all these stages. A [matching lower bound](GapBoundary.md) counts
orbits requiring the highest orders and gives a conditional limit on
$K$ for this class of shifted-power arguments.

## 4. Localizing at the first remaining candidate

Consider an orbit with $m_{\mathcal O}=m$, using the first $2m$
shifted moments in (7) restricted to its candidates. Suppose each
row and moment is known to error at most $E$, and all earlier
candidates in this orbit have been exactly removed. Let $n$ be its
smallest remaining candidate, in row $a$. Write
$$
 t=\log n,\qquad u=x-t,\qquad H_*=\max(1,u),\qquad
 y(v)=1-2(u-v)/H_* .
$$
With $T_j$ the Chebyshev polynomials of the first kind put
$$
 \mathcal F_m(y)=\frac1{m^2}
  \left(m+2\sum_{j=1}^{m-1}(m-j)T_j(y)\right),\qquad
 Q(v)=\mathcal F_m(y(v))^2 .
$$
This polynomial has degree $2m-2$, $Q(u)=1$, and coefficient
$\ell^1$ norm at most $7^{2m}$. Indeed $y(v)$ has coefficient norm
at most 3, so the recurrence gives $\|T_j(y(v))\|_1\le7^j$.
The weights defining $\mathcal F_m$ sum to one. For $-1\le y<1$
the squared geometric-sum identity gives
$$
 0\le\mathcal F_m(y)
 =\left(\frac{\sin(m\vartheta/2)}{m\sin(\vartheta/2)}\right)^2
 \le\frac{2}{m^2(1-y)},\qquad y=\cos\vartheta.
$$

Apply the coefficients of $Q$ to the first $2m$ moments in row $a$.
The direct term at $n$ is $z_n$. If there is a later direct term,
write its index as $n'=n+jL<Z$, $j\ge1$, and put $v=x-\log n'$.
Then $y(v)\in[-1,1)$ and
$$
 \frac{\log n'-\log n}{H_*}\ge \frac{j}{4K}.
$$
When $u\ge1$, use concavity of $\log$ on $[n,Z]$ to bound this ratio
below by $jL/(Z-n)$. Otherwise use the derivative lower bound $1/Z$.
Consequently $Q(v)\le(4K/(m^2 j))^2$. At the $i$th later candidate
in this row, $j\ge i\ell_{\mathcal O}$. By (6) the sum of absolute
later direct contributions is at most
$$
 128g(n)\sum_{i\ge1}\left(\frac{4K}{m^2 i\ell_{\mathcal O}}\right)^2
 \le \frac{4096}{30^4}g(n)<g(n)/168.
$$
When $m=1$ there is no later direct term and $Q=1$ suffices.

All remaining terms in the reflected row occur at $n'\ge n$ since
we took the first candidate in the entire orbit. Here $v=x+\log n'\le2x$.
By (6), (8) and the coefficient bound the total reflected contribution
has magnitude at most
$$
 4K\cdot128\,e^{-x/4000}(14x)^D g(n)<g(n)/1000
$$
for sufficiently large $x$. This includes the reflected term at $n$
when the row is self-inverse. On dividing by $\theta_n g(n)$ we thus
obtain the target digit with absolute error at most
$$
 1/168+1/1000+7^{2m}E/g(n).                                      \tag{12}
$$
In particular nearest-digit rounding is exact if $g(n)>1000\cdot7^{2m}E$,
since $1/168+2/1000<1/84$, half the minimum gap in (8).

## 5. Error propagation and a stopping rule

At the start of a stage assume that in earlier stages every candidate
was either exactly identified or left undecided with $n>X$ and
$g(n)\le U$. Initially take $U=0$. Subtract all identified contributions
from the measured Fourier samples. Every undecided candidate from a
previous stage satisfies
$$
 |x-\log n|<\log2<1,\qquad n^{-\delta}(x+\log n)^j
 \le e^{-x/4000}(2x)^D\le1\qquad(0\le j<D).
$$
These terms can therefore be left in the spatial error, with total cost
at most $4JU$ per combined coordinate. The tails $n\ge Z$ cost $O(KB)$
by (5). All unresolved orbits of the current and later stages are in the
selected support. By the sampling lemma the gain from ambient and
measurement errors in maximum norm is at most
$$
 2+256(N/k_m)(1+\lfloor\log_2 k_m\rfloor)=O(x^2).
$$
Removing the phases and separating the two parities therefore yields
all required rows of these orbits to error
$O(x^2(JU+KB+B))$. Use the uniform budget
$$
 E=x^6(U+B).
$$
This allows for numerical error as well since $J\le4K\le4x$.
In particular, for each successive removal within an orbit one may
recompute the subtraction of the already identified terms from the
initial rows to error $B$. There is no accumulation of one rounding
error per removed candidate in the data model.

Process just the orbits with $m_{\mathcal O}=m$. In each one, repeat
the following at the smallest remaining candidate $n$ until the orbit
is exhausted or a stop occurs. Put $T=7^{2m}E$.

* If $g(n)>1000T$, use (12) to identify the digit and remove its
  contribution in both the direct and reflected rows using that digit.
* If $g(n)<2000T$, one may stop on this orbit. Leave all remaining
  candidates undecided.

The overlap makes both options effective by strict comparisons.
In the first option the strict margin in (12) also allows numerical
rounding. In the second, (6) gives $g(n')\le256000T$ for every
remaining candidate in this orbit. A valid new bound on all such
weights, including earlier stages, is
$$
 U_{\rm new}=x^{10}7^{2m}(U+B).
$$
Iterating this deterministic recurrence up to any stage gives
$$
 U_{\rm new}\le
 B\exp\big(4M\log7+O((\log x)^2)\big)
 <\tfrac14 B e^{\lambda_1\sqrt x}                           \tag{13}
$$
for sufficiently large $x$. Indeed the sum of the stage parameters
is less than $2M$, and
$$
 4M\log7\le240\cdot10^{-7}\log(7)\sqrt x
             <6\cdot10^{-5}\sqrt x=\lambda_1\sqrt x .
$$
Equation (3) proves that the stop always leaves only $n'>X$.
This closes the induction, including the use of the first inequality
at the start of this section. In particular this proof does not
require recovering any of the unresolved tail digits to high
precision.

The digit one identifies the candidate primes. Restore the known
terms and 2, then form the ordered pair sets by addition.
Equations (11) and (13), together with the uniform spectral bounds,
complete the proof.

## 6. An alternative without a preliminary sieve

If preliminary trial division is omitted, one can still use the
same range of $K$ with $O(X/\sqrt K)$ aggregated sums and
$O(X\log X/\sqrt K)$ bits. Use both complete parity sectors at each of
the first $2M$ moments, with ordinary Fourier inversion. Use all odd
integers $3\le n<Z$ as positions. Their spacing is at least $L$ in any
one row. Process through $X$ in increasing numerical order over all
orbits. Any remaining reflected position $n'$ when processing $n$
satisfies $n'\ge n$ and $nn'\equiv1\bmod L$, whence $n'\ge\sqrt L$.
This gives the reflected error estimate of §4 even without (8), since
$L=Z/(4K)$. The direct estimate uses $m=M$ and minimum gap one.
There is a single stage, so $E=x^6 B$ suffices and (3), (13) guarantee
$g(n)>1000\cdot7^{2M} E$ for all $n\le X$.

For a perfect power $n=b^r$, with the largest possible exponent $r>1$,
the earlier decision at $b$ gives the digit $1/r$ if $b$ is prime
and zero otherwise. Identifying perfect powers here requires only
integer root and equality tests. For other $n$ the digits are zero
or one, so (12) suffices directly. Subtract each identified amplitude
before continuing. This version uses no table of labels or prior sieve.
It need not have the linear bit bound of the theorem.

## 7. Scope of the checks

[DyadicKernel.decode](DyadicKernel.lean) proves the finite rounding step in Lean. For dyadic $m$, the normalized unsquared Fejér factors satisfy
$$
 \mathcal F_{2m}(y)=\mathcal F_m(y)(1+T_m(y))/2,\qquad
 m^2(1-y)\mathcal F_m(y)=1-T_m(y).
$$
The Lean proof uses these identities and composes moment estimators to track the amplification. In the notation of §4 the $i$th later candidate (index $i-1$ in the file) satisfies $m^2(1-y)\ge450i$ by the choice of $m$. Multiply the data by the known leading sign. Absorb the reflected row into the raw moment error before filtering. Its size in any one order is at most $4K\cdot128 e^{-x/4000}(2x)^D g(n)$. Even after multiplication by $7^{2m}$ this is less than $g(n)/1000$. Together with the measurement bound the amplified error is at most $g(n)/500$. The checked result identifies the unique digit with residual below $g(n)/84$. The hypotheses on those moments, the analytic estimates, the sieve and the full iteration are proved on paper.

The [companion script](verify_log_period.py)
checks the numerical margins by ball arithmetic, the two-class sieve
quadratic form by exact rational arithmetic, the gap charges and stage
accounting on finite arithmetic masks, and shifted-moment localization
on synthetic rows with an inverse term. It does not compute zeros or
test the asymptotic theorem at large conductors. Run with Python 3 and
python-flint 0.9.0.

~~~sh
python -m pip install python-flint==0.9.0
python -B verify_log_period.py > verify_log_period.log
~~~
