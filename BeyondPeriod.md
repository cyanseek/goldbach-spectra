# Recovering primes beyond a period from zeros below height one

For a large power of two $q$, a prime $n$ and $n+q$ have the same
character values modulo $q$. Can very low zeros at a **single conductor**
still separate many integers occupying each residue class? We use the
same zero ordinates several times with different weights. Exchanging
odd and even character parity first distinguishes the signs of a residue.
A second projection pairs each residue with its inverse. Polynomial
moments then separate the integers on each progression.

## 1. A quantitative statement

**Theorem.** There is an absolute $c>0$ such that for all sufficiently
large $q=2^s$ and every integer $1\le K\le c\sqrt{\log q}$ the following
holds. Put $X=Kq$. It suffices to take the actual nontrivial zeros
through height **$19/20$** of a deterministically chosen collection of
primitive characters of conductor $q$ to recover every prime through $X$
and all ordered Goldbach pairs of sum at most $X$. No GRH hypothesis is
used. Take $c=10^{-12}$ for definiteness.

* The number of selected **character and moment pairs** is
  $O(X/\log X)$. In particular the number of distinct characters
  is at most this large. Both parities are allowed.
* Each such pair supplies one complex weighted sum of zeros, with
  $O(\log X)$ bits sufficient per component, allowing arbitrary errors
  within the bounds below. In total the aggregated data require $O(X)$
  bits. A character used at several moments is charged for every one.
* At most $O(X)$ zero terms are needed, **even counting a reused zero
  again at every moment**. Storing each individual root to logarithmic
  precision instead of aggregating would give a different bit count.
* The design and the auxiliary archimedean constants depend only on
  the stated parameters. The arithmetic preparation tests divisibility
  by integers through $(2X)^{1/8}$ and includes 2 separately. It is
  given no table of prime labels. A variant without these divisibility
  tests is in §8.

Thus even the ratio of the recovered length to the conductor can grow
without bound. If one only needs $X=q$, the number of weighted sums is
$O(q/\log q)$ at the same height. These are information bounds. We do
not claim a fast algorithm, a practical threshold for the asymptotics,
or positivity of the representation count at every even integer.

The construction uses the [positive translations](GaussianBarrier.md)
inspired by [OpenAI, Lemma 6.7](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Artin-holomorphy-and-positive-interpolation-December-25-2026/paper.pdf),
the [interior weight](SparseGaussian.md) and the [deterministic sampling
lemma](SparseFourier.md). Here the interior weight has a very narrow
Fourier support. The signed moments, the coupled inverse rows and the
accounting for different numbers of moments at different residues
are essential to the argument.

## 2. A test with an interior margin

Put
$$
 Z=2X,\qquad x=\log Z,\qquad L=q/2,\qquad N=q/8,\qquad \lambda=10^{-5}.
$$
Use [the positive test of GaussianBarrier, (1)](GaussianBarrier.md#1-a-positive-test)
at this value of $x$. Denote that test and its transform by $f_0,F_0$.
In particular $\beta=499/1000$, $\delta=1-2\beta=1/500$,
$p=201/200$, $D=3/10$, $h=5/2$, $u=p-\beta$ and
$$
 H(z)=(2+\cosh(hz))/3,\quad
 c_0=\frac{1-2Du}{H'(u)/H(u)},\quad
 F_0(z)=e^{Dx(z-\beta)^2}H(z-\beta)^r,\qquad |r-c_0 x|\le1 .
$$
Choose $r$ by rounding a fixed rational approximation to $c_0 x$
of error below $1/4$. With
$$
 B=e^{-2}\sqrt{\frac{x}{4\pi D}}F_0(p)e^{-px}
$$
the pointwise estimates from [§2 there](GaussianBarrier.md#2-the-arithmetic-terms)
are valid at every sufficiently large real $x$. In particular
$(\log n) f_0(\log n)\ge B$ for $3\le n\le Z$, and at $t=x+w$,
$w\ge0$, the upper bound for $t f_0(t)$ is
$e^2B(1+w/x)e^{-pw}$.

Use the entire even factor
$$
 C(t)=\cosh^2\left(\frac{\lambda}{2}\sqrt{x^2-t^2}\right).
$$
It lies in $[0,1]$ for real $|t|\ge x$. For $0\le t\le\log X$
we have $x^2-t^2\ge2x\log 2-\log^2 2\ge x$ for large $x$.
Consequently, for $g(n)=(\log n) f_0(\log n)C(\log n)$ and
$v_n=(\log n)/x$,
$$
 \begin{aligned}
 g(n)&\ge \tfrac14 B\exp(\lambda\sqrt x) &&(3\le n\le X),\\
 g(n)v_n^j&\le e^2 B(n/Z)^{-1-1/400}
    &&(n\ge Z,\quad 0\le j\le 8K).
 \end{aligned} \tag{1}
$$
The second inequality uses $(j+1)/x\le1/400$ for large $x$.
The factor $C$ gives the extra margin needed for inversion even when
a progression contains a growing number of unknown amplitudes.

## 3. A spectral bound uniform in the moment order

For integers $0\le j\le8K$ use the real test and transform
$$
 f_j^*(t)=(t/x)^j C(t)f_0(t),\qquad
 F_j^*(z)=\int_{\mathbb R} f_j^*(t)e^{zt}\,dt .
$$
The supplied datum is the negative sum of $F_j^*(\rho_\chi)$ over
$|\Im\rho_\chi|\le19/20$, with multiplicities, to absolute error
at most $B$. This prescription includes zeros off the critical line.

First $C(t)$ is the Fourier transform in the angular frequency
convention of a positive measure $\mu$ supported in $[-\lambda,\lambda]$
of mass at most $e^{\lambda x}$. To see this, for $a\ge0$ write
$C_a(t)=\cosh(a\sqrt{x^2-t^2})$. Variation of constants gives
$$
 C_a(t)=\cos(at)+x^2\int_0^a
             \frac{\sin((a-b)t)}t C_b(t)\,db.
$$
Iterate from $\cos(at)$. The first term corresponds to two equal
point masses, and $\sin(yt)/t$ is the transform of half the indicator
of $[-y,y]$. Each iterate adds a positive measure supported in $[-a,a]$
and the mass series is $\sum_{k\ge0}(ax)^{2k}/(2k)!$. The sum therefore
converges and solves the integral equation. Squaring at $a=\lambda/2$
convolves two measures. It follows that
$$
 F_j^*(z)=x^{-j}\int F_0^{(j)}(z+i\xi)\,d\mu(\xi).
$$

Use Cauchy's derivative formula on radius $1/x$. If $0\le\Re z\le1$
and $0.95+l\le|\Im z|<1.95+l$ with integer $l\ge0$, the circle for
$z+i\xi$ has real part between $-0.001$ and $1.001$, and absolute
imaginary part at least $0.9499+l$ for large $x$. Throughout this range,
$$
 |F_0|\le4F_0(p)e^{-(1.01+l/10)x}.
$$
Indeed the calculation in [GaussianBarrier, §3](GaussianBarrier.md#3-uniform-decay-outside-the-retained-heights)
allows this range of real parts since $|\Re z-\beta|\le0.502<u$,
also on the enlarged strip. In the first row of its frequency table
replace $0.95$ by $0.9499$. The loss $D(0.9499)^2-c_0\log R$ is still
greater than $1.011$, where $R$ is the same four-corner upper bound
with the new starting point. Higher bands use $D(1.9499)^2>1.11$.
The [interval check](verify_beyond.py) includes the modified endpoints.

We conclude that $|F_j^*(z)|\le4j! e^{\lambda x}F_0(p)e^{-(1.01+l/10)x}$.
The unit-height count for primitive characters is $O(x+\log(l+3))$,
using [the logarithmic derivative bound](FiniteHeight.md#3-an-explicit-tail-bound).
It also holds on strips 0 and 1 by the identical argument for both
parities, with no pole term. Since $\log((8K)!)=O(\sqrt x\log x)=o(x)$
and $1.01-\lambda>p$, the discarded sum has modulus less than $B$ for
each measured pair. All retained values have size $\exp(O(x))$ by the
same transform formula and the elementary bound
$|H(z)|\le H(\Re z)$ on vertical lines. Also $F_0(p)\ge1$.
This proves the bit and zero counts per measurement.

## 4. The two parities and the inverse progression

Write $w_n=\Lambda(n)f_0(\log n)C(\log n)$ for $n\ge2$.
For any primitive character of parity $\nu\in\{0,1\}$ the completed
functional equation gives
$$
 \sum_{n\ge2}w_n v_n^j
 \big(\chi(n)+(-1)^j n^{-\delta}\overline{\chi(n)}\big)
 =-\sum_{\rho_\chi}F_j^*(\rho_\chi)+C_{\nu,j}.
 \tag{2}
$$
Here $C_{\nu,j}$ is a known character-independent constant within
the sector. Explicitly it is the integral on $\Re z=-1/2$ with
measure $dz/(2\pi i)$ of
$$
 F_j^*(z)\left(\log(q/\pi)
 +\tfrac12\psi((z+\nu)/2)+\tfrac12\psi((1-z+\nu)/2)\right)
$$
minus $\mathbf1_{\nu=0}F_j^*(0)$. This last term accounts for the
trivial zero crossed for even characters. Move the line from $3/2$
as in [the bilateral formula](Gaussian.md#1-the-bilateral-formula).
Gaussian decay holds throughout any fixed strip by the derivative
argument above. The reflected term uses
$f_j^*(-t)e^{-t}=(-1)^je^{-\delta t}f_j^*(t)$.
All constants are determined by $q,X,j,\nu$ alone. One may compute
them to error $B$ by truncation and quadrature with the same tail
bound on a fixed strip, with a strip-dependent exponential prefactor.
No special values of $L$-functions enter this correction.

For odd $1\le a<L$ let $b$ be the inverse of $a$ modulo $L$ in the
same range, and let $\epsilon_a=1$ or $-1$ according as $ab$ is
$1$ or $1+L$ modulo $q$. Write $I_a=\{n\ge3:n\equiv a\bmod L\}$ and
$\theta_n=(-1)^{\lfloor n/L\rfloor}$. For every primitive character
of conductor $q$ one has
$\chi(n)=\theta_n\chi(a)$ on $I_a$ and
$\overline{\chi(b)}=\epsilon_a\chi(a)$. Thus the coefficient of
$\chi(a)$, when summing over $1\le a<L$ odd, is
$$
 R_{a,j}=
   \sum_{n\in I_a}\theta_n w_n v_n^j+
   \epsilon_a \sum_{n\in I_b}\theta_n w_n n^{-\delta}(-v_n)^j .
 \tag{3}
$$
At a representative $1\le a<L/2$ odd, $\chi(L-a)=-(-1)^\nu\chi(a)$.
The odd sector therefore measures the sum of the rows $a,L-a$
and the even sector their difference.

For each parity choose a primitive base character $\chi_*$ of that
parity. The other characters in its sector are obtained by multiplying
by the characters of the cyclic quotient of order $N$ by
$\{1,-1,1+L,L-1\}$. Its generator may be taken to be 5, as in
[SparseGaussian, §4](SparseGaussian.md#4-sampling-and-inversion).
Consequently for each parity and moment, (2) is an ordinary
unnormalized length-$N$ Fourier transform of the combined rows,
multiplied before transformation by the known phases $\chi_*(a)$.
Once the two combined rows are recovered, remove these phases, take
real parts, and use half of their sum and difference.

In (3), all terms with $n\ge Z$ cost $O(KB)$ per row in total,
by (1). In one progression the sum of $(n/Z)^{-1-1/400}$ over this
range is at most $1+400 Z/L=1+1600K$. The reflected terms have the
extra factor $n^{-\delta}\le1$. This is a spatial error before the
finite Fourier transform. It need not sum absolutely to $O(KB)$
over all the rows together.


## 5. A bound on the number of surviving positions

For each odd $3\le n<Z$, test divisibility by integers from 2 through
$D_0=\lfloor Z^{1/8}\rfloor$. If there is a divisor, the least one
$d$ is prime. The value of $\Lambda(n)$ is then known. It is $\log d$
if $n$ is a power of $d$, and zero otherwise. Subtract these known
terms in (2). Only positions with no tested divisor are now unknown.

There are $O(X/x)$ unknown positions overall, and the number $r_a$ of
unknowns in any $I_a$ satisfies
$$
 r_a\le J,\qquad J=\max_a r_a\le
             \min(4K,150K/\log(2K)). \tag{4}
$$

For completeness, in any $V$ consecutive indices on a progression of
dyadic step, one class is excluded at every odd prime through
$D'=\lfloor V^{1/8}\rfloor\le D_0$. The argument of
[SparseGaussian, §3](SparseGaussian.md#3-selecting-a-sparse-set-without-primality-information)
with odd squarefree divisors gives at most $V/G+(D')^4$ survivors,
where $G=\sum_{d\le D',\,d\ {\rm odd}}\mu(d)^2/\varphi(d)$.
In that calculation divisibility by $[d,e]$ selects one index class,
so the remainder in each count is at most one. In the harmonic sum on
odd integers the union bound for odd square multiples removes a
fraction at most $\sum_{j\ge3} j^{-2}\le4/9$.
The sum on odd integers is at least half the full harmonic sum.
Thus $G\ge\frac14\log(D'+1)$. Use $V=4K=Z/L$ to obtain (4), since
$128K/\log(4K)+2\sqrt K\le150K/\log(2K)$.
Use the same argument on all integers through $Z$ for the total count.

In particular, for all sufficiently large $q$,
$$
 1\le J\le 400c\,\frac{\sqrt x}{\log x}.                 \tag{5}
$$
The upper bound follows from monotonicity of $K/\log(2K)$ for $K\ge2$,
checking $K=1$ separately. If no positions survive we may simply stop.
The lower bound for large $q$ also follows from Bertrand's postulate.
Group the odd residue classes modulo $L$ into orbits under sign and
inversion. Each orbit has at most four rows. Give the orbit the largest
$r_a$ of its rows, denoted $r_{\mathcal O}$.

## 6. Inverting the moments within one orbit

Consider an orbit of size parameter $r_{\mathcal O}\le d$ and use the
first $d$ moments starting with order zero. Assume that (3), restricted
to the unknowns below $Z$ in this orbit, is available with error at
most $E$ per row and moment. Replace each $w_n$ by the unknown signed
amplitude $\theta_n w_n$. Each direct row is a Vandermonde system with
nodes $v_n\in[0,1]$. Distinct nodes in a row are separated by at least
$L/(Zx)=1/(4Kx)$ by the mean value theorem. The inverse using the
first $r_a$ moments has maximum absolute row sum bounded by
$$
 H_d=(8Kx)^d .
$$
Indeed the sum of the absolute coefficients of the cardinal polynomial
$\prod_{m\ne n}(T-v_m)/(v_n-v_m)$ is at most
$(8Kx)^{r_a-1}$. The [finite proof](AliasMoments.lean) obtains the same
bound by cancelling one node at a time.

To incorporate inverse terms, use exactly $r_a$ equations at each
row $a$, ignoring higher available moments there. This is a square
linear system over the orbit, including when some rows are empty or
are fixed by inversion. Let $u_a$ be the maximum of $n^{-\delta}$
over the unknown positions of $I_a$, or zero if empty. Then
$$
 u_a u_b\le L^{-\delta} .
$$
Indeed the product of any two such positions is $1\bmod L$ and
strictly greater than 1. For any vector of signed amplitudes with
output bounded by $E$, let $W_a$ denote the maximum absolute amplitude
in row $a$, zero on the empty row. Direct inversion gives
$$
 W_a\le H_d(E+d u_b W_b),\qquad W_b\le H_d(E+d u_a W_a).
$$
For $d\le2J$, $(dH_d)^2L^{-\delta}<1/2$ by (5) and
$\log(8Kx)=O(\log x)$. Substitution therefore gives
$$
 W_a\le2H_d(1+dH_d)E .                                  \tag{6}
$$
At $E=0$ this proves injectivity, hence invertibility. Applying (6)
to the difference of two vectors gives exactly the claimed error
bound for inversion of noisy data. It is the product of the two
attenuations that matters, even when one of them is close to one.

## 7. Paying only for the moments that are needed

Taking the first $J$ moments at every occupied position could lose a
factor comparable with $J$. Instead, take stages $d=1,2,4,\dots$
through the least power of two at least $J$. At stage $d$ include
every orbit with $r_{\mathcal O}>d/2$. In particular the first stage
includes every nonempty orbit. Project these orbits onto representatives
$1\le a<L/2$. Pad this known set, if necessary, to size at least
$\lceil N/x\rceil$ using the first unused representatives, and
write $k_d$ for the resulting size.

For each parity and each $0\le j<d$, apply the [sparse Fourier
sampling lemma](SparseFourier.md) to this support. It selects at most
$4100k_d$ characters. This choice and the stages depend only on the
preliminary divisibility tests. We have
$$
 \sum_d d k_d\ll
    \sum_{\mathcal O} r_{\mathcal O}+(1+N/x)J\ll X/x .
 \tag{7}
$$
Indeed an orbit contributes at most four coordinates at each stage
with $d<2r_{\mathcal O}$, and the sum of these powers of two is less
than $4r_{\mathcal O}$. Each maximum is bounded by the sum within
its orbit. Equation (4) bounds the padding cost. This proves the full
observation count, including the cost of each moment.

At a stage, subtract the predicted contributions of the orbits already
solved. Every unsolved orbit is in the selected support. If all previous
amplitudes have error at most $U$, then the error in the spatial
coordinates from the subtraction has modulus at most $4JU$ at each
coordinate, by (3) and $v_n\le1$ for $n<Z$. The tails cost $O(KB)$
per coordinate. The errors in individual Fourier measurements,
including the zero truncation and the known archimedean correction,
cost at most $3B$ before numerical rounding. The known finite
subtractions may be performed to an additional error $B$.

Since $N/k_d\le x$ and $1+\lfloor\log_2 k_d\rfloor\le2x$,
the sampling lemma and removal of the two parities give each required
row and moment of the unresolved data to within
$$
 E\ll x^2(JU+KB+B).
$$
In particular previous errors are spatial errors, so no factor
proportional to the total number of previous positions occurs.
Now solve just the orbits with $d/2<r_{\mathcal O}\le d$ by (6).
For large $x$ a bound on all errors, old and new, is
$$
 U_{\rm new}=x^{20d}(U+B).
$$
For example $H_d\le x^{2d}$ for large $x$, and $d,J,K\ll\sqrt x$,
so all remaining factors fit in this bound. Starting with $U=0$
and summing the geometric stage lengths, which total less than $4J$,
gives a final bound $U\le Bx^{100J}$. By (5) and $40000c<\lambda/2$,
this is less than $B\exp(\lambda\sqrt x)/16$ for large $x$.
It is strictly less than $g(n)/4$ throughout the requested interval.

Undoing $\theta_n$, accept an unknown position $n\le X$ exactly when
its recovered amplitude exceeds $3g(n)/4$. This is correct by
$\Lambda(n)/\log n=1$ for primes and at most $1/2$ otherwise.
Use the exact decisions of §5 for known positions. Combining the
labels gives all the asserted ordered pair sets. Equations (7) and
the uniform moment bounds of §3 complete the proof.

## 8. A version without any preliminary sieve

The same method also separates arbitrary fixed multiples of the
conductor without prior divisibility checks. Use all primitive
characters of both parities at each moment and ordinary Fourier
inversion. Take $J=4K$ regardless of the input. There is one stage
with $d=4K$, so the bound in (6) is enough directly. This proves
recovery for every
$$
 1\le K\le c\sqrt{\log q}/\log\log q
$$
for sufficiently large $q$, with the same $c$, height and packet
precision. There are now $O(X)$ aggregated measurements and
$O(X\log X)$ bits. The proof uses no tests of candidate positions
except removing even integers and the number 1. It works unchanged
for the finite row inversion with arbitrary real amplitudes on the
unknown positions. The explicit formula itself is for the actual
von Mangoldt amplitudes.

## 9. Verification boundary

[AliasMoments.lean](AliasMoments.lean) proves node cancellation,
the separated moment estimate, the two-row stability and uniqueness
implications, and the errors under parity separation. [Reflected.lean](Reflected.lean)
contains the primality threshold. The analytic estimates, character
selection, sieve, dimension count and asymptotics are on paper.
The [companion script](verify_beyond.py) checks the modified numerical
strip bounds, the sign and inverse equations, the finite moment solves,
and the count at the successive stages. Its finite linear algebra uses
synthetic perturbations and a directly constructed arithmetic model.
It does not locate zeros for the large conductors of this theorem.

Run `python -B verify_beyond.py` with python-flint 0.9.0. At 512-bit
working precision the four finite models check 604 positions in 36
orbit systems, including self-inverse and empty rows. The script varies
the small filter to exercise unequal orbit sizes. It uses all Fourier
frequencies for these small inversions. [The sampling checks](verify_sparse_fourier.py)
test the separate step of retaining only selected frequencies. The
largest counting example has $q=65536,K=8$ and $279619$ surviving
positions. The [dyadic cost proof](AliasMoments.lean) bounds the
charge for each orbit and the sum over all orbits, before padding.
