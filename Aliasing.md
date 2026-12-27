# Resolving repeated residues with one real test

The [one-sided construction](Seams.md#4-a-common-packet-of-low-zeros) isolates a single integer in each tested orbit. Here we allow many
integers in an orbit. We also retain only a chosen subset of the odd
primitive characters of the *same* conductor. The height grows with
the number of occupants. For a complementary regime of constant height
see [Gaussian](Gaussian.md).

**Theorem.** Let $q=2^s$, $s\ge6$, and let $L=2^\ell$ with
$4\le L\le q/2$. The integer cutoff $X\ge3$ is arbitrary. Put
$$
 K=\lceil X/L\rceil,\qquad r=2s+16K+16,\qquad T=24r,\qquad
 \eta=2^{-2\ell-9K-6}.
$$
Choose one odd primitive character $\chi_*$ modulo $q$. Form
$$
 \mathcal C_{q,L}=\{\chi_*\psi\colon \psi\text{ even modulo }L
                         \text{ and lifted to }q\}.
$$
There is an effectively constructible real test $g$, independent of
all prime labels and zero data, such that one number per character
$$
 S_\chi=-\sum_{|\Im\rho_\chi|\le T}G(\rho_\chi),\qquad
 G(z)=\int_{\mathbb R} g(t)e^{zt}\,dt
 \tag{1}
$$
determines **all primes through $X$**, allowing additional mean absolute
error $\eta/16$ across the characters. Use the actual nontrivial zeros
with real parts and multiplicities, including central zeros. No GRH
assumption is needed. Integer roots are used for proper powers.
Every ordered pair of primes of sum at most $X$ is then known.
There is a second decoder with no parameter search using two explicit
tests on precisely the same zeros.

The set has $L/4$ members, all odd primitive modulo $q$. Indeed
$\psi(1+q/2)=1$ and $\chi_*(1+q/2)=-1$, which excludes every smaller
conductor. For $L=q/2$ the set is the full sector of $q/8$ characters
and only $q/16$ packets need measurement by conjugation. For smaller
$L$ no such saving is needed or assumed.

* At $X=q$, take the largest dyadic $L\le q/s$. Then $K\le2s$,
  so $O(q/\log q)$ characters suffice with $O(\log q)$ height and
  $O(\log q)$ bits per aggregated packet.
* At $L=q/2$, the same orders of height and precision allow $X=qs$.
  Thus the recoverable interval can exceed the conductor by a
  logarithmic factor.
* For fixed $q$ and $L=4$ only one character is used, with height and
  precision $O(X)$. This is a weighted sum of many zeros.

These are tradeoffs among input quantities. They do not give an
efficient way of finding the zeros or a computational speedup over a
sieve. A packet is a single complex number after aggregation. The list
of roots used to form it can be much larger.

## 1. A pair of progressions

Let $d(n)$ be the largest positive integer $d$ for which $n=u^d$
with integer $u\ge2$. Write $u(n)$ for this root. Both are determined
by integer root tests. For odd $n\ge3$ write
$$
 b_n=\Lambda(n)/\log n=\epsilon_{u(n)}/d(n),\qquad
 \epsilon_a=\mathbf1_{a\ {\rm prime}}.
$$
The finite reconstruction also works with arbitrary independent
bits $\epsilon_a$ on the odd integers $a\ge3$ that are not proper
powers. Only the actual prime choice is linked to (1).

Take $Y=3X/2$. For the moment let $0\le w_n\le1$ be any known window
equal to one through $X$ and zero above $Y$. Use a parameter
$-1/2\le\lambda\le1/2$ and put
$$
 A_\chi=\sum_{\substack{3\le n\le Y\\n\ {\rm odd}}}
 \chi(n)b_n w_n 8^{-n/L}\big(1+\lambda\sin(2\pi n/L)\big).
 \tag{2}
$$
For each odd $1\le a<L/2$, set
$I_a=\{3\le n\le Y:n\equiv\pm a\bmod L\}$ and
$\theta_n=\chi_*(n)\overline{\chi_*(a)}$ on $I_a$.
Orthogonality of the even characters modulo $L$ gives
$$
 \frac4L\sum_{\chi\in\mathcal C_{q,L}}\overline{\chi(a)} A_\chi
 =\sum_{n\in I_a}\theta_n b_n w_n8^{-n/L}
         \big(1+\lambda\sin(2\pi n/L)\big).
 \tag{3}
$$
Each $\theta_n$ is a known unit complex number. The two progressions
in $I_a$ carry opposite values of the sine. Within each progression
successive terms have a ratio $1/8$ in their geometric weights.
There are at most $J=3K+2$ occupants of any $I_a$.

## 2. One parameter simultaneously separates all required decisions

Set $M=L4^J$ and $D=1/(L8^K)$, so that $\eta=D/(4M)$.
Consider all difference vectors on each $I_a$ with entries in
$\{0,\pm1/d(n)\}$ whose first nonzero entry occurs at some $n\le X$
and has absolute value one. In total there are at most
$(L/4)3^J\le M$ vectors. For a vector let $U,V$ be its two sums as
on the right of (3) with $b_n$ replaced by the difference entries
and $\lambda=0$, separated according to $+a,-a$. Write
$$
 A=U+V,\qquad B=\sin(2\pi a/L)(U-V).
$$
The full difference in (3) is $A+\lambda B$. In the progression
containing the first nonzero term the absolute value is at least
$(1-\sum_{j\ge1}8^{-j})8^{-n/L}=(6/7)8^{-n/L}$.
Since $\sin(2\pi a/L)\ge4/L$,
$$
 \max(|A|,|B|)\ \ge\ \sin(2\pi a/L)\max(|U|,|V|)>D .
 \tag{4}
$$
This uses only the triangle inequality, so no alignment of phases is
required.

Try the $M+1$ grid values $\lambda=-1/2+j/M$, $0\le j\le M$.
If $|B|\le D$, every value gives $|A+\lambda B|>D/2$.
If $|B|>D$, two distinct images are separated by more than $D/M$,
so at most one grid value can have $|A+\lambda B|<D/(3M)$.
Consequently there is a common grid value satisfying
$|A+\lambda B|\ge D/(3M)$ for all vectors. To find a valid value
one can run interval comparisons on the whole finite grid at
successively increasing precision and stop as soon as one value
certifies all strict inequalities $|A+\lambda B|>\eta$.
The slack ensures termination even if some other candidates are
exactly on a comparison boundary. All quantities used for this choice
are independent of the unknown bits.

Assume the mean absolute error from (2) to the supplied data is at
most $\eta/8$. Each left side of (3) then has error at most $\eta/8$.
Process $n$ in increasing order through $X$. For a proper power the
earlier root bit is already known. At any other $n$ try both choices
of its bit and all assignments $\{0,1/d(m)\}$ at later places $m$ in
the same orbit up to $Y$. These later assignments may disregard
consistency of powers. The true assignment has residual at most
$\eta/8$. Every choice with the wrong current bit has residual
greater than $7\eta/8$ by (4) and the grid construction. Thus
the choice admitting a residual below $\eta/3$ is unique. Residuals
can be evaluated with a small fixed fraction of $\eta$ as additional
rounding allowance by using the gap. Declare proper powers composite,
take the recovered bits for the other odd integers, and include $2$
separately.

## 3. Two fixed tests and a greedy decoder

For $\lambda=\pm1/2$ evaluate (3) on the same zero lists.
Call the two measurements $D_+,D_-$, with error at most $\eta/8$
each. The two progression sums without sine are recovered as
$$
 U,V=\frac12\left(\frac{D_++D_-}2
      \ \pm\ \frac{D_+-D_-}{\sin(2\pi a/L)}\right).
$$
The error per sum is at most $(1+L/2)\eta/16\le L\eta/16$.
After removing earlier terms in the corresponding progression,
multiply by $\overline{\theta_n}8^{n/L}$ and take the real part.
At $n\le X$ this differs from $b_n$ by at most
$1/7+8^K L\eta/16<1/2$. Thus threshold $1/2$ decides each new bit
and the proper powers are filled as before. This version never
enumerates later assignments.

## 4. A zero-only test and its tail

Use the positive averaging in
[FiniteHeight, §1](FiniteHeight.md#1-positive-translations-with-a-compact-support-budget).
Take $W$ to be the convolution of
$\mathbf1_{[1/2,\log X+1/6]}$ with the law of the sum of $r$
independent uniforms on $[-1/(6r),1/(6r)]$. Then $w_n=W(\log n)$
has the required properties. For the same convolution applied to
$\mathbf1_{[1/2,2/3]}$ write $W_0$. Its support is contained in
$[1/3,5/6]$, below $\log3$. Define
$$
 \begin{aligned}
 g_1(t)&=\frac{W(t)}{t}\,8^{-e^t/L}
          \big(1+\lambda\sin(2\pi e^t/L)\big),&
 g_0(t)&=\frac{W_0(t)}t,\\
 k(t)&=\frac{e^{-t}}{1-e^{-2t}},&
 \alpha&=\frac{\int_0^\infty g_1(t)k(t)\,dt}
              {\int_0^\infty g_0(t)k(t)\,dt},\qquad
 g=g_1-\alpha g_0 .
 \end{aligned} \tag{5}
$$
Set these test functions to zero off their supports. The denominator
is at least $e^{-5/6}(6/5)(1/6)>1/16$ by the integral of $W_0$.
The numerator is bounded by $(9/2)e^{-1/3}/(1-e^{-2/3})<14$.
Thus $0\le\alpha<256$. The real test $g$ is signed. Its correction
has no arithmetic effect since $\chi(2)=0$ and $W_0$ vanishes on all
odd $n\ge3$. It cancels the entire trivial-zero contribution, important
here because the orbit of $1$ can contain unknown labels. The
one-sided explicit formula in
[FiniteHeight, §2](FiniteHeight.md#2-one-truncated-transform-per-character)
now reads $A_\chi=-\sum_\rho G(\rho)$ without a pole or local
correction.

For the quantitative estimate let $H$ be the bilateral Laplace
transform of either $W$ or $W_0$. For $0\le\sigma\le1$, $j\ge0$
integral, $v\ge0$ and $\tau\ne0$, the endpoint calculation in
[FiniteHeight, §1](FiniteHeight.md#1-positive-translations-with-a-compact-support-budget)
gives
$$
 |H(\sigma+j-v+i\tau)|\le
 \frac{2Y^{\sigma+j} e^{-v/3}}{|\tau|}
             \left(\frac{6r}{|\tau|}\right)^r .
$$
Indeed both supports lie within $[1/3,\log Y]$.
Write $8^{-z}(1+\lambda\sin(2\pi z))$ as three exponentials.
The sum of the absolute coefficients is at most $3/2$ and the
exponent parameters have modulus below $7$. Expanding each in powers
of $z=e^t/L$ gives the shifts by $j$ in the displayed bound, with
absolute majorant $(3/2)e^{7Y/L}\le(3/2)e^{11K}$.
Integrate in $v$ to implement $1/t$. Absolute convergence on the
compact supports justifies the exchanges. We obtain
$$
 |G(\sigma+i\tau)|
 \le \frac{2048 Y e^{11K}}{|\tau|}
             \left(\frac{6r}{|\tau|}\right)^r.
$$
The same proof on $\Re z=-u$, $u\ge1$, includes the factor
$e^{-u/3}$, with the direct integral bound for $|\tau|\le1$.
In a fixed strip the same argument with a strip-dependent constant
suffices for the horizontal contour edges.

By the [unit-strip zero estimate](FiniteHeight.md#3-an-explicit-tail-bound)
each integer strip $v\le|\Im\rho|<v+1$, $v\ge T$, has at most
$4D_Tv/T$ zeros, where $D_T=\log q+\log(T+2)+9\le4r$.
The last inequality follows from $r\ge44$, $\log q\le r$ and
$\log(24r+2)\le r$. Hence
$$
 \begin{aligned}
 \sum_{|\Im\rho|>T}|G(\rho)|
 &\le \frac{4D_T}{T}\,2048 Y e^{11K}4^{-r}
                \left(1+\frac{T}{r-1}\right)\\
 &\le 2^{16}Y e^{11K}4^{-r}\\
 &\le 2^{17+\ell+17K-2r}\le\eta/16 .
 \end{aligned}
$$
Here $Y\le2KL$, $K\le2^K$ and $e^{11}<2^{16}$.
Adding the allowed mean packet error proves the claim in §2 and the
analogous claim for each test in §3.

Each exact arithmetic sum is bounded by
$(3/2)\sum_{n\ge1}8^{-n/L}\le3L/(2\log8)$. Thus
$O(\ell+K)$ bits per real and imaginary part of an aggregated packet
suffice, including integer bits. This count concerns the input to
the decoder. It does not bound the working precision for locating
zeros, for evaluating the transforms, or for calibrating the test.

## 5. Two limitations

**Continuous amplitudes.** With $L=q/2$, put $m=q/4$.
For every retained character
$\chi(m-1)=\chi(m+1)$ because $m+1=L-(m-1)$ and both
$\chi(-1)$ and $\chi(1+L)$ equal $-1$. Hence a single common
real weight gives collinear columns for these two positions as
soon as both are admitted. Arbitrary real amplitudes cannot be
recovered uniformly, even if restricted to a positive box with
nonempty interior. Conjugate packets cannot increase this rank.
For a binary collision under equal weights at the two positions,
take $X=m+1$. No higher powers of either position occur through
$Y=3X/2$. Both positions are eligible for independent labels.
Indeed $m=2^j$ with $j\ge4$. An odd exponent greater than one in
$u^d=2^j\pm1$ would give a nontrivial odd factor of $2^j$ on
factoring $u^d\mp1$. A square is excluded for the minus sign modulo
eight, and for the plus sign its root would be between two powers
of two differing by two, forcing $j=3$. Exchanging the two labels
leaves the measurements unchanged. Our one-test result uses a varying
weight and a discrete set of amplitudes.

**Independent bits and bounded precision.** Suppose a decoder has to
work for every assignment of the independent bits in §1, using $d$
complex measurements each bounded in modulus by $R$, with mean
absolute error $\delta>0$ allowed. There are
$X/2-O(\sqrt X\log X)$ independent bits through $X-2$, since each
proper power has some exponent from $2$ through $\log_2 X$, with at
most $\sqrt X$ possible bases for each exponent. Even recovery of
the corresponding ordered pair sets through $X$ retains every one
of those bits via $(2,n)$ at sum $n+2$.

Around each noiseless output take a product of $d$ open complex disks
of radius $\delta$. Their interiors for different labels must be
disjoint. Comparing volumes inside the product of disks of radius
$R+\delta$ gives
$$
 2d\log_2(1+R/\delta)\ge X/2-O(\sqrt X\log X).
$$
Thus for polynomial $R$ and inverse-polynomial tolerance the order
$X/\log X$ of the character count at $q=X$ is attained and necessary
in this one-packet independent-bit model. Equivalently the total
precision budget has linear order. With one bounded packet the
precision must grow linearly, as happens here at fixed $q,L=4$.
The lower bound concerns a larger class of labels than the actual
primes. It is no lower bound for direct prime computation, or for a
decoder using additional arithmetic information.

## 6. Finite verification and scope

[verify_alias.py](verify_alias.py) evaluates the arithmetic sums and
the projections in Arb intervals. For $n>X$ it evaluates $W(\log n)$
using the distribution function of a sum of $r$ independent uniforms
on $[0,1]$ at $y=r(1-3\log(n/X))$. For $0\le y\le r$ this is
$$
 \frac1{r!}\sum_{j=0}^{\lfloor y\rfloor}(-1)^j
              \binom rj(y-j)^r.
$$
The script also uses symmetry about $r/2$. It checks the grid choice
against every required difference up to sign in four cases and checks
the two-test decoder in seven cases. The arithmetic signals are
generated both from actual prime labels and from a fixed independent
binary example. A concentrated perturbation tests mean error.
The [recorded run](verify_alias.log) includes $q=64,L=8,X=256$ with
96 occupants of one orbit. To reproduce it run

~~~sh
python -m pip install python-flint==0.9.0
python -B verify_alias.py > verify_alias.log
~~~

This checks the finite decoding and the displayed numerical tail
majorant. It does not compute the zeros for these cases. The analytic
argument turning a sufficiently accurate list of zeros into the
arithmetic input remains a proof on paper.
