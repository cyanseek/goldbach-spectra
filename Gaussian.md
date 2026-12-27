# Prime labels from Dirichlet zeros of constant height

The [height-three theorem](HeightThree.md) improves the cutoff at the same recovery length, with a smaller error tolerance and a four-conductor interval check. The height-eight proof below is entirely analytic.

For every $q=2^s$, $s\ge6$, take the odd primitive characters modulo $q$.
Write $M=q/8$, $m=2M$, $L=4M$, $x=\log M$ and $B=x/M^2$.
In particular $x>2$. The following uses the actual complex nontrivial
zeros, with their multiplicities. No hypothesis on their locations in
the critical strip is imposed.

**Theorem 1.** One number per character suffices to determine every prime
through $M$, and hence every ordered Goldbach pair for every sum through
$M$. Use just
$$
 S_\chi=-\sqrt{\pi x/2}\sum_{|\Im\rho_\chi|\le 8}
                 \exp(x\rho_\chi^2/8).
 \tag{1}
$$
Even a further mean absolute error of $B/64$ in these numbers is allowed.
There are $M$ characters, and just $M/2$ packets need to be measured by
conjugation. No gamma-factor data, special values, proper-power tests,
or additional arithmetic labels are supplied to the decoder. Include
the prime $2$ separately.

**Theorem 2.** For any fixed $T>1$, a modified Gaussian and a fixed
$c_T>0$ suffice through $c_Tq$ for all sufficiently large $q$, with
inverse-polynomial error tolerance. Both the window and the decoder
are given below.

The Gaussian has no time cutoff. The one-sided construction in [§4 of the earlier note](Seams.md#4-a-common-packet-of-low-zeros) used compact support. The Gaussian decay in frequency makes the height independent of
the conductor. Reflection in the explicit
formula introduces the inverse residue. We remove that contribution
by a two-by-two system, leaving only rapidly decaying arithmetic tails.
The bound is a determination result. It neither proves nonvanishing of
all the representation counts nor supplies a competitive algorithm for
computing them.

## 1. The bilateral formula

Take $0\le\beta<1/2$, $A>0$, $x>0$ and write
$$
 f(t)=\exp(-\beta t-At^2/x),\qquad
 F(z)=\int_{\mathbb R} f(t)e^{zt}\,dt
     =\sqrt{\pi x/A}\exp\big(x(z-\beta)^2/(4A)\big),
 \qquad \delta=1-2\beta .
$$
For an odd primitive character of conductor $q$, let
$w_n=\Lambda(n)f(\log n)$ for $n\ge2$. Then
$$
 \sum_{n\ge2} w_n\big(\chi(n)+n^{-\delta}\overline{\chi(n)}\big)
       =-\sum_{\rho_\chi}F(\rho_\chi)+C(q,f). \tag{2}
$$
Here $C(q,f)$ is independent of the character in this sector. Indeed,
integrate $-(L'/L)(z,\chi)F(z)$ with measure $dz/(2\pi i)$ on
$\Re z=3/2$ and move the line to $-1/2$. No pole of $L$ or trivial
zero is crossed. The functional equation gives
$$
 -\frac{L'}{L}(z,\chi)=
 \frac{L'}{L}(1-z,\bar\chi)+\log(q/\pi)
 +\tfrac12\left(\psi((z+1)/2)+\psi((2-z)/2)\right),
$$
where $\psi=\Gamma'/\Gamma$. The integral of the last two terms
against $F$ on the new line is $C(q,f)$. Expanding the first term gives
$-\sum_{n\ge2}\overline{\chi(n)}\Lambda(n) f(-\log n)/n$.
This yields (2) with the displayed plus sign, since
$f(-\log n)/n=n^{-\delta} f(\log n)$. Both arithmetic series converge
absolutely. The horizontal edges tend to zero on heights avoiding the
ordinates by $\gg 1/\log(q(2+|t|))$, by Gaussian decay and the
logarithmic derivative bound in
[FiniteHeight, §§2–3](FiniteHeight.md#2-one-truncated-transform-per-character).
These are classical primitive Dirichlet functional equation and
factorization inputs as recalled in
[*Artin holomorphy and positive interpolation*, §2.1](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Artin-holomorphy-and-positive-interpolation-December-25-2026/paper.pdf).
No positive interpolation assertion for a bilateral test is needed.

## 2. Removing the inverse residue

Let $H=\{1,-1,1+L,L-1\}$ modulo $q$. Every character in the sector has
the same restriction $\epsilon=(1,-1,-1,1)$ to $H$, in this order.
The kernel of reduction to $L$ is $\{1,1+L\}$, so these are precisely
the characters with that restriction. By character orthogonality
their average on a unit $u$ is $\epsilon(u)$ on $H$, zero elsewhere.
There are $\varphi(q)/4=M$ such characters. No member is real since
$1+L$ is the square of $1+q/4$ modulo $q$.

The classes modulo $H$ have representatives the odd integers $1\le a<m$.
For odd $3\le a<m$, define $b$ by $1\le b<m$ and $ab\equiv\pm1\bmod L$.
It satisfies $b\ge3$ and the map $a\mapsto b$ is an involution.
Put $e=\epsilon(ab)$ and
$$
 D(a)=\Re\,\frac1M\sum_\chi\overline{\chi(a)}S_\chi,\qquad
 P(a)=\frac{D(a)-e\, b^{-\delta}D(b)}{1-(ab)^{-\delta}}. \tag{3}
$$
Here $S_\chi$ uses the appropriate negative truncated sum of $F$, possibly
perturbed. Applying the average to (2) kills $C(q,f)$. The direct term
has support $n\equiv\pm a\bmod L$, the inverse term $n\equiv\pm b\bmod L$.
Their only representatives in $[1,m)$ are $a$ and $b$, respectively.
Consequently
$$
 D(a)=w_a+e\,b^{-\delta}w_b+E(a),\qquad
 D(b)=w_b+e\,a^{-\delta}w_a+E(b).
$$
If $a=b$ the same formulas hold, using the same datum. In all cases
$$
 |P(a)-w_a|\le\frac{1+b^{-\delta}}{1-(ab)^{-\delta}}
                    \max(|E(a)|,|E(b)|). \tag{4}
$$
Each $E$ contains a direct and a reflected arithmetic tail above $m$,
a zero tail and the projected measurement error. The average is a
contraction from mean absolute error to pointwise error.

## 3. Numerical constants for height eight

Set $\beta=0$, $A=2$, $T=8$, $x=\log M$ as in Theorem 1. The scale
$g(n)=(\log n)f(\log n)$ satisfies
$$
 g(a)\ge B\quad(3\le a\le M),\qquad
 g(n)\le B(n/M)^{-7/2}\quad(n\ge M).
$$
For the first inequality, with $t=\log a\ge1$ use
$2(x^2-t^2)/x\ge 2(x-t)\ge\log(x/t)$.
For the second set $u=\log(n/M)\ge0$ and use
$(1+u/x)\exp(-4u-2u^2/x)\le\exp(-7u/2)$.

For any representative $a$ the omitted direct indices in increasing
order are $jL-a,jL+a$ for $j\ge1$. Their $k$th member is at least
$km=2kM$. The same bound holds for the reflected progression with $b$.
The reflected weights carry the further factor $1/n\le1/16$. Since
$0\le\Lambda(n)\le\log n$, the two arithmetic tails cost at most
$$
 B(1+1/16)2^{-7/2}\sum_{k\ge1} k^{-7/2}
 < B\frac{17}{16}\frac{1}{11}\frac75
 =B\frac{119}{880}. \tag{5}
$$

For $v\ge2$ integral, the number of zeros with
$v\le|\Im\rho|<v+1$ is at most $4(\log q+\log(v+2)+9)$,
including both signs, by [FiniteHeight, §3](FiniteHeight.md#3-an-explicit-tail-bound).
For $v=8+j$, $j\ge0$, the parenthesis is at most $8x(1+j)$ by
$\log q\le2x$, $\log 10+9<6x$ and
$\log(10+j)\le\log10+j/10$. The transform has absolute value at most
$\sqrt{\pi x/2}\, M^{-(v^2-1)/8}\le xM^{-63/8-2j}$ on this strip.
Thus the whole omitted zero sum per character costs at most
$$
 32 x^2M^{-63/8}(1-M^{-2})^{-2}
 \le34x^2M^{-63/8}<B/256. \tag{6}
$$
The last step uses $x\le M$ and $M^{39/8}>34\cdot256$ for $M\ge8$.
The real parts of all zeros are retained. This argument includes
possible off-line zeros.

The factor in (4) is at most $3/2$ since $a,b\ge3$. Hence for every
tested $a$
$$
 \left|\frac{P(a)}{g(a)}-\frac{\Lambda(a)}{\log a}\right|
 \le\frac32\left(\frac{119}{880}+\frac1{256}+\frac1{64}\right)
 <\frac{15}{64}<\frac14. \tag{7}
$$
The threshold $P(a)/g(a)>3/4$ decides primality because
$\Lambda(a)/\log a$ is $1$ at primes and at most $1/2$ otherwise.
Primes in $[2,M]$ determine all the corresponding pairs by addition.
This proves Theorem 1.

The number of zero terms is $O(q\log q)$, counting multiplicities. The
unit-strip argument also works for $v=0,1$ for these primitive characters,
or one may use the standard zero-counting estimate. Individual packets
have polynomial size by (1), so $O(\log q)$ bits for each real and
imaginary part suffice after aggregation. This count does not represent
the cost of finding and certifying all zeros.

## 4. Any fixed height above one

For Theorem 2 choose $0<d<1/4$ so small that
$1+4d+d^2<T^2$. Put
$$
 \beta=1/2-d,\quad A=1/4+d,\quad \delta=2d,\quad
 p=\beta+2A=1+d .
$$
Take $M_0=c_T q$, $x=\log M_0$, $B=x M_0^{-3/4}$, and use
$S_\chi=-\sum_{|\Im\rho|\le T} F(\rho)$ with (3). Here the sector
still has $q/8$ characters and $m=q/4$. Choose $0<c_T<1/4$ with
$$
 2(4c_T)^{1+d/2}(1+2/d)<1/32.
$$
For large $q$ one has $g(a)\ge B$ throughout $3\le a\le M_0$.
Indeed $\log t-\beta t-At^2/x$ is concave on
$[\log 3,x]$ and the smaller endpoint value occurs at $x$ for large
$x$. For $n\ge M_0$, $u=\log(n/M_0)$ gives
$$
 g(n)/B=(1+u/x)e^{-pu-Au^2/x}\le (n/M_0)^{-1-d/2}
$$
once $x\ge2/d$. The two arithmetic tails, using $n_k\ge km$ and
$n^{-\delta}\le1$ for the second, now cost less than $B/32$ together.

For $\Re\rho\in[0,1]$ one has
$$
 |F(\rho)|\le\sqrt{\pi x/A}\exp\left(
              x\frac{(1-\beta)^2-(\Im\rho)^2}{4A}\right).
$$
Each interval $T+j\le|\Im\rho|<T+j+1$ is covered by at most two
integer strips. Summing the resulting geometric majorant, the tail
is $O_T(x^{3/2} M_0^{((1-\beta)^2-T^2)/(4A)})=o(B)$ since
$$
 (1-\beta)^2+4A(\beta+A)=1+4d+d^2<T^2,\qquad \beta+A=3/4.
$$
For $a,b\ge3$ with $ab\equiv\pm1\bmod L$ one has $ab\ge L-1$.
The factor in (4) is therefore at most $3$ for large $q$. Allow the
same mean error $B/64$ as before and take the zero tail at most $B/64$.
The total error after (4) is at most $3B/16$, proving Theorem 2.
The argument gives a sufficient height. It gives no lower bound on
the height required by other tests.

## 5. The finite proof in Lean

[Reflected.recover_all](Reflected.lean) gives equality of the decoded
and true sets of ordered pairs once the projected arithmetic tails
and the mean transform error satisfy `Input`. Its notation uses $m=q/4$.
Set $u_a=e/b^\delta$, $v_a=e/a^\delta$ with `invRow` sending $a$ to
$b$. Take $f$ in `Input` to be the exact vector of projected arithmetic
coefficients on the representatives, before any truncation of arithmetic
terms. This use of $f$ in Lean is distinct from the test on the real
line. The sector transform of that vector is the original bilateral
sum by orthogonality, including the coefficient on the orbit of $1$.
The unknown constant in (2) cancels even if this orbit is large.

For Theorem 1 take $R=3/2$, arithmetic bound $119B/880$ and mean
packet error $B/256+B/64$, including the omitted zeros.
For Theorem 2 and [the translated test](GaussianBarrier.md) take
$R=3$, arithmetic bound $B/32$ and mean error $B/64+B/64$.
The formal argument covers the common offset, projection, elimination,
the two budgets and the final decision. Formula (2), the identification
of the inverse orbit and the analytic tail bounds are external to it.

## 6. Finite interval check

[verify_gaussian.py](verify_gaussian.py) imports the root verifier in
[certify.py](certify.py) and computes (1) and (3) in complex ball
arithmetic. For each conjugate pair it verifies one list of disjoint
Hardy sign changes and computes the total zero count on the finite
rectangle for both members. Equality of the counts certifies
completeness in these examples. See the
[argument-principle check](FiniteHeight.md#checking-completeness-of-the-root-list).
Every selected label was tested after adding the full radii for (5),
(6) and the permitted extra mean packet error. Only then does the code
compare against elementary primality tests and the ordered pairs for
every sum up to the specified limit.

| $q$ | $M$ | Height | Characters | Directly enclosed zeros | Terms with conjugation |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 64 | 8 | 8 | 8 | 36 | 72 |
| 128 | 16 | 8 | 16 | 84 | 168 |
| 256 | 32 | 8 | 32 | 199 | 398 |
| 512 | 64 | 8 | 64 | 456 | 912 |

The [recorded output](gaussian-results.json) used CPython 3.13.5,
python-flint 0.9.0 and 88-bit working precision. Run in the directory
containing both Python files.

~~~sh
python -m pip install python-flint==0.9.0 numpy==2.1.3 scipy==1.15.3
python -B verify_gaussian.py > gaussian-results.json
~~~

The two theorems are mathematical arguments. These finite tests do not
certify arbitrary zero lists and do not substitute for a proof of the
uniform analytic estimates.

A [further construction and a limitation](GaussianBarrier.md) lower
the sufficient height below one for a smaller fixed fraction of the
modulus and prove a positive height obstruction for a class of
nonnegative tests with uniform strip control.
