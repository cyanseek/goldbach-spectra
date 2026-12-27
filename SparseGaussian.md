# Constant-height prime reconstruction from a subfamily of characters

**Theorem.** For $q=2^s$, $s\ge400$, a deterministically specified
set of $O(q/\log q)$ odd primitive Dirichlet characters of conductor
$q$ suffices to recover every prime through
$$
 U=\exp\!\sqrt{x^2-\log^2(512x)},\qquad x=\log(q/4).
$$
In particular $U\ge q/8$, and $U/(q/4)\to1$. Each character
supplies one complex number computed from its actual nontrivial
zeros of height at most **eight**, retaining real parts and all
multiplicities. Each real and imaginary part needs $O(\log q)$ bits
after aggregation. The same data therefore determine all ordered
Goldbach pairs for all sums through $U$.

The design uses a preliminary divisibility filter with divisors at
most $(q/4)^{1/8}$, and integer tests for proper powers. It receives no
primality bits. No assumption on the locations of the nontrivial
zeros in the critical strip is imposed. The common test and the set of characters
are fixed before the measurements. The estimate is uniform in
the complex errors specified below. The result concerns determination
from the stated inputs. It gives neither an efficient method of
constructing the measurements nor a positive lower bound on every
representation count.

A bilateral window suppresses the higher representatives by an
explicit factor of order $(\log q)^2$ throughout the stated range.
A [finite Fourier sampling lemma](SparseFourier.md) permits errors on every ambient coordinate
when only a sparse set of positions can carry large unknown values.

## 1. Window and packets

Write
$$
 N=q/8,\qquad m=q/4=2N,\qquad L=q/2,\qquad
 x=\log m\ge256,\qquad B=x e^{-2x}.
$$
Use the common real nonnegative even function
$$
 f(t)=e^{-2t^2/x}\cosh^2\!\sqrt{x^2-t^2},\qquad
 F(z)=\int_{\mathbb R} f(t)e^{zt}\,dt .
 \tag{1}
$$
The square root causes no branch ambiguity. The factor is entire
in $t$ by the even power series, and it equals
$\cos^2\sqrt{t^2-x^2}$ for real $|t|\ge x$.
Each measured value is
$$
 S_\chi=-\sum_{|\Im\rho_\chi|\le8} F(\rho_\chi)
                 +\delta_\chi,\qquad |\delta_\chi|\le B . \tag{2}
$$
There is no supplied gamma-factor integral. The character-independent
contribution will be kept as an extra unknown at one coordinate.

The bilateral formula of [Gaussian, §1](Gaussian.md#1-the-bilateral-formula)
applies to (1), with $f(-t)=f(t)$. Thus with
$w_n=\Lambda(n)f(\log n)$ we have
$$
 \sum_{n\ge2}w_n\big(\chi(n)+\overline{\chi(n)}/n\big)
      =-\sum_{\rho_\chi}F(\rho_\chi)+C(q,f).
 \tag{3}
$$
All these characters have the same parity and conductor. The
functional equation on moving from $\Re z=3/2$ to $-1/2$ therefore
contributes the same $C(q,f)$ to each. The bound below gives the
required horizontal decay on this and any fixed strip.

For real $t,y$,
$$
 \left|\Re\sqrt{x^2-(t+iy)^2}\right|^2\le x^2+y^2 ,
$$
since $|x^2-(t+iy)^2|\le x^2+t^2+y^2$.
Shift the line of the integral in (1) to imaginary part
$x\,\operatorname{sgn}(\tau)$ for $z=\sigma+i\tau$. The Gaussian
controls the joining edges. Completing the square on the new line
gives
$$
 |F(\sigma+i\tau)|
 \le\sqrt{\pi x/2}\,
      \exp\big(x(\sigma^2/8+2+2\sqrt2-|\tau|)\big)
 \le x e^{(5-|\tau|)x}\qquad(0\le\sigma\le1).
$$
By the [unit-strip estimate](FiniteHeight.md#3-an-explicit-tail-bound)
there are at most $4(\log q+\log(v+2)+9)$ zeros in the strip
$v\le|\Im\rho|<v+1$ for $v\ge2$. At $v=8+j$ this is at most
$32 x(1+j)$. The omitted sum per character is therefore bounded by
$$
 32x^2 e^{-3x}(1-e^{-x})^{-2}<B. \tag{4}
$$
The retained terms have polynomial total size in $q$. Indeed the
bound on $F$ suffices, and the same strip count for $v=0,1$ follows
by the identical logarithmic derivative estimate at ordinates
$1/2,3/2$ for these odd primitive characters. Thus $O(\log q)$ bits
per component suffice to meet (2). This counts the aggregated inputs,
and does not specify the working precision for certifying the zeros.

## 2. Arithmetic tails and the signal gap

Put $g(n)=(\log n)f(\log n)$. The elementary Gaussian estimates give
$$
 g(a)\ge \frac{B}{4}(512x)^2\quad(3\le a\le U),
 \qquad
 0\le g(n)\le B(n/m)^{-7/2}\quad(n\ge m).
 \tag{5}
$$
Indeed, for $1\le t\le x$ we have
$2(x^2-t^2)/x\ge 2(x-t)\ge\log(x/t)$. For $t=\log a\le \log U$
we also have $x^2-t^2\ge \log^2(512x)$. Use $\cosh v\ge e^v/2$ for
$v\ge0$. For $t=x+u$, $u\ge0$, the cosine factor is at most one,
and $(1+u/x)e^{-4u-2u^2/x}\le e^{-7u/2}$.

Let $\mathcal A$ consist of the odd integers $1\le a<m$. Each class
modulo the subgroup
$H=\{1,-1,1+L,L-1\}$ of $(\mathbb Z/q\mathbb Z)^*$ has exactly one
representative in $\mathcal A$. The common restriction of the odd
primitive characters to $H$ takes the values $(1,-1,-1,1)$ in this
order. Denote this restriction by $\epsilon$. Write $b=b(a)$ for
the representative of the inverse class, so $ab\equiv\pm1\bmod L$.
For $a\ge3$ we have $b\ge3$. Write $e_a=\epsilon(ab\bmod q)$.
The contribution of the integers $1\le n<m$ to (3), on collecting
terms multiplying $\chi(a)$, is
$$
 d_a=w_a+e_a w_b/b\quad(a\ge3),\qquad d_1=0 .
$$
For the direct part at $a$, the omitted indices are $jL-a,jL+a$
in order, $j\ge1$. Their $k$th member is at least $km$. The inverse
part uses the analogous sequence at $b$, with an extra factor
$1/n\le1/m$. Since $0\le w_n\le g(n)$, (5) bounds the sum of the
two omitted parts at each coordinate by
$$
 B(1+1/m)\sum_{k\ge1} k^{-7/2}<2B .
 \tag{6}
$$
This holds at $a=1$ as well. For every fixed fraction of $m$ strictly
below one, the relative contamination is $O(\exp(-c\sqrt x))$ with
some $c>0$ depending on the fraction. Up to $U$ we retain an explicit
quadratic margin in $x$.

To check the range, $\log(512x)\le\sqrt{x\log2}$ for $x\ge256$
by checking the endpoint and differentiating. Hence
$x^2-(x-\log 2)^2\ge\log^2(512x)$, so $U\ge N$. Also
$$
 \frac Um=\exp\!\left(-\frac{\log^2(512x)}
       {x+\sqrt{x^2-\log^2(512x)}}\right)
    =1-O\!\left(\frac{(\log\log q)^2}{\log q}\right).
$$

## 3. Selecting a sparse set without primality information

Let $D=\lfloor m^{1/8}\rfloor$. Select all $a\in\mathcal A$ that
satisfy at least one of the following conditions.

* $a\le D$,
* $a$ is a proper power,
* $a$ has no divisor between $2$ and $D$, inclusive.

Add their inverse representatives. Every possibly nonzero $d_a$
is now covered, since $\Lambda(n)$ vanishes off prime powers.
Include $1$ even if no data there are desired. If necessary pad the
set to size $\lceil N/x\rceil$ using the first unused representatives.
Call the result $S$ and its size $k$.

Here is an elementary upper sieve to make $N/x\le k=O(N/x)$ explicit.
With $\mu$ the Möbius function and $\varphi$ Euler's totient, let
$$
 G=\sum_{l\le D}\frac{\mu(l)^2}{\varphi(l)},\qquad
 y_l=\frac{\mu(l)}{\varphi(l)G},\qquad
 \lambda_d=d\sum_{\substack{l\le D\\ d\mid l}}\mu(l/d)y_l
 \quad(1\le d\le D).
$$
We have $\lambda_1=1$ and $|\lambda_d|\le D$. By inversion on
multiples, $\sum_{d\le D,\,l\mid d}\lambda_d/d=y_l$.
The count of integers $n\le m$ with no divisor in $[2,D]$ is at most
$$
 \begin{aligned}
 \sum_{n\le m}\left(\sum_{\substack{d\mid n\\d\le D}}\lambda_d\right)^2
 &\le m\sum_{d,e\le D}\lambda_d\lambda_e/[d,e]+D^4\\
 &=m\sum_{l\le D}\varphi(l)y_l^2+D^4=m/G+D^4 .
 \end{aligned}
$$
Here $[d,e]$ is the least common multiple. The equality follows from
$\gcd(d,e)=\sum_{l\mid d,\ l\mid e}\varphi(l)$.
Removing multiples of squares from the harmonic sum costs at most
$\sum_{j\ge2} j^{-2}\le3/4$ of that sum, by a union bound. Consequently
$G\ge \sum_{l\le D}\mu(l)^2/l\ge\frac14\log(D+1)>x/32$.
The number of proper powers up to $m$ is at most
$\sqrt m\log_2 m$. Adding inverse representatives at most doubles
the count. This proves the claimed order. The sieve weights are only
for the size estimate. Only the three elementary tests above enter the construction
of the cover.

## 4. Sampling and inversion

The quotient $(\mathbb Z/q\mathbb Z)^*/H$ is cyclic of order $N$.
For example the class of $5$ generates it. In fact
$v_2(5^{2^j}-1)=j+2$ by repeated squaring, and all these powers
of $5$ are $1$ modulo four, so adjoining $-1$ doubles the subgroup
generated by $5$. Dividing by $H$ removes the sign and the order-two
element of the cyclic factor. Write $v(a)\bmod N$ for the exponent
of the class of $a$. Choose any odd primitive $\chi_*$ of conductor
$q$, and let
$$
 \chi_j(a)=\chi_*(a)\exp(2\pi i j v(a)/N)
$$
on units, extended by zero elsewhere. All these characters are odd
primitive. Define a vector supported on the selected coordinates by
$$
 z_{v(a)}=\chi_*(a)d_a-\mathbf1_{a=1}C(q,f).
$$
By (3), (4) and (6) each measured packet has the form
$$
 S_{\chi_j}=\sum_{a\in\mathcal A}
       (z_{v(a)}+u_{v(a)})e^{2\pi i j v(a)/N}+\Delta_j ,
 \qquad \|u\|_\infty\le2B,\quad |\Delta_j|\le2B .
$$
In particular the unknown common term has been included as one
unrestricted coordinate. The omitted arithmetic terms form *one*
ambient vector for every row, since the signs on $H$ do not depend
on $j$. The numerical and zero errors may depend arbitrarily on the
row within their stated budgets.

Now apply [the sparse Fourier theorem](SparseFourier.md) with known
set $v(S)$ and $E=2B$. It chooses $O(k)$ character indices from the
same conductor. Let $p$ be the reconstructed vector. Since
$N/k\le x$ and $1+\lfloor\log_2 k\rfloor\le2x$,
$$
 \|p-z\|_\infty\le2B(2+256 x(2x))
                   \le 1026 x^2 B .
$$
At odd $a\ge3$ set $D_a=\Re(\overline{\chi_*(a)}p_{v(a)})$.
Solving the two equations at $a$ and $b=b(a)$ gives the estimate
$$
 \widetilde w_a=\frac{D_a-e_a D_b/b}{1-1/(ab)}.
$$
It also applies when $a=b$. The amplification is at most
$(1+1/b)/(1-1/(ab))\le3/2$. Thus by (5), for every odd $3\le a\le U$,
$$
 \left|\frac{\widetilde w_a}{g(a)}
                 -\frac{\Lambda(a)}{\log a}\right|
 \le \frac{6156}{512^2}<1/32 .
$$
The threshold $3/4$ now detects exactly the odd primes through $U$.
Include $2$ separately and reject all other even integers, $0$ and $1$.

The total number of zero terms is $O(q)$ by the unit-strip count,
and the total bit count of the aggregated packets is $O(q)$. No
claim is made about the number of bits needed to store individual
zeros or about the time needed to perform the preliminary divisibility
tests and Fourier design. The $O(q/\log q)$ bound is asymptotic,
with conservative constants. The finite lemma can revert to all
characters until the ratio between dimension and support size is
sufficiently large.

## 5. Verification and scope

For the finite postprocessing one can use the same interface as
the [Gaussian recovery](Gaussian.md). Set the real vector of
representative coefficients to the computed $D_a$, with an arbitrary
real value at $1$. Use its exact sector transform as a *constructed*
input to the two-row lemma. This needs no further zero measurements.
In the notation of Reflected.Input, the common offset and transform
error are then zero, the allowed row discrepancy is $1026x^2 B$,
the minimum tested scale is $(512x)^2 B/4$ and the amplification
bound is $3/2$. This describes an interface to the finite statement.
The sparse sampling lemma, the construction of the input and the
analytic estimates here are proofs on paper.

[verify_sparse_fourier.py](verify_sparse_fourier.py) checks the basic
kernel against a full Fourier transform, verifies the signed orbit
projection and its inverse on a finite example, exercises the elimination
with arbitrary complex amplitudes and complex perturbations both
before and after the transform, verifies numerical constants and
checks small divisibility covers against prime powers. The two large
ambient dimensions in the [recorded output](verify_sparse_fourier.log)
describe synthetic tests of the linear algebra. The program uses the
kernel formula, including its exact row sum $N/m$ for the ambient
constant perturbation in the notation of the sampling lemma. It does
not materialize those full transforms or compute Dirichlet zeros.
The finite tests are separate from the analytic argument and from
the [height-eight root checks for the unmodified Gaussian](Gaussian.md).

~~~sh
python -m pip install python-flint==0.9.0
python -B verify_sparse_fourier.py > verify_sparse_fourier.log
~~~
