# The largest-prime cube in sparsely Schemmel totient numbers

See also the [unconditional proof for every order](DEFANT-CUBE-UNCONDITIONAL.md) using a mixed interval of primes.

Let $B_r$ consist of the positive integers with no prime divisor at most $r$.
For $n\in B_r$, write $S_r(n)=n\prod_{\ell\mid n}(1-r/\ell)$, the product
over distinct prime divisors. A positive integer $n\in B_r$ belongs to $F_r$
if $S_r(m)>S_r(n)$ for every $m\in B_r$ with $m>n$.

**Theorem.** Let $r\ge1$ be an integer and suppose $n\in F_r$ with $n>1$.
Let $p$ be its largest prime factor. Then $p^3\nmid n$ in each of these cases.

* $r\le22$, with no restriction on $p$.
* $p\le 3\cdot10^9$, with no restriction on $r$.
* $p\ge \max(3\cdot10^9,100r)$ and
  $$
  \frac{6\sqrt p}{25\log p}> K_r,\qquad
  K_1=27,\qquad
  K_r=1+2^{\pi(r)}
     \left(\frac{256}{27\sqrt r}+\frac{8192}{729r^2}\right)
     \quad(r\ge2). \tag{1}
  $$

In particular the conclusion holds for each fixed order and all sufficiently
large largest prime factors. More generally, for any fixed $\varepsilon>0$
it holds for all sufficiently large $p$ and
$r\le(1/(2\log 2)-\varepsilon)\log p\log\log p$, by the prime number
theorem. Also, if $p<q\le p+r$ for a prime $q$, the conclusion follows at
once by replacing a repeated factor $p$ by $q$.

The question is [Conjecture 2 in Defant, *INTEGERS* 15 (2015), A18, p. 12](https://math.colgate.edu/~integers/p18/p18.pdf#page=12)
or [Conjecture 3.2 in the preprint](https://arxiv.org/pdf/1412.3080#page=12).
For $r=1$, [Masser and Shiu, Theorem 3, p. 408](https://msp.org/pjm/1986/121-2/pjm-v121-n2-p11-s.pdf#page=3)
state the result for sufficiently large $n$. Their proof uses fractional parts
with one prime. Below we use a pair of distinct new primes to obtain a
bilinear exponential sum. The final section gives a separate elementary
proof for five small orders, including $r=1$.

## Two new primes

Suppose $p^3\mid n$. For $b=n/p^3$ we have
$S_r(n)\ge p^2(p-r) S_r(b)$, with equality when $p\nmid b$.
Take distinct primes $q,q'>p$. If $w\in B_r$ satisfies
$$
 \frac{p^3}{qq'}<w\le \frac{p^2(p-r)}{(q-r)(q'-r)}, \tag{2}
$$
then $m=bqq'w$ is in $B_r$, exceeds $n$ and satisfies
$$
 S_r(m)\le (q-r)(q'-r)wS_r(b)\le S_r(n),
$$
a contradiction. Here both primes are new to $b$, and multiplication
by $w$ increases $S_r$ by at most a factor $w$.

Assume $p\ge\max(3\cdot10^9,100r)$. Let $Q$ denote the primes in
$(p,5p/4]$ and put $M=|Q|$. For $q,q'\in Q$ the length in (2) is
$$
 r\,\frac{p^2[p(p-r)-(q-p)(q'-p)]}{qq'(q-r)(q'-r)}
 \ \ge\ r\,\frac{99/100-1/16}{(5/4)^4}>\frac38r .
$$
Write $\eta=3r/16$. Thus it suffices to find an integer in $B_r$ in
$(x,x+2\eta)$ for **one** value $x=p^3/(qq')$ with $q,q'$ distinct.

Put $L=\log p$. By [Dusart, Theorem 6.9, (6.6), p. 9](https://arxiv.org/pdf/1002.0442#page=9),
using $\log(5/4)<1/4$,
$$
 \frac{M}{p} \ge
 \frac{5/4}{L-3/4}-\frac{1}{L-11/10}>
 \frac{6}{25L}. \tag{3}
$$
Indeed the final inequality reduces to $10L^2-181L-198>0$, valid
for $L\ge21$. This is the only prime distribution estimate required.

## A bilinear bound

Use $e(t)=\exp(2\pi i t)$ and $\operatorname{sinc}(t)=\sin(\pi t)/(\pi t)$,
with value 1 at 0. For every real $\alpha>0$,
$$
 \left|\sum_{\substack{q,q'\in Q\\ q\ne q'}}
 e\left(\frac{\alpha p^3}{qq'}\right)\right|
 \le \frac43\,M\sqrt p\max(\sqrt\alpha,1/\sqrt\alpha). \tag{4}
$$

To prove this, put $X_q=p^2/q$, $Y_q=\alpha p/q$ and
$$
 Z(t)=\sum_{q'\in Q}e((Y_{q'}-9\alpha/10)t).
$$
Distinct $X_q$ are separated by at least $32/25$ since distinct odd primes
differ by at least 2. The $Y_q$ have spacing at least $32\alpha/(25p)$.
Let $\beta=\min(1,\alpha)/p$ and
$V(t)=\operatorname{sinc}^2(\beta(t-9p/10))$.
The Fourier transform of $V$ is supported in $[-\beta,\beta]$ and has
value $1/\beta$ at zero, by convolving the transforms of the two sinc
factors. Hence on expanding the squares,
$$
 \int_{\mathbb R} V|Z|^2=M/\beta,\qquad
 \int_{\mathbb R} V|Z'|^2\le(\pi\alpha/5)^2 M/\beta .
$$
For the second inequality use $|Y_{q'}-9\alpha/10|\le \alpha/10$.

Let $I$ be the disjoint union of the intervals of length 1 centered at the
$X_q$. On $I$ we have $|\beta(t-9p/10)|\le0.101$, so $V(t)\ge19/20$,
for example by $\sin u\ge u-u^3/6$ for $0\le u\le0.32$.
For a continuously differentiable real function $f$ on a unit interval
$J$ centered at $x$, integration of $f(x)-f(t)$ gives
$f(x)\le\int_J f+\tfrac12\int_J |f'|$. Applying this to $|Z|^2$ and
using Cauchy–Schwarz gives
$$
 \sum_{q\in Q}|Z(X_q)|^2
 \le\int_I(|Z|^2+|ZZ'|)
 \le\frac{20}{19}(1+\pi\alpha/5)\frac{M}{\beta}.
$$
A second Cauchy–Schwarz inequality bounds the double sum including the
diagonal by
$$
 \sqrt{\frac{20}{19}(1+\pi/5)}
 \,M\sqrt p\,\max(\sqrt\alpha,1/\sqrt\alpha).
$$
The constant is below $33/25$. Removing the diagonal costs at most $M$,
which proves (4).

## Detecting a rough integer

Put $D=\prod_{\ell\le r}\ell$, the product over primes, and define
$$
 U(x)=\sum_{\substack{w\in\mathbb Z\\(w,D)=1}}
       \left(1-\frac{|x+\eta-w|}{\eta}\right)_+ .
$$
The sum is positive precisely when some integer coprime to $D$ belongs to
$(x,x+2\eta)$. At the arguments used here all such integers are positive.
This continuous $D$-periodic function has mean $a_0=\eta\varphi(D)/D$.
Its Fourier series converges absolutely. The coefficient of $e(hx/D)$
has modulus
$$
 |a_h|=a_0\,b_h\,\operatorname{sinc}^2(\eta h/D),\qquad
 b_h=\prod_{\substack{\ell\mid D\\ \ell\nmid h}}\frac{1}{\ell-1},
$$
where $\ell$ denotes a prime. These formulas follow from integrating one
tent and summing the additive character over the units modulo $D$. At
each prime $\ell\mid D$ the sum over nonzero residues is either $\ell-1$
or $-1$, so the Chinese remainder theorem gives the product for $b_h$.

For $r\ge2$, set $c=3\eta=9r/16\ge1$ and
$$
 W(t)=\max(\sqrt t,1/\sqrt t)\min(1,(ct)^{-2})\qquad(t>0).
$$
This function is decreasing and bounds
$\max(\sqrt t,1/\sqrt t)\operatorname{sinc}^2(\eta t)$.
We have the following weighted sum estimate.
$$
 \sum_{h\ge1} b_h W(h/D)
 \le 2^{\pi(r)}
     \int_0^\infty W(t)\,dt
 = 2^{\pi(r)}
     \left(\frac{8}{3\sqrt c}+\frac{4}{3c^2}\right). \tag{5}
$$
Indeed, expand
$$
 b_h=\frac1{\varphi(D)}\sum_{\substack{d\mid D\\d\mid h}}
                \prod_{\ell\mid d}(\ell-2).
$$
For each $d\mid D$ use
$\sum_{k\ge1} W(kd/D)\le(D/d)\int_0^\infty W$.
The total factor is
$$
 \frac{D}{\varphi(D)}\prod_{\ell\mid D}\left(1+\frac{\ell-2}{\ell}\right)
 =2^{\pi(r)}.
$$
The integral is obtained by splitting at $1/c$ and $1$.
For $r=1$ we instead have $D=1$ and
$$
 \sum_{h\ge1}\sqrt h\,\operatorname{sinc}^2(\eta h)
 \le (16/9)^2\sum_{h\ge1} h^{-3/2}\le3(16/9)^2 .
$$

Now sum $U(p^3/(qq'))$ over ordered distinct pairs in $Q^2$.
The constant term is $a_0 M(M-1)$. By (4) and (5) the absolute value of
the contribution of both signs of nonzero frequencies is at most
$a_0 M\sqrt p\,(K_r-1)$. For $r=1$ use $8(16/9)^2<26$.
By (1) and (3), $M>\sqrt p\,K_r$, so the sum is positive. This proves
the comparison (2) for at least one pair.

Within $2\le r\le22$ the maximum of $K_r$ is attained at a prime,
since the expression decreases between consecutive primes. For
$r=2,3,5,7,11,13,17,19$, the respective upper bounds
$22,29,40,63,98,176,303,567$ follow by substitution and squaring
positive numbers. For $p\ge3\cdot10^9$ we have
$6\sqrt p/(25\log p)>590$ by monotonicity and $\log(3\cdot10^9)<22$.
Thus the finite calculation below completes all orders through 22.

## The finite range

The auxiliary test is entirely integral. Suppose $p^3\mid n$ and choose
a prime $q>p$. If an integer $w\in B_r$ satisfies
$$
 p^2<qw,\qquad (q-r)w\le p^2, \tag{6}
$$
then $m=(n/p^2)qw$ excludes the record. Indeed $b=n/p^2$ still has
$p$ as a factor, and
$S_r(m)\le(q-r)wS_r(b)\le p^2S_r(b)=S_r(n)$.
For $r\ge q-p$ take $w=p$.

[The verification program](check_defant_cube.cpp) uses a segmented
Eratosthenes sieve with an overlap of 16384 on both ends of each block.
For each prime $p$ up to the requested limit, let $g$ be the gap to its
successor. It tests every $1\le r<\min(g,p)$ and seeks $q,w$ as in (6),
using precisely the integer interval
$$
 \left[\left\lfloor p^2/q\right\rfloor+1,\quad
        \left\lfloor p^2/(q-r)\right\rfloor\right].
$$
It verifies the two inequalities again by multiplication. It exits with
an error if a block has insufficient overlap to certify any required case.
The least prime factor of each composite is stored, and the program
checks primes and 1 separately. The upper bound $3\cdot10^9$ ensures that
the sieve needs primes below 60000 and that every product fits in a signed
64-bit integer. In fact $q-r>p$ here, so $w<p$ and
$q\le3\cdot10^9+16384$.

~~~sh
g++ -O3 -std=c++17 -Wall -Wextra -Werror -pedantic check_defant_cube.cpp -o check_defant_cube
./check_defant_cube 3000000000
~~~

The successful run produced

~~~text
limit=3000000000 primes=144449537 comparisons=2855550480 max_gap=320 max_prime_index_offset=21
~~~

The prime index offset counts primes after $p$, with its immediate
successor numbered 1. The computation examines all possible largest prime
factors in the indicated range. There is no bound on the size of $n$.

## A shorter argument for orders 1, 2, 4, 6 and 10

In these five cases, every $r$ consecutive positive integers contain a
member of $B_r$. For $r=1$ this is immediate. For $r=2,4,6,10$ there are
$r/2$ odd integers in the interval. For $r=4$ at most one is a multiple of
3. For $r=6$ at most one is a multiple of 3 and at most one a multiple of
5. For $r=10$ the numbers of odd multiples of 3, 5 and 7 are at most
2, 1 and 1, respectively.

Put $e=1$ for $r=1$, and $e=2$ otherwise. Suppose $p>60184$ and put
$L=\log p$, $H=p/(4L)$. For $x\ge p$ define
$$
 A(x)=(x-p)^2/x,\qquad k(x)=\lfloor A(x)/e\rfloor .
$$
Both functions are nondecreasing. Consider a prime $q\in(p,p+H]$.
If $q-p\le r$, condition (6) follows by taking $w=p$. Otherwise,
writing $w=2p-q+j$, (6) is equivalent to
$$
 A(q)<j\le r+A(q-r). \tag{7}
$$
When $k(q-r)=k(q)=k$, (7) admits all of $j=ek+e,ek+2e,\ldots,ek+r$.
For $e=2$ these yield exactly the odd members in a run of $r$
consecutive integers starting at $2p-q+ek+1$. For $e=1$ the single
integer suffices. Hence some $w$ is admissible.

For failure, $s=k(q)$ must be a positive integer with $k(q-r)<s$.
All failing primes having the same $s$ differ by less than $r$, by
monotonicity. Thus there is at most one such prime when $e=1$, and
at most four when $e=2$, since ten consecutive integers contain at most
four integers coprime to 6. The total number of failures is at most
$$
 \frac{2H^2}{p+H}.
$$
By [Dusart's inequalities (6.6)](https://arxiv.org/pdf/1002.0442#page=9),
$$
 \frac{\pi(p+H)-\pi(p)}p
 \ge
 \frac{1+1/(4L)}{L-1+1/(4L)}-\frac1{L-11/10}
 >\frac{2H^2}{p(p+H)}.
$$
Upon clearing positive denominators, the strict inequality reduces to
$8L^3-72L^2-96L+11>0$. At $L=11+u$ the polynomial is
$8u^3+192u^2+1224u+891$, and $u\ge0$.
Consequently a successful prime exists. The command
`./check_defant_cube 60184` checks the remaining 6076 primes, using 54131
comparisons, with maximum gap 72 and maximum prime index offset 7.

The estimates here leave an intermediate range of varying orders above
22. The result for these orders is subject to the explicit conditions of
the theorem.
