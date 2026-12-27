# Height three suffices for the first eighth of a dyadic conductor

Let $q=2^s$ with $s\ge6$, and set $M=q/8$, $x=\log M$,
$A=19/20$ and $B=xM^{-A}$. Use all $M$ odd primitive characters
of conductor $q$. Nontrivial zeros have their actual complex values
and are counted with multiplicities.

**Theorem.** For each of these characters take the single complex number

$$
 S_\chi=-\sqrt{\pi x/A}\sum_{|\Im\rho_\chi|\le3}
                  \exp\left(\frac{x\rho_\chi^2}{4A}\right).
$$

These numbers, with additional mean absolute error at most $B/128$,
determine the primes through $M$ and the full set of ordered prime pairs
for every sum through $M$. The procedure uses no power tests. There
is no hypothesis on the location of the zeros inside the critical
strip. The proof for $M\ge128$ is analytic. The four smaller moduli
are covered by explicit interval calculations provided with the note.

The main changes from the [height-eight argument](Gaussian.md) are to
keep the signs in each of two residue progressions, use a small shift
in the decision threshold and exploit reflection in the critical strip
inside a weighted, rather than unweighted, count of the discarded zeros.
The two unknown arithmetic values sharing an observation need quite
different accuracies.

## 1. Decision rule

For every odd $a$ with $3\le a\le M$, let $b$ be the unique odd integer
in $[1,2M)$ with $ab\equiv\pm1\bmod 4M$. Put $e=1$ if $ab$ is congruent
to $1$ or $4M-1$ modulo $8M$, and $e=-1$ otherwise. We have
$ab\ge4M-1$, so $b\ge5$ by oddness. Write $S_\chi'$ for the measurements
and set

$$
 \begin{aligned}
 g(n)&=(\log n)\exp(-A(\log n)^2/x),\\
 D(k)&=\Re\,\frac1M\sum_\chi \overline{\chi(k)}S_\chi',\\
 Y(a)&=\frac{D(a)-0.024B-eD(b)/b}{1-1/(ab)} .
 \end{aligned} \tag{1}
$$

Accept $a$ if $Y(a)>3g(a)/4$. Include $2$ separately. For every
$N\le M$ take all accepted $a$ for which $N-a$ is also accepted.
For large moduli we prove the stronger error estimate

$$
 \left|Y(a)/g(a)-\Lambda(a)/\log a\right|<0.244 . \tag{2}
$$

Since $\Lambda(a)/\log a$ is $1$ at primes and at most $1/2$ otherwise,
this suffices. The real part, normalization and common constant are
as in [the bilateral explicit formula and sector projection](Gaussian.md#1-the-bilateral-formula)
with $\beta=0$. In particular that formula applies without measuring
any archimedean contribution.

## 2. The error from zeros above height three

Assume $M\ge128$. For one primitive character, fix a sign and write
$\rho=\sigma+i\gamma$ with $\gamma$ of this sign and $|\gamma|\ge3$.
Put $u=|\gamma|-3$. At $2+3i$ or $2-3i$ with the same sign, each such
zero contributes

$$
 \frac{2-\sigma}{(2-\sigma)^2+u^2}\ge\frac1{2(1+u^2)}
$$

to the real logarithmic derivative of the completion. The remaining
zeros contribute nonnegatively. This is the [Hadamard identity](FiniteHeight.md#3-an-explicit-tail-bound)
with no pole terms. The full derivative at either point is at most
$(\log q+3)/2$. Indeed the conductor contributes
$\frac12\log(q/\pi)$, the Euler part is bounded by

$$
 \sum_{n\ge2}\frac{\log n}{n^2}
 \le \frac{\log 2}{4}+\frac{1+\log 2}{2}<1.03 ,
$$

and the remaining term is $\frac12\Re\psi(z)$ at $z=3/2\pm3i/2$.
Here $\Re\psi(z)<2$. In the digamma series beginning with
$-\gamma_{\rm Euler}$, the first three terms
$1/(j+1)-\Re(1/(j+z))$ sum to at most $11/6-1/3-5/17$,
and the remainder is bounded by
$|z-1|\sum_{j\ge3}1/(j+1)^2\le\sqrt{5/2}/3$.
Use also $\log\pi>1.1$. Summing over the signs gives

$$
 \sum_{|\gamma|\ge3}\frac{1}{1+u^2}\le2(\log q+3).
$$

The multiset of these zeros of the same character is invariant under
$\sigma\mapsto1-\sigma$ at fixed $\gamma$, by the functional equation
and conjugation. The function $M^{\sigma^2/(4A)}$ is convex in $\sigma$
on $[0,1]$. After pairing, its average is at most
$(1+M^{1/(4A)})/2$. Since $x\ge4A$,

$$
 M^{-(6u+u^2)/(4A)}\le (1+u^2)^{-1}.
$$

The triangle inequality now bounds the omitted sum for one character,
divided by $B$, by

$$
 2(\log(8M)+3)\frac{1+M^{-1/(4A)}}2
 \sqrt{\frac{\pi}{Ax}}\, M^{A-2/A} < 0.039 . \tag{3}
$$

The expression decreases from a value below $0.038568$ at $128$.
In particular $2/A-A>1$, which absorbs the logarithmic growth.
This argument covers off-line zeros as well as arbitrary multiplicities.

## 3. The two signs in the arithmetic tail

Write $w_n=g(n)\Lambda(n)/\log n$. Then $0\le w_n\le g(n)$.
For a row $3\le k<2M$ with $k$ odd, define the direct tail

$$
 P_k=\sum_{j\ge1}\big((-1)^{j+1}w_{4jM-k}+(-1)^jw_{4jM+k}\big).
$$

Indeed the character ratio at $4jM+k$ is $(-1)^j$ since $k$ is
odd and $\chi(1+4M)=-1$. At $4jM-k$ the extra minus sign comes from
odd parity. Write $Q_k$ for the same sum with $w_n/n$ replacing $w_n$.
Thus, with $Z$ for the discarded zero contribution and $R$ for
measurement error, sector projection gives

$$
 \begin{aligned}
 D(a)&=w_a+e w_b/b+P_a+e Q_b+Z_a+R_a,\\
 D(b)&=w_b+e w_a/a+P_b+e Q_a+Z_b+R_b.
 \end{aligned} \tag{4}
$$

The estimates $|Z_k|\le0.039 B$ and $|R_k|\le B/128$ follow from (3)
and contraction under the average. Only the projected real parts
are used.

For $3\le a\le M$ one has $g(a)\ge B$, since
$A(x^2-t^2)/x\ge A(x-t)\ge\log(x/t)$ when $\log3\le t\le x$
and $A\log3>1$. For $u=\log(n/M)\ge0$,

$$
 g(n)/B=(1+u/x)e^{-2Au-Au^2/x}
 \le(n/M)^{-2A}\exp((u-Au^2)/x).
$$

For $n\ge3M$ the exponential on the right is at most one.
For $n\ge2M$ it is at most $\exp(1/(4Ax))\le1.056$.

Define

$$
 U(c,d)=\sum_{j\ge0}\big((8j+c)^{-2A}+(8j+d)^{-2A}\big).
$$

If $k\le hM$ the positive terms of $P_k$ use arguments
at least $(8j+4-h)M,(8j+8)M$, and the negative ones use
$(8j+4)M,(8j+8-h)M$. The bounds below are in units of $B$.
Each bounds one sign alone, so the absolute value of the signed
sum is at most the larger of the two.

| $h$ | Positive upper bound | Negative magnitude upper bound |
|---|---|---|
| $1$ | $U(3,8)<0.181$ | $U(4,7)<0.133$ |
| $1/4$ | $U(15/4,8)<0.136$ | $U(4,31/4)<0.136$ |
| $2$ | $1.056U(2,8)<0.350$ | $1.056U(4,6)<0.350$ |

All entries follow by summing $0\le j<20$ and adding
$(152+c)^{1-2A}/(8(2A-1))$ for the first remaining tail and likewise
for $d$, by the integral test. The bounds apply to $Q_k$ with the
additional factor $1/(2M)\le1/256$.

## 4. Combining the errors

The first line of the table gives
$|P_a-0.024 B|\le0.157B$.
The row $a$ of (4), after the shift, has error bounded in units of $B$
by

$$
 0.157+0.350/256+0.039+1/128<0.206.
$$

The row $b$ is multiplied by $e/b$. If $b<32$, then $b\le M/4$
and $1/b\le1/5$. For $b\ge32$ use the last line of the table instead.
The cost after this multiplication is bounded in units of $B$ by

$$
 \max\left\{\frac{0.136+0.181/256+0.039+1/128}{5},
 \frac{0.350+0.181/256+0.039+1/128}{32}\right\}<0.037.
$$

Finally $(1-1/(ab))^{-1}\le511/510$. The combined error in (1) is
less than $0.243(511/510)B<0.244B$. This proves (2) and the large
range of the theorem.

[HeightThree.lean](HeightThree.lean) formalizes the inverse lower
bound, the two distinct row budgets, elimination including the
scaling of the second row, primality threshold and the transfer to
ordered pairs. The bilateral formula and bounds before these finite
steps are paper arguments.

## 5. The four smaller conductors

[height_three.py](height_three.py) contains interval checks of the
constants and a separate finite proof for $s=6,7,8,9$. It checks the
[argument-principle count](FiniteHeight.md#checking-completeness-of-the-root-list)
for each character and encloses the roots for one character in each
conjugate pair by disjoint sign brackets. The counts prove completeness
for these four conductors. Starting with this truncated data alone,
the program adds the full error radius $(1+1/b)B/(128g(a)(1-1/(ab)))$
to the normalized result of (1). Each resulting real interval is on
the correct side of $3/4$, checked against elementary division only
after deciding every label. This proves the required decisions directly,
without assuming (2) on this small range.

| $q$ | Direct brackets | Terms with conjugates | Primes accepted, including 2 | Sum of ordered counts |
|---:|---:|---:|---:|---:|
| 64 | 11 | 22 | 4 | 8 |
| 128 | 27 | 54 | 6 | 26 |
| 256 | 64 | 128 | 11 | 72 |
| 512 | 145 | 290 | 18 | 207 |

The closest certified decision interval is more than $0.181$ away
from $3/4$, including measurement error. These empirical margins are
used only in this table. The range above it uses (2).

The [witness file](height-three.json) stores the dyadic centers as
hexadecimal numbers. Verification reads only the centers, rechecks
their order, both signs at radius $2^{-33}$, the total root counts
and every decision. Use the following commands in the repository root.

```sh
python -m pip install python-flint==0.9.0 numpy==2.1.3 scipy==1.15.3
python -B height_three.py
```

Use `python -B height_three.py --find` in a scratch copy to regenerate
the file. Search and evaluation of the zeros can be expensive. This is
a precision and height theorem, with no claim of computational speedup
over an elementary sieve.
