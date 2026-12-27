# A necessary height for products of positive two-point translations

Consider a real Gaussian transform multiplied by finitely many
positive two-point translation factors. The number of factors and all
parameters may vary. Write
$$
 F(z)=e^{G z^2+b z+c}\prod_j(A_j+B_j e^{h_j z}),
 \qquad G\ge0,\quad b,c,h_j\in\mathbb R,\quad A_j,B_j>0.
 \tag{1}
$$
This includes each base transform in [GaussianBarrier](GaussianBarrier.md)
and [HeightSevenEighths](HeightSevenEighths.md). Indeed
$A+\cosh w=2\cosh((w+a)/2)\cosh((w-a)/2)$ when $A=\cosh a\ge1$.
Each hyperbolic cosine is an exponential times a two-point factor.

**Theorem.** Suppose $F(0)\le F(1)$ and, for some $B>0$,
$$
 |F(\sigma+it)|\le F(1)e^{-B}
 \quad(0\le\sigma\le1,\quad |t|\ge71/100).
$$
Then
$$
 \frac{F'(1)}{F(1)} > 1.0007 B.                            \tag{2}
$$

In particular, let $x\to\infty$ and take $p\ge1$ fixed. Suppose the
base test has $(\log F)'(p)\le x+o(x)$ and $F(0)\le F(1)$.
An estimate of the form $|F(\sigma+it)|\le F(p)e^{-p x+o(x)}$
uniformly over the entire unit strip outside height $T$ requires
$T>71/100$. This follows because $\log F$ is convex on the real axis,
so $(\log F)'(1)\le x+o(x)$ and
$\log(F(p)/F(1))\le (p-1)x+o(x)$. In (2) one can take $B=x-o(x)$
if $T\le71/100$, a contradiction.

This is a restriction on a family of **base tests** that are required
to have uniform strip decay before adding the interior factors or
taking derivatives. It does not give a lower bound for recovery from
the actual zeros. It has stronger structural hypotheses than the
[general positive-test obstruction](GaussianBarrier.md#4-a-height-obstruction-for-positive-tests).

## 1. The rectangle and its right boundary

Put $T=71/100$ and
$$
 U(z)=\log\frac{F(1)}{|F(z)|},\qquad r(t)=U(1+it).
$$
Since $F$ is a positive bilateral Laplace transform, convexity on the
real axis and the endpoint comparison give $U\ge0$ throughout the
strip. It is superharmonic, with values $+\infty$ at zeros.
In the rectangle $0<\Re z<1$, $|\Im z|<T$, let $\omega$ be harmonic
with boundary values one on the horizontal edges and zero on the
vertical edges. By comparison $U\ge B\omega$. The sine series of
the horizontal boundary data gives
$$
 \omega(s+it)=\sum_{j\ge1,\ j\ {\rm odd}}
  \frac{4\sin(j\pi s)\cosh(j\pi t)}{j\pi\cosh(j\pi T)} .
$$
Consequently $\omega(1-\epsilon)/\epsilon$ tends to
$4\sum_{j\ge1,\ j\ {\rm odd}}\operatorname{sech}(j\pi T)$.

There is a further contribution from the right edge. Set $\zeta=1-z$
and consider $|\zeta|<T$, $\Re\zeta>0$, inside the rectangle.
The nonnegative superharmonic function $U-B\omega$ has values $r(t)$
on the diameter at $\zeta=it$, by conjugation. Use the conformal map
$$
 W=T^2/\zeta-\zeta
$$
onto the right half-plane. On the diameter $W=-i(T^2/t+t)$, and the
semicircle maps to $|\Im W|\le2T$ on the imaginary axis. The map is
one-to-one since the product of the two inverse roots is $-T^2$.
For $\Re W>0$ the root inside the circle has positive real part,
as follows by taking real parts in the map.

Compare with the Poisson integral of nonnegative continuous boundary
data supported on a compact part of the diameter away from zero and
its endpoints, bounded there by $r(t)$ and set to zero on the
semicircle. At $\zeta=\epsilon>0$ the Poisson density in $Y=\Im W$
is $R/(\pi(R^2+Y^2))$, where $R=T^2/\epsilon-\epsilon$.
Dividing by $\epsilon$ and taking the limit gives $1/(\pi T^2)$
on compact boundary sets. Use $|dY/dt|=T^2/t^2-1$ and increase the
data to $r$ by truncation. Isolated logarithmic singularities are
integrable, and $r(t)=O(t^2)$ at zero. Since
$U(1-\epsilon)/\epsilon\to F'(1)/F(1)$, this proves
$$
 \frac{F'(1)}{F(1)}
 \ge 4B\sum_{j\ge1,\ j\ {\rm odd}}\operatorname{sech}(j\pi T)
  +\frac2\pi\int_0^T(1/t^2-1/T^2)r(t)\,dt .                 \tag{3}
$$

## 2. Loss inside and outside the retained interval

For every product (1) we have
$$
 \frac2\pi\int_0^T(1/t^2-1/T^2)r(t)\,dt
 \ge \frac1{10T}\left(\frac4T\int_T^{5T/4}r(t)\,dt\right).
 \tag{4}
$$
Indeed the losses $r$ add. The Gaussian contributes $G t^2$ and
satisfies (4) by integration. For a single two-point factor its loss
is
$$
 -\tfrac12\log(1-\eta\sin^2(ht/2)),
 \qquad
 \eta=\frac{4AB'e^{h}}{(A+B'e^{h})^2}\in(0,1]
$$
where $A+B'e^{hz}$ denotes the factor. By convexity in $\eta$ this
loss is between $(\eta/2)\sin^2(ht/2)$ and
$\eta(-\log|\cos(ht/2)|)$. With $s=|h|T/2$ it is enough to show
$$
 10J(s)\ge L(s),\qquad
 J(s)=\frac1\pi\int_0^1(v^{-2}-1)\sin^2(sv)\,dv,\quad
 L(s)=4\int_1^{5/4}-\log|\cos(sv)|\,dv .                    \tag{5}
$$

First $J$ is nondecreasing. After $y=sv$ its integrand becomes
$(s/y^2-1/s)\sin^2 y$ on $0<y<s$, increasing pointwise with $s$.
Also $\sin^2 y\ge y^2-y^4/3$ gives
$$
 J(s)\ge P(s)=\frac{2s^2}{3\pi}(1-s^2/15).
$$
For $s>0$, $L(s)$ is the average of $-\log|\cos y|$ over
$[s,5s/4]$.

* For $0<s\le1.1$, the function $-\log(\cos y)/y^2$ is increasing
  for $0<y<\pi/2$, since it equals
  $\int_0^1 v\,\tan(vy)/(vy)\,dv$. Thus
  $L(s)\le(s/1.1)^2(-\log\cos(11/8))$.
  The last logarithmic loss is below $1.64$, whereas
  $10P(1.1)>2.36$ and $P(s)/s^2\ge P(1.1)/(1.1)^2$.
* For $1.1\le s\le1.25$ the interval is to the left of the first
  singularity $\pi/2$. Moving it to end at that singularity only
  increases the average. Its length is $s/4\le5/16$, and
  $\sin y\ge0.98y$ for $0\le y\le5/16$ by Taylor's inequality.
  Hence $L(s)\le1+\log(4/(0.98s))<2.32<10J(1.1)$.
* For $s\ge1.25$ split the interval into equal pieces of lengths
  $\ell\in[5/16,5/8]$, for example using $\lfloor4s/5\rfloor$
  pieces. On any interval of length $\ell$ the average is largest
  when centered at a singularity. Indeed in a period the superlevel
  sets are centered arcs there, and the centered interval maximizes
  each intersection length. Applying the sine inequality on each
  half gives average at most
  $1+\log(2/(0.98\ell))<2.88<10P(1.25)$.

For $s=0$ both sides vanish. This proves (5) and (4).

## 3. Conclusion

The parenthesized average in (4) is at least $B$ by hypothesis.
In (3) keep only the first two terms of the sum and use
$$
 4\big(\operatorname{sech}(\pi T)+\operatorname{sech}(3\pi T)\big)
       +1/(10T)>1.000729>1.0007 .
$$
This proves (2). The [interval check](verify_translation_limit.py)
verifies the numerical inequalities in (5) and this last comparison. Run with
Python 3 and python-flint 0.9.0.

~~~sh
python -m pip install python-flint==0.9.0
python -B verify_translation_limit.py > verify_translation_limit.log
~~~
