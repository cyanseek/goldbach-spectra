# Two local conditions and an exact prime-pair count

**Two results with different inputs.** First, in the setting of *Synthetic arithmetic cohomology I*, one can realize the number of ordered Goldbach representations as the length of a direct sum of tensor products of positive objects. Second, using classical Dirichlet explicit formulas, a single family of low nontrivial zeros determines all the ordered pairs up to a chosen cutoff. The second calculation is independent of the existence of the cohomology theory and of GRH.

[Positive lengths and finite algebra](SeamCount.lean) · [Odd primitive recovery](QuarterZeros.lean) · [Interval verification](certify_sector.py) · [Results](sector-results.json)

## 1. Which part of the new construction is being used?

The input is the interaction of **two disjoint nonnegative conditions**. Work at a totally imaginary finite Galois level $F/\mathbb Q$ with group $G$, $d=|G|$, and probability measure $dg$ giving each element weight $1/d$. A seam is a thickness in the relative time and relative group label of two axes. Write $P,Q$ for two smooth compact effective seams with disjoint supports and no pins.

Here and below **I** refers to [*Synthetic arithmetic cohomology I. Construction and Riemann–Roch*, December 25 version](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/paper.pdf). We use Definitions 2.3 and 2.6, Theorem 2.8, Definition 5.9, (6.1)–(6.2), and Corollary 13.10, on pp. 8–10, 26, 29 and 103. Take the normalized realization in I, of length 1 on the two-axis unit rectangle. In the notation of Theorem 13.1 the general formula for the same numerical intersection uses division by $\lambda>0$.

Write $\mathcal K(P,Q)$ for the degree-zero object of the double slot at any fixed base twist. Corollary 13.10 concentrates the cohomology in degree zero. The normalized length is

$$
 I(P,Q)=\int_{\mathbb R\times G}e^tP(t,g)
   \int Q(t+y,gh)\,d\gamma(y,h)\,dt\,dg. \tag{1}
$$

Important features of the displacement measure $\gamma$ are as follows.

* At positive displacement $j\log \ell$, for each rational prime $\ell$ and $j\ge1$, the mass is $\log\ell$ spread uniformly on the inertia coset of the $j$th power of arithmetic Frobenius, averaged over places above $\ell$.
* Negative displacements and time zero cannot contribute when the support of $Q$ is strictly later than that of $P$.
* In a cyclotomic field the infinite-place labels are $1,-1$. Both can be excluded by the group support of $Q$ when $P$ uses only the identity.

For a smooth probability density $b$ supported in $[0,\delta]$, put

$$
 P(t,g)=d\,e^{-t}b(t)\mathbf1_{g=1},\qquad Q(t,g)=B(t)C(g),
 \qquad W(y)=\int b(t)B(t+y)\,dt .
$$

Take $B\ge0$ smooth and supported strictly to the right of $\delta$. The factor $d$ cancels the group probability, while $e^{-t}$ cancels the density in (1). In a cyclotomic field the unramified finite contribution is exactly

$$
 \sum_{n\ge2}\Lambda(n)W(\log n)C(n\bmod q), \tag{2}
$$

omitting prime powers with base dividing the conductor $q$. This uses ordinary indicator functions on the group, with no factor $d$ in $C$.

## 2. A positive object for each ordered representation

Fix an integer $X\ge2$ and a prime $q>3X+2$. Use $F=\mathbb Q(\zeta_q)$ and $\delta=1/4$. Choose $B$ equal to 1 on $[\log 2,\log X+\delta]$ and supported in $(\delta,\log(q-1))$. For each $2\le a\le X$ use $C_a(g)=\mathbf1_{g=a}/\log a$. No infinite-place label occurs, the ramified prime is outside the time range and every contributing integer is below $q-1$. The only possible integer with the required label is $a$. Thus

$$
 I(P,Q_a)=\frac{\Lambda(a)}{\log a}. \tag{3}
$$

For $a<2$ or $a=u^k$ with integer $u\ge0,\ k\ge2$, let $V_a=0$. Otherwise put $V_a=\mathcal K(P,Q_a)$. The power test uses only integer roots. By (3) the length is 1 for primes and 0 otherwise. In the normalized tensor category of I the length is multiplicative on tensor products and additive on direct sums. Thus for $0\le N\le X$,

$$
 \mathcal G_N=\bigoplus_{a=0}^N V_a\otimes V_{N-a},
 \qquad \boxed{\ell(\mathcal G_N)=R(N)}. \tag{4}
$$

Here $R(N)$ counts ordered pairs of primes with sum $N$. A midpoint contributes once. In particular the object is nonzero exactly when a representation exists. This realizes a nonnegative count without subtracting large numbers. It gives no independent reason for nonvanishing at every even $N$. The direct sum is external. No determinant formula for graphs containing a cycle is needed.

## 3. A four-label projection and an unknown common contribution

We now make the same construction use only **odd primitive** characters. Let $q=4m=2^s$, $s\ge6$, $3\le X$, $3X\le m$ and $k=1+2m$. Use $F=\mathbb Q(\zeta_q)$. Keep the same form of $P,Q$ with $B$ supported in $(\delta,\log m)$ and equal to 1 on $[\log 3,\log X+\delta]$. For any list of odd integers $3\le a_i\le X$, allowing repeats, set

$$
 C_+=\sum_i\frac{\mathbf1_{a_i}+\mathbf1_{-ka_i}}{\log a_i},
 \qquad C_-=\sum_i\frac{\mathbf1_{-a_i}+\mathbf1_{ka_i}}{\log a_i}.
$$

Neither includes $1$ or $-1$. Write $Q_\pm=B C_\pm$ and $Q_C=Q_+-Q_-$. Because $ka_i\equiv a_i+2m\pmod q$, only $a_i$ can occur in $[1,m)$. The prime 2 is totally ramified, giving the same uniform contribution to each sign. In particular,

$$
 I(P,Q_-)=\frac{2\log2}{d}\sum_i\frac1{\log a_i}
           \sum_{j\ge1}W(j\log 2),\qquad
 I(P,Q_+)-I(P,Q_-)=\sum_i\frac{\Lambda(a_i)}{\log a_i}. \tag{5}
$$

This also tests whole tuples. With absolute error less than $1/4$ on the difference, a value greater than the tuple size minus $1/4$ is equivalent to primality of every entry. A nonprime contributes at most $1/2$.

The group Fourier coefficient of $C_+-C_-$ at $\chi$ is

$$
 \frac{(1-\chi(-1))(1-\chi(k))}{d}
      \sum_i\frac{\overline{\chi(a_i)}}{\log a_i}.
$$

Only the sector $\mathcal C=\{\chi\mid\chi(-1)=\chi(k)=-1\}$ survives. These are exactly the odd primitive characters, as shown in [the quarter inversion](Quarter.md). The masses of the two signs agree. Polarization in I, (6.2), gives

$$
 I(P,Q_+)-I(P,Q_-)=\tfrac12\big(E(P-Q_C)-E(P+Q_C)\big). \tag{6}
$$

In I, Theorem 2.8(ii), each energy is also a degree-one length at adjusted widths zero. Thus (5) is both a difference of degree-zero lengths and a signed combination of degree-one lengths. The sign in (6) is essential. The identity is proved first for the two effective prescriptions, then subtracted. It does not assert that a signed seam is effective.

For the energy normalization of I, Definition 2.6, set $\widehat f(z)=\int e^{zt} f(t)\,dt$. The right side of (6) is the real part of

$$
 \frac4d\sum_{\chi\in\mathcal C}
 \left(\sum_i\frac{\overline{\chi(a_i)}}{\log a_i}\right)
 \left(-\sum_{\rho_\chi}\widehat{(e^{-t}b)}(1-\rho_\chi)\widehat B(\rho_\chi)\right).
$$

Indeed the Hermitian square in that definition uses zeros on the critical line, where $\bar\rho=1-\rho$. The product of the two transforms equals $\widehat W(\rho_\chi)$. The remaining sections give a classical derivation valid at the **actual complex zeros**, without a zero-location assumption.

## 4. A common packet of low zeros

Put

$$
 r=\lceil s/2\rceil+5,\qquad T=8r\le4s+44,\qquad
 A=7/12,\quad B_0=\log X+1/2,\quad h=1/(2r).
$$

Let $W$ be the convolution of $\mathbf1_{[A,B_0]}$ with the law of the sum of $r$ independent uniforms on $[-h,h]$. Its support lies in $[1/12,\log X+1]$, and it equals 1 throughout $[\log3,\log X]$ since $13/12<\log3$. The upper endpoint is below $\log m$.

This is the window in Section 3 obtained by taking $b$ to be the law of the sum of $r$ uniforms on $[0,1/r]$ and $B=\mathbf1_{[13/12,\log X+1]}$. Symmetry about $1/2$ gives the claimed convolution. For smooth seams first extend the right endpoint of the defining interval for $B$ by $2\varepsilon$, then convolve each of $b$ and this extended indicator with a smooth probability density on $[0,\varepsilon]$ for sufficiently small $\varepsilon>0$ and use $\delta=1+\varepsilon$. The time gap, the plateau on the tested integers and the upper support margin persist. Formula (5) is unchanged for every such smoothing. The classical calculation below uses the displayed finite convolution itself. It does not require a limiting operation on cohomology objects.

The transform of this window is

$$
 F(z)=\frac{e^{B_0z}-e^{Az}}z\left(\frac{\sinh(hz)}{hz}\right)^r.
$$

The value at zero is removable. Each uniform is also the sum of independent symmetric steps $h/2^j$ for $j\ge1$. This is the positive translation operation behind [*Artin holomorphy and positive interpolation*, Lemma 6.7](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Artin-holomorphy-and-positive-interpolation-December-25-2026/paper.pdf), used here with a deterministic bound on support.

For each $\chi\in\mathcal C$ use only

$$
 S_\chi=-\sum_{\substack{\rho\ {\rm nontrivial}\\ |\Im\rho|\le T}} F(\rho).
$$

Keep all multiplicities and real parts, including any central zero. For an odd $3\le a\le X$, form

$$
 D(a)=\Re\frac4d\sum_{\chi\in\mathcal C}\overline{\chi(a)}S_\chi.
$$

**Uniform recovery theorem.** With this one data set,

$$
 |D(a)-\Lambda(a)|\le11/1024,\qquad
 a\text{ is prime}\iff D(a)>\tfrac34\log a. \tag{7}
$$

Include 2 separately, reject 0 and 1 and all other even integers. For every $0\le N\le X$ the ordered pairs are precisely those for which both entries pass. No pole term, trivial-zero correction, local Euler correction, supplied midpoint bit or proper-power test enters the decoder. There are $q/8$ complex packets, paired by conjugation. No speed claim is made.

## 5. Proof of (7)

For a primitive odd character the same contour shift as in [FiniteHeight, Section 2](FiniteHeight.md#2-one-truncated-transform-per-character) gives

$$
 A_\chi=\sum_{1\le n<m}W(\log n)\Lambda(n)\chi(n)
       =-\sum_\rho F(\rho)-c,\qquad
 c=\int_0^\infty \frac{W(t)e^{-t}}{1-e^{-2t}}\,dt .
$$

There is no pole. The constant $c$ accounts for all negative odd trivial zeros. It is the same for every retained character. By quarter orthogonality at $b=1$, the inverse transform of any constant vanishes at all tested entries. Thus $c$ can be discarded before numerical evaluation.

For $0\le\sigma\le1$ and $\tau\ne0$, bounding the two numerator exponentials and using $|\sinh(h(\sigma+i\tau))|\le e^{h\sigma}$ gives

$$
 |F(\sigma+i\tau)|\le\frac{2m}{|\tau|}\left(\frac{2r}{|\tau|}\right)^r .
$$

The unit-height count in [FiniteHeight, Section 3](FiniteHeight.md#3-an-explicit-tail-bound), including both signs, is $4(\log q+\log(v+2)+9)$ for $v\le|\Im\rho|<v+1$. For $v\ge T$ the parenthesis is at most $Dv/T$, where $D=\log q+\log(T+2)+9$. We have $D\le4r$ since $\log q\le s\le2r-10$ and $\log(8r+2)\le r+2$ for $r\ge8$. Therefore the sum of absolute values in each tail strip is at most

$$
 \frac{8mD}{T}4^{-r}(T/v)^r\le 4m\,4^{-r}(T/v)^r.
$$

Summing from $v=T$ bounds the full omitted part by $4m\,4^{-r}(1+T/(r-1))\le44m\,4^{-r}\le11/1024$. Here $4^r\ge1024q$ and $q=4m$. The error bound survives the inverse transform with constant one. The gap between primes and proper prime powers in [Quarter](Quarter.md) proves (7). Even a further mean absolute packet error strictly less than $\log(3)/4-11/1024$ preserves every decision.

## 6. What was checked

[SeamCount](SeamCount.lean) proves the arithmetic of (3)–(5) after the local evaluation, the tuple threshold and finite complex polarization in (6). [QuarterZeros](QuarterZeros.lean) proves removal of an unknown common term, the height bound, passage from the unit-strip majorant to the numerical tolerance and the exact recovery of **sets** of pairs. The cohomology inputs, analytic continuation, explicit formula and derivation of the strip majorant are on paper. The arithmetic proof in Lean needs no axiom about zeros.

Run `python -B certify_sector.py` with the [dependencies and verification method for the finite-height check](FiniteHeight.md#6-reproducible-interval-check). The code uses interval arithmetic for both signs of the ordinates, checks the full zero count with multiplicity and uses conjugation for paired characters. The primality comparison runs separately after the decoder. Numerical examples check the classical calculation. They do not test an implementation of arithmetic cohomology.

The [stored run](sector-results.json) uses 88-bit working precision and python-flint 0.9.0. The last column includes both members of each conjugate pair. In total 4,166 roots were enclosed directly, giving 8,332 terms with conjugation.

| Modulus | Largest sum | Height | Characters | Zero terms |
| ---: | ---: | ---: | ---: | ---: |
| 64 | 5 | 64 | 8 | 894 |
| 128 | 10 | 72 | 16 | 2,308 |
| 256 | 21 | 72 | 32 | 5,130 |
