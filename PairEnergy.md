# Selecting stable nodes and comparing three pair energies

For even $N$ put $L=\log N$, $S=\{1\le p<N\colon p,N-p\text{ prime}\}$, $M=|S|$, $x_p=p/N$, $F(x)=x(1-x)$. Use both orientations, counting a midpoint once. When $M>0$ let $\mu=M^{-1}\sum_{p\in S}\delta_{x_p}$, and write $\lambda$ for uniform measure on $[0,1]$. Define ordered pair averages

$$
E_{\log}=\frac1{M^2}\sum_{p\ne q}\log|x_p-x_q|,\qquad
E_{\rm par}=\frac1{M^2}\sum_{F(x_p)\ne F(x_q)}\log|F(x_p)-F(x_q)|,\qquad
E_{1/2}=\frac1{M^2}\sum_{p\ne q}|x_p-x_q|^{-1/2}.
$$

The sample indices in these sums belong to $S$. The [logarithmic](https://www.goldbach.tech/?lang=en&lemma=L-goldbach-alpoge-research-logarithmic-pair-energy), [parabolic](https://www.goldbach.tech/?lang=en&lemma=L-goldbach-alpoge-research-parabolic-distance-energy) and [Riesz](https://www.goldbach.tech/?lang=en&lemma=L-goldbach-alpoge-research-riesz-near-diagonal) questions multiply the estimates by $M^2$, so they are automatic when $M=0$.

Three conclusions distinguish the information available at a single target from the information in a mean theorem.

* At each sufficiently large $N$, the prescribed polynomial norming bound implies the prescribed Lagrange node bound. Separately, the prescribed log-potential bound implies $E_{\log}=-3/2+O(1/L)$ for $M>0$. It cannot by itself control the Riesz energy of general reflected lattice samples.
* The exact parabolic identity in Section 3 holds for every $N\ge2$ in unnormalized form. [PairEnergy.lean](PairEnergy.lean) proves it and a sufficient condition with the constant 10 from the question.
* Given $A>0$, outside a single set of $O_A(X/(\log X)^A)$ even integers in $[X,2X]$, all four questions hold in their stated numerical ranges for sufficiently large $X$ (depending also on any requested tolerance). Section 4 computes the first correction for each energy. Arbitrarily large exceptions remain possible. The unconditional input is a binary mean theorem of Halupczok, as in [Comparison, Sections 4–5](Comparison.md).

## 1. From norming to Lagrange nodes at one target

Assume the [polynomial norming bound](https://www.goldbach.tech/?lang=en&lemma=L-goldbach-alpoge-research-polynomial-norming-set) for this particular $N$. Loss 2 in place of $1+1/L$ suffices. Thus

$$
\|P\|_\infty\le2\max_{p\in S}|P(x_p)|\qquad(\deg P\le L^3)
$$

with the norm on $[0,1]$. The premise requires a sample even for the constant polynomial. We prove the [Lagrange node stability bound](https://www.goldbach.tech/?lang=en&lemma=L-goldbach-alpoge-research-lagrange-node-stability) for every $2\le d\le L$ and sufficiently large $L$.

Put $m=\lfloor L^3/2\rfloor$ and $\delta=1/m$. For any $u\in[0,1]$ consider

$$
T_m\left(\frac{1+\delta^2-2(x-u)^2}{1-\delta^2}\right),
\qquad T_m(\cos t)=\cos(mt).
$$

This polynomial has degree $2m$. For $|x-u|\ge\delta$ its argument lies in $[-1,1]$, so its absolute value is at most 1. At $u$ its value is
$\cosh(m\log((1+\delta)/(1-\delta)))\ge\cosh 2>2$. Thus there is always a sample within $\delta$ of $u$.

Choose ideal nodes $z_j=(1+\cos\theta_j)/2$, where $\theta_j=(j+1/2)\pi/d$ and $0\le j<d$. Their cardinal polynomials at $x=(1+\cos\theta)/2$ are

$$
\ell_j(x)=\frac{D_{d-1}(\theta-\theta_j)+D_{d-1}(\theta+\theta_j)}{2d},
\qquad D_n(t)=1+2\sum_{k=1}^n\cos kt.
$$

Indeed the right side is a polynomial of degree below $d$ in $x$. At $\theta_i$ it takes the value $\mathbf1_{i=j}$, since $D_{d-1}(0)=2d-1$ and $D_{d-1}(k\pi/d)=(-1)^{k+1}$ for $k\not\equiv0\bmod 2d$ by the finite geometric sum. The same sum gives $|D_{d-1}(t)|\le\min(2d,\pi/\operatorname{dist}(t,2\pi\mathbb Z))$, interpreting the second term as infinite at zero distance. The $2d$ angles $\pm\theta_j$ form an equally spaced circular grid. After a nearest point, the $k$-th remaining point in order of distance has distance at least $k\pi/(2d)$. Consequently the Lebesgue constant satisfies

$$
\Lambda_d=\sup_x\sum_{j=0}^{d-1}|\ell_j(x)|
\le 1+\sum_{k=1}^{2d-1}1/k
\le 2+\log(2d-1)<\tfrac72\log d\qquad(d\ge3).
$$

The last inequality holds at 3 and the difference increases. For $d=2$ the exact value is $\sqrt2<\tfrac72\log2$.

Choose $y_j=x_{p_j}$ within $\delta$ of $z_j$. Write $P((1+\cos\theta)/2)=\sum_{k<d}a_k\cos(k\theta)$. Cosine orthogonality gives $\sum |a_k|^2\le2\|P\|_\infty^2$. Differentiation, $|\sin(k\theta)|\le k|\sin\theta|$, continuity at the endpoints and Cauchy–Schwarz give

$$
\|P'\|_\infty\le2\sum_{k<d}k^2|a_k|\le2\sqrt2\,d^{5/2}\|P\|_\infty.
$$

Interpolating at the ideal nodes therefore yields

$$
\|P\|_\infty\le\tfrac72\log d\left(\max_j|P(y_j)|+2\sqrt2\,d^{5/2}\delta\|P\|_\infty\right).
$$

The coefficient on the right multiplying $\|P\|_\infty$ is $O(L^{-1/2}\log L)$ and is at most $1/8$ for sufficiently large $L$. Absorption gives $\|P\|_\infty\le4\log d\max_j|P(y_j)|$. This forces all $d$ samples to be distinct, since otherwise a nonzero polynomial of degree below $d$ could vanish on all of them. At any given $u$ interpolate the signs of the cardinal polynomials of the new nodes evaluated at $u$. The value of this interpolant there is the sum of the absolute values of those polynomials. Hence

$$
\sum_{j=0}^{d-1}\prod_{i\ne j}\frac{|u-y_i|}{|y_j-y_i|}\le4\log d.
$$

## 2. What a potential bound controls at one target

Suppose $M>0$. For $h=1/N$ let

$$
U_h(u)=\int\log(|u-x|+h)\,d\mu(x),\qquad
I(u)=\int\log|u-x|\,d\lambda(x)=u\log u+(1-u)\log(1-u)-1.
$$

Assume the [mesoscopic log-potential bound](https://www.goldbach.tech/?lang=en&lemma=L-goldbach-alpoge-research-mesoscopic-log-potential) $\|U_h-I\|_\infty\le8/L$. Each atom then has mass at most $800/L^2$ by [Comparison, Section 3, (5)](Comparison.md), so $M\ge L^2/800$ when $L\ge200$.

For every $x$, integration in $u$ of the difference between the regularized and true kernels costs at most $2\int_0^1\log(1+h/t)\,dt=O(h(1+L))$. By Fubini,

$$
\int I\,d\mu=\int U_h\,d\lambda+O(h(1+L))
=\int I\,d\lambda+O(1/L)=-3/2+O(1/L).
$$

The hypothesis then gives $\int U_h\,d\mu=-3/2+O(1/L)$. Removing the diagonal adds $L/M$ to this average. On either side of any sample its $k$-th neighbour is at least $kh$ away. Hence undoing regularization off the diagonal costs at most $2M^{-1}\sum_{k=1}^M\log(1+1/k)=2\log(M+1)/M$. Both errors are $O(1/L)$, proving $E_{\log}=-3/2+O(1/L)$.

**Obstruction for the Riesz energy.** The next samples obey no primality restriction. For large even $N$ take $m=2\lfloor L^2/8\rfloor$ midpoint nodes $(j+1/2)/m$, $0\le j<m$. For each node $z$ in the lower half, use both $\lfloor Nz\rfloor/N$ and $(\lfloor Nz\rfloor+1)/N$. Reflect all these points to fill the upper half. This gives $M=2m$ distinct interior lattice points, each within $h$ of its original midpoint. Their distribution function is within $1/(2m)+h$ of the uniform distribution function, by bracketing it with that of the original grid at arguments shifted by $\pm h$. The regularized kernel has total variation at most $2(L+h)$ in $x$, uniformly in $u$. Integration by parts shows that the potential error is at most

$$
2(L+h)(1/(2m)+h)+O(h(1+L))=(4+o(1))/L.
$$

Yet the $2m$ ordered adjacent pairs alone give $E_{1/2}\ge\sqrt N/(2m)\to\infty$. This shows why the Riesz conclusion below needs additional information. It supplies no prime counterexample.

## 3. A finite identity including every collision

For any reflected finite set of distinct points $x_p$, one has

$$
\boxed{\displaystyle E_{\rm par}=2 E_{\log}-\frac{2}{M^2}\sum_{x_p\ne1/2}\log|2x_p-1|.}
$$

In fact $|F(x)-F(y)|=|x-y|\,|x-(1-y)|$. The excluded pairs are exactly $y=x$ and $y=1-x$, with one exclusion at the midpoint. The remaining pairs are invariant under $y\mapsto1-y$, so the two factors give equal log sums. The first sum is the ordinary one with the terms $y=1-x\ne x$ removed. This proves the identity. On the lattice the correction lies between 0 and $2L/M$. In particular $M\ge L^2$ and $|E_{\log}+3/2|\le4/L$ imply $|E_{\rm par}+3|\le10/L$. Section 2 alone gives an unspecified constant in the $O(1/L)$ estimate.

In [PairEnergy.lean](PairEnergy.lean), the theorem **reflect** uses a permutation of the sample indices induced by reflection and injectivity. The theorem **goldbach** constructs this reflection on the actual prime sample. Theorems **correction_bound** and **parabolic** prove the lattice bound in absolute value and its consequence with constant 10. These statements are unnormalized. The proof explicitly equates the filtered sum to a total sum using the Lean convention $\log 0=0$, which also sets the single omitted midpoint term to zero.

## 4. First corrections outside a common exceptional set

Fix $A>0$. For sufficiently large $X$, except for $O_A(X/(\log X)^A)$ even integers $N$ in $[X,2X]$, we have simultaneously

$$
\begin{aligned}
E_{\log}&=-\frac32+\frac{\pi^2/3-3}{L}
       +O\left(\frac{(\log L)^2}{L^2}\right),\\
E_{\rm par}&=-3+\frac{2(\pi^2/3-3)}{L}
       +O\left(\frac{(\log L)^2}{L^2}\right),\\
E_{1/2}&=\frac83+\frac{64/9-(32/3)\log 2}{L}
       +O\left(\frac{(\log L)^2}{L^2}\right).
\end{aligned}
$$

We use Karin Halupczok, [Goldbach's problem with primes in arithmetic progressions and in short intervals, Theorem 2.2, (2.4)](https://jtnb.centre-mersenne.org/item/10.5802/jtnb.839.pdf#page=9), at modulus 1 via the cell argument in [Comparison, Section 4, (6)–(8)](Comparison.md). Fix $K=80$ there. On the retained targets $M\gg N/L^2$, polynomial norming holds in the range used in Section 1 and for every function $f$ of bounded variation we have

$$
\int f\,d\mu=\int f g\,d\lambda+O\left(L^{2-K}(\|f\|_\infty+\operatorname{Var}f)\right).
$$

Here $g$ is the probability density obtained by normalizing
$\mathbf1_{D_L}(x)/[(1+\log x/L)(1+\log(1-x)/L)]$ on $D_L=[L^{-K},1-L^{-K}]$, set to zero elsewhere. It is bounded and on $D_L$ satisfies

$$
g(x)=1+\frac{b(x)}{L}+O\left(\frac{(\log L)^2}{L^2}\right),\qquad
b(x)=-\log(x(1-x))-2.
$$

Let $H(t)=\log t$ or $t^{-1/2}$. First integrate $H(\max(|x-y|,r))$ with $r=L^{-12}$. The variation norm in each variable is $O(L^6)$ uniformly in the other one. Replace $\mu$ by $g\,d\lambda$ one variable at a time using the displayed estimate, at total cost $O(L^{8-K})$ because the two outer measures are probabilities.

The discrete diagonal costs $O(L^6/M)$. Off the diagonal $|\log t|\le t^{-1/2}$ on $(0,1]$. The order of the neighbours on both sides of each point bounds the error of truncation in the sample by

$$
\frac2M\sum_{1\le k\le Nr}\sqrt{N/k}\ll\frac{N\sqrt r}{M}\ll L^{-4}.
$$

In the continuum the corresponding cost is $O(\sqrt r)$ by boundedness of $g$. These estimates reduce the problem to computing the two integrals of $H(|x-y|)$ against $g(x)g(y)$. Write $J_H(x)=\int_0^1 H(|x-y|)\,dy$. The absolute integrals in each variable are uniformly bounded. On $D_L^2$ the product density is $1+(b(x)+b(y))/L+O((\log L)^2/L^2)$. Extending these leading terms to the full square costs $O(L^{-K}\log L)$: on the endpoint strips use $\int_{[0,1]\setminus D_L}(1+|b|)\ll L^{-K}\log L$ for the same-coordinate factor and $|b|\ll \log L$ in the interior for the other factor. Therefore the average is

$$
\int_0^1 J_H(x)\,dx+\frac2L\int_0^1 J_H(x)b(x)\,dx
+O\left(\frac{(\log L)^2}{L^2}\right).
$$

For the log kernel $J_H=I$ has mean $-3/2$. Use $\int x\log^2 x\,dx=1/4$ and
$\int (1-x)\log x\log(1-x)\,dx=1-\pi^2/12$, all integrals over $[0,1]$. The latter is half the integral without the $1-x$ factor by symmetry, and that integral equals $\sum_{n\ge1}1/(n(n+1)^2)=2-\pi^2/6$ by expansion. Thus $2\int I b=\pi^2/3-3$. Section 3 gives the second line of the result with error $O(L/M)$ in addition, which is negligible. In particular the absolute first correction is less than 10.

For $H(t)=t^{-1/2}$, $J_H(x)=2(\sqrt x+\sqrt{1-x})$ has mean $8/3$. By symmetry the coefficient is $8\int\sqrt x\,b(x)\,dx$. Now $\int\sqrt x\log x\,dx=-4/9$ and $\int\sqrt x\log(1-x)\,dx=(4/3)\log2-16/9$. For the last equality put $x=t^2$ and expand $\log(1-t^2)$, obtaining $-\sum_{n\ge1}1/(n(n+3/2))$. Partial fractions and separation of odd and even harmonic numbers give the asserted value. This proves all three formulas. The common exceptional set also works for Section 1 since the same cell argument supplies its premise.

[verify_pairs.py](verify_pairs.py) checks the multiplicative form of the collision identity, two elementary series evaluations, a finite synthetic obstruction and the node formulas. These checks are independent of the Lean proofs. The analytic arguments in Sections 1, 2 and 4 have not been formalized.

Original text released under the [Apache License 2.0](https://www.apache.org/licenses/LICENSE-2.0).
