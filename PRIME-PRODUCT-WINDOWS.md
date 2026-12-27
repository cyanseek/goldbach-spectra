# Counting products in shorter intervals near a cube

This is a quantitative consequence of the
[prime product proof](DEFANT-CUBE-RH.md), with the same explicit
dependence on the classical Riemann hypothesis (RH).

**Theorem (using RH).** Let $x\ge3\cdot10^9$ be real, $L=\log x$, and
$$
 0\le a<b\le\frac{12}{25x},\qquad
 b-a\ge\frac{48L^2}{x^{3/2}} .
$$
Let $R_x(a,b)$ count distinct integers $N=qq'w$ with $q,q',w$ prime and
$$
 9x/16<w<x<q<q'\le4x/3,\qquad a<\log(N/x^3)<b .
$$
Then
$$
 R_x(a,b)>
 \frac{9x^{3/2}}{80 L}
 \left(\frac{9}{125}\,\frac{x^{3/2}(b-a)}{L^2}-\frac{33}{10}\right).
 \tag{1}
$$
In particular, every such interval contains more than
$x^{3/2}/(60L)$ of these integers. The full interval
$(0,12/(25x))$ contains more than $x^2/(2000L^3)$ of them.

**Proof.** The interval condition is nonvacuous, since
$\sqrt x/L^2\ge54000/22^2>100$ throughout the range.
Take $d=(b-a)/2$ and replace the kernel in the linked proof by
$$
 K(z)=\left(1-\frac{|z-(a+b)/2|}{d}\right)_+ .
$$
Only the phase of its transform depends on the center. The proof of
$9x/16<w<x$ uses just the containment of the support in $[0,12/(25x)]$.
The distinction of the two larger primes, the higher prime power
subtraction, and the smoothed explicit formula therefore apply unchanged.

Writing $M=\#\{q\text{ prime}:x<q\le4x/3\}$, we still have
$M-1>3x/(10L)$. The main term divided by $M$ is larger than
$$
 (M-1)\frac{12}{25}\sqrt x\,d
 >\frac9{125}\frac{x^{3/2}(b-a)}L .
$$
Since $d\le6/(25x)$, the two orthogonality identities (6) in the linked
proof remain exact. At $T=x^{5/2}$ the upper bound on the error divided
by $M$ from $|t|\le T$ remains $1.01(2.5L+13)$. The corresponding tail
is at most
$$
 \frac{8M}{\pi d}\frac{\log T+17}{T}
 \le \frac{8(2.5L+17)}{24\pi L^2}<1 ,
$$
using $M\le x$ and $d\ge24L^2/x^{3/2}$.
Thus the error divided by $M$ is below $3.3L$.

Each ordered triple contributes at most $4L/(3\sqrt x)$ to the weighted
count. Unique factorization and the strict inequalities on the primes
give exactly two orderings of the two larger primes per integer. The
weighted count is therefore at most $8L R_x(a,b)/(3\sqrt x)$.
Combining this with the lower bound and $M>3x/(10L)$ yields (1).

At the shortest admissible length the expression in parentheses in (1)
is $3.456-3.3=0.156$, and $(9/80)0.156>1/60$.
At the full length, the coefficient of $x^2/L^3$ in (1) is
$$
 \frac9{80}\left(0.03456-\frac{3.3L^2}{\sqrt x}\right)
 \ge\frac9{80}\left(0.03456-\frac{3.3\cdot22^2}{54000}\right)
 >\frac1{2000}.
$$
This proves both stated special cases.
