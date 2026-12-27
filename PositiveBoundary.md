# What a positive interpolant can and cannot control

This consequence uses the positive interpolation results in [OpenAI, *Artin holomorphy and positive interpolation*](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Artin-holomorphy-and-positive-interpolation-December-25-2026/paper.pdf), in particular Theorem 1.1, Corollary 6.13 and the construction in Example 6.14. It concerns general labelled tests. It imposes no constraint on the sign of the actual Goldbach count in [FiniteHeight.md](FiniteHeight.md).

## A realization result

Fix a finite abelian extension of the rationals with group $G$. Use the paper's probability normalization on $G$ and write

$$
F_\chi(s;f)=\int_{\mathbb R\times G} e^{(s-1/2)t} f(t,g)\overline{\chi(g)}\,dt\,dg .
$$

For the distinct zeros $\rho$ of each completed Artin factor let $m_{\chi,\rho}$ be the multiplicity. Consider the two statistics

$$
Z_\chi(f)=\sum_{\rho}m_{\chi,\rho} F_\chi(\rho;f),
\qquad
\mathcal W(f)=\frac12\sum_{\chi,\rho} m_{\chi,\rho}|F_\chi(\rho;f)|^2.
$$

**Claim.** Prescribe any conjugation-symmetric vector $z_{\bar\chi}=\overline{z_\chi}$, any $c>0$, any $E>0$, any real $t_0$ and any decay rate $B>1/2$. There is a nonnegative smooth $P$ supported in $[t_0,\infty)\times G$, of decay $B$ with all derivatives, satisfying simultaneously

$$
F_{\mathbf 1}(0;P)=c,\qquad \mathcal W(P)=E,\qquad Z_\chi(P)=z_\chi\quad(\text{every }\chi).
$$

One can equally prescribe $F_{\mathbf 1}(1;P)=c$ on the opposite half-line. The construction uses only finitely many nonzero values at zeros. The number and heights of those zeros can depend on the prescribed vector.

**Proof.** Theorem 1.1 puts the zeros on the critical line. Each completed character factor has infinitely many distinct zeros away from the real axis. Indeed, after clearing the possible poles, a finite zero set and order one would give a polynomial times the exponential of a linear polynomial by Hadamard factorization. Growth on the positive real axis from the gamma factor contradicts that description.

First work with signed tests. Example 6.14 constructs a real test giving values $1,1$ at any chosen pair $(\chi,\gamma),(\bar\chi,-\gamma)$ with $\gamma\ne0$ and zero values at all other labelled nodes. To prescribe $u,\bar u$ instead, multiply its complex function $h$ by $u$ *before* taking the real part of $2h(t)\chi(g)$. The interpolation factor $A$ in the example vanishes at every other ordinate, and character orthogonality separates different labels even at a shared ordinate. This gives independent conjugate-pair values by finite addition. Only values are needed, though the eventual positive replacement preserves the relevant derivatives as well.

For a nonreal conjugate pair of characters, take distinct noncentral zeros of $\chi$ of total multiplicity $D$ and the corresponding zeros of $\bar\chi$. Put $z_\chi/D$ at each chosen $\chi$-zero with conjugate values on the other character. This costs $|z_\chi|^2/D$ in $\mathcal W$. For a real character take positive ordinates of total multiplicity $D$ and their negatives, and give each the real value $z_\chi/(2D)$. The cost is $|z_\chi|^2/(4D)$. These choices give the required $Z_\chi$ exactly.

Take the multiplicities large enough for the total cost $E_0<E$. At an unused conjugate pair of zeta zeros of multiplicity $m$ put $iv,-iv$ with $v=\sqrt{(E-E_0)/m}$. This changes no $Z_\chi$ and supplies exactly the missing energy. Now use Corollary 6.13 **once**, on the sum of these signed tests. The result has the desired support, positivity, decay and one prescribed mass, and preserves every value used above. This proves the claim.

## Consequence for the doubled-modulus quadratic form

Fix an even $N\ge8$ and $G=(\mathbb Z/2N\mathbb Z)^\times$ through the cyclotomic field. Use $V,I,C$ from [the finite-height construction, §4](FiniteHeight.md). Let $b$ be any fixed conjugation-symmetric character vector. Even after fixing the half-line, decay rate, mass and $\mathcal W(P)=1$, the expression

$$
\frac1{\varphi(2N)}\sum_\chi\Re\chi(N-1)\,
\big|(VCI(b-Z(P)))_\chi\big|^2
$$

ranges over **every real number**.

Indeed $C$ is triangular with ones on the diagonal in increasing integer order. Every $k\ge2$ sends a label $n\ge2$ only to a larger label $n^k$, if retained. Thus $C$ is invertible over the reals. For any real vector $f$ on $U_N$, apply the claim with $z=b-VC^{-1}f$. This gives $VCI(b-Z(P))=Vf$ since $IV=1$.

Choose $a=N/2-1$ when $4\mid N$ and $a=N/2-2$ otherwise. In either case $a$ and $N-a$ are distinct units in $U_N$. They are odd and any common divisor of $a$ and $N$ divides $2$ or $4$. Put $f_a=1$, $f_{N-a}=u/2$ and all other entries zero. The character orthogonality calculation in [DoubledGoldbach.lean](DoubledGoldbach.lean) gives $2f_af_{N-a}=u$, as asserted.

The conclusion isolates a limitation of using positivity alone. The local squared norm $\mathcal W$ adds squared values **before** summing ordinates. The Goldbach statistic squares a coherent sum **after** adding ordinates. The labelled positive representatives above can have arbitrary coherent sums despite fixed local norm and fixed one-sided mass. Their labels, weights, support and active ordinates vary. They do not satisfy the fixed-window arithmetic constraints, and they give no counterexample to any statement about the actual primes. The realization argument relies on the cited paper and has not been formalized here.
