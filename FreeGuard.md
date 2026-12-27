# Which Fourier powers are indispensable for a reflected count?

A freely weighted point outside the main interval can change the number of measurements, even when it makes no contribution to the answer. We give fixed-query and deterministic adaptive results, then apply them to coherent sums over zeros with a fixed positive interpolation budget.

## 1. The result in the prime-pair geometry

Let $N\ge4$ be even, $G=(\mathbb Z/2N\mathbb Z)^\times$, $s=\varphi(N)$ and
$$
 h=1+N,\qquad \tau=N-1,\qquad
 S=G\cap(0,N),\quad R=G\cap(0,N/2),\quad T=G\cap(0,3N/2).
$$
Intervals refer to least positive representatives. The group has size $2s$. We have
$$
 S=R\sqcup\tau R,\quad G=S\sqcup hS,\quad T=S\sqcup hR .
$$
Multiplication by $h$ swaps the halves and multiplication by $\tau$ reflects $S$ in $N/2$. The interval $T$ leaves room to taper the weights as in the [doubled-modulus identity](DoubledGoldbach.lean). For a weight $f$ supported on $T$ set
$$
 Q(f)=\sum_{x\in G}\overline{f(x)}f(\tau x),\qquad
 P_\chi(f)=\left|\sum_{x\in G} f(x)\chi(x)\right|^2.
$$
Only $S$ contributes to $Q$, which is always real. In this note the weights on the permitted support are independent variables, including the position 1. The actual prime mask is one much more restricted input. For prime weights, a repeated prime dividing $N$ must be accounted for separately.

Write $m=(|G|+|G[2]|)/2$ for the number of character orbits under conjugation. Each query is a single $P_\chi$. A decoder may perform arbitrary computations on the answers. The following are the exact minimum worst-case query counts.

| Permitted support | Complex weights | Real weights |
|---|---|---|
| $S$ | $s$, adaptive | $s/2$ if $8\mid N$, adaptive |
| $S$ and any one extra point of $hR$ | $2s$, adaptive | $m$, fixed queries |
| $T$ | $2s$, adaptive | $m$, adaptive if $8\mid N$, fixed queries for every even $N$ |

An adaptive statement includes the fixed-query case. The real adaptive entries shown for $8\mid N$ hold even if all the permitted entries are required to be strictly positive. No adaptive real minimum is asserted here for just one extra point in general. For example, at $N=64$ the real adaptive minimum increases from 16 to 34 on passing from $S$ to $T$.

For [binary weights at powers of two](DyadicCounts.md) there is a sharply different answer. One exact algebraic value and a known mass suffice on $S$. In particular none of the lower bounds on the free-weight model should be invoked for actual prime flags.

## 2. A criterion and the unpadded case

A quantity $C$ is readable from data $A$ precisely if it is constant on each fibre of $A$. For linear maps of real vector spaces this means $\ker A\subseteq\ker C$. For a linear $A$ and a quadratic target $B(x,x)$ with $B$ symmetric it means
$$
 \ker A\ \subseteq\ \{v:B(v,w)=0\ \text{for every }w\}.
$$
Indeed compare $v+w$ with $w$ for $v$ in the kernel, first taking $w=0$ and then arbitrary $w$. This is the [polarization criterion](Recoverability.lean). A Hermitian quadratic form is covered by its real part on the real vector space.

On $S$ the reflection matrix is invertible. Fewer than $s$ complex linear functionals have a common nonzero null direction on complex weights. For real weights each complex functional costs at most two real dimensions, so fewer than $s/2$ queries likewise leave a null direction. Squaring moduli does not eliminate that ambiguity.

The same obstruction works adaptively. In the real vector space of inputs choose $f$ so its reflection is outside every proper span of real and imaginary measurement rows from the dictionary. There are only finitely many spans, so $f$ can be chosen in any open set. Here use the real inner product also in the complex case. Along the resulting transcript, if the row span is proper choose a vector perpendicular to it with nonzero inner product against the reflection of $f$. A small perturbation in this direction preserves all the complex readings on that path and changes $Q$ to first order.

For the matching upper bounds, orthogonality gives
$$
 Q(f)=\frac{1}{|G|}\sum_{\chi}\chi(\tau) P_\chi(f).
 \tag{1}
$$
If the support is $S$, using just the slice $\chi(h)=-1$ and doubling the coefficients gives the same answer. Indeed the subtracted cross term is at $h\tau$, which sends $S$ outside itself. There are $s$ such characters. When $8\mid N$, $h$ is a square since $(1+N/2)^2\equiv1+N\bmod 2N$. Thus no real character has $\chi(h)=-1$. For real inputs the conjugate powers coincide, leaving exactly $s/2$ readings.


## 3. One extra point and an explicit witness

More generally let $G$ be a finite abelian group, $h$ a nonidentity involution, $S$ a set of representatives modulo $\{1,h\}$ and $\tau^2=1$, $\tau S=S$. Allow just one additional point $ha$ with $a\in S$. Translating by $a^{-1}$ preserves the powers and the target and reduces to $1\in S$ and extra point $h$. Fix any character $\chi$ and write
$$
 b=\delta_1+\chi(h)\delta_h,\qquad
 v(x)=\mathbf1_S(x)(\chi(x)+\overline{\chi(x)}).
$$
Both weights are real. The power lists of $b+v$ and $b-v$ coincide outside $\{\chi,\bar\chi\}$. In fact on characters $\psi$ of opposite parity at $h$, the transform of $b$ vanishes. At the same parity the transform of $v$ is zero except on that orbit, since a nontrivial character trivial at $h$ sums to zero over $S$. But
$$
 Q(b+v)-Q(b-v)=4\sum_x b(x)v(\tau x)=8\chi(\tau).
$$
This proves the fixed-query real result including arbitrary nonlinear decoding. The weights are bounded by 3, and dividing them by 3 gives count separation $8/9$ on the unit box. [`PowerWitness.necessary`](PowerWitness.lean) formalizes the construction in additive group notation.

## 4. Complex inputs with one extra point

Here we prove a stronger geometric assertion. The vectors of all $2s$ powers realized on $S\cup\{h\}$ contain an open subset of $\mathbb R^{2s}$. For either sign, the Fourier matrix on $S$ using the slice $\chi(h)=\pm1$, divided by $\sqrt s$, is unitary. This follows by orthogonality in the quotient applied to row ratios. Denote the two matrices by $U_+,U_-$.

At $f=\delta_1+c\delta_h$ with $c$ purely imaginary vary only the entries on $S$. After dropping positive constants the differential in direction $v$ has two blocks
$$
 \Re((1+\bar c)U_+v),\qquad \Re((1-\bar c)U_-v).
$$
If the first vanishes then $U_+v=i(1+c)w$ for $w\in\mathbb R^s$. The second vanishes precisely when
$$
 \Im((1+c)^2 U)w=0,\qquad U=U_-U_+^* .
$$
For a suitable choice of $c$ this real matrix is invertible. Indeed the determinant of $tU-t^{-1}\bar U$ is a nonzero Laurent polynomial, with leading coefficient $\det U$. Let $t$ be the phase of $(1+c)^2$, which varies over an arc. Avoid the finitely many roots. The real inverse function theorem now proves the assertion. This step uses $2s$ real directions supported on $S$.

In particular, at an interior power vector any omitted coordinate can be changed slightly, with all the others fixed. This preserves an adaptive transcript omitting that coordinate and changes (1). All $2s$ readings are necessary and sufficient.

## 5. Strictly positive inputs with the full guard

Assume $8\mid N$ and return to the multiplicative group of Section 1. Let $r=|R|=s/2$. Characters split into four blocks according to $(\alpha,\beta)=(\chi(\tau),\chi(h))$. Each block gives an orthonormal Fourier basis on $R$ after division by $\sqrt r$, again by orthogonality on the quotient by $\{1,\tau,h,h\tau\}$. Real weights on $T$ have three real vectors $x,y,z$ on $R,\tau R,hR$. The four block inputs are
$$
 w_{\alpha\beta}=x+\alpha y+\beta z .
$$

Within a block each real character gives a line in $\mathbb R^r$. Each nonreal conjugate pair gives a real two-plane, spanned by the real and imaginary parts of either row. These are mutually orthogonal subspaces whose direct sum is $\mathbb R^r$. Each observed power is a positive multiple of the squared length of the corresponding projection of $w_{\alpha\beta}$. Its gradient within that block is a nonzero multiple of the projection whenever the projection is nonzero.

For $\beta=-1$ both decompositions consist only of two-planes, since $h$ is a square. We can choose one vector in every plane of the two decompositions, making the resulting $r$ vectors independent. To see this, any subfamily of $j$ planes from one and $k$ from the other spans dimension at least $2\max(j,k)\ge j+k$. The following elementary selection principle applies.


For any finite family of subspaces, assume each subfamily spans at least as many dimensions as it has members. One can select an independent vector from each. Induct on the family size, with the assertion immediate at size one. If a nonempty proper subfamily attains equality, make the selections there and pass to the quotient by its span. The remaining subfamilies satisfy the dimension condition by applying the original condition to their union with the tight family. If no such proper subfamily exists, pick any nonzero vector from one member and quotient by its line. Every nonempty subfamily of the others had a spare dimension, so induction again finishes.

Realize the selected vectors as the projections of $w_{+-}$ and $w_{--}$ by summing the selections separately. These two inputs can be prescribed independently, determining $x-z$ and $y$. Their gradient spans intersect trivially by the independence just proved. Varying $z$ makes the other two inputs $w_{++},w_{-+}$ translate by $2z$. A choice off finitely many proper affine subspaces makes every remaining projection nonzero.

Any linear dependence among the gradients of the $m$ distinct power coordinates would give four vectors $d_{\alpha\beta}$ in the four gradient spans with
$$
 \sum d_{\alpha\beta}=\sum\alpha d_{\alpha\beta}=\sum\beta d_{\alpha\beta}=0.
$$
The four vectors must therefore have the form $d_{\alpha\beta}=\alpha\beta d$. Trivial intersection of the two spans with $\beta=-1$ forces $d=0$. Inside each block the gradients are nonzero and orthogonal. There is no dependence.

Consequently some Jacobian minor of size $m$ is a nonzero polynomial in the entries of $x,y,z$. It cannot vanish on the entire positive orthant, or even on any prescribed open box there. Applying the inverse function theorem with the remaining variables fixed yields an open set of realizable power vectors for strictly positive inputs. Each coordinate in (1), after merging conjugates, has nonzero coefficient. The adaptive argument of Section 4 now gives the claimed minimum.

## 6. Sharp noise level and arbitrary linear summaries

In either open-image case let $p$ be the list of distinct query powers and $c$ the vector of coefficients in (1), merging conjugates for real inputs. Thus $\sum|c_i|=1$. For a fixed real matrix $A$, the data $Ap$ determine $Q$ exactly if and only if $c$ is in the row space of $A$. Necessity follows by moving a small distance inside an open ball along a null vector. Sufficiency is immediate.

Suppose now that $Ap$ is observed with worst-case additive error $\delta$ per row. On the unbounded domain of weights of the theorem, the exact minimax absolute error among **all** decoders is
$$
 \delta \min_{A^\top v=c}\|v\|_1
 \tag{2}
$$
for $c$ in the row space. Outside that space the worst-case error is infinite even at zero noise.

Indeed, applying $v$ to the observations proves the upper bound. By finite-dimensional linear-programming duality the minimum equals $\max_{\|Ad\|_\infty\le1}c\cdot d$. For any such $d$, the attainable set contains two vectors $p_0\pm\delta d$, since it contains an open ball and is closed under positive dilation. Their observations can coincide at $Ap_0$, giving error at least $\delta|c\cdot d|$ on one of them. The same argument with arbitrary multiples of a null vector handles failure of the row-space condition. For the full coordinate list the optimal error is exactly $\delta$. The elementary upper and two-input lower inequalities are in [Recoverability.lean](Recoverability.lean). The open-image and duality arguments are paper proofs.

## 7. Returning to positive interpolation

This yields a test of what the positivity input itself enforces. Under the [realization result](PositiveBoundary.md) derived from [OpenAI's positive interpolation, Corollary 6.13 and Example 6.14](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Artin-holomorphy-and-positive-interpolation-December-25-2026/paper.pdf), prescribe the coherent zero sums $Z_\chi$ to equal the Fourier transform of **any** of the real inputs above. The transform has the required conjugation symmetry. Use the same half-line, decay rate, positive one-sided mass and strictly positive local squared norm for every input. The realization gives a nonnegative smooth test for each prescription.

It follows that the fixed-query witnesses, and for $8\mid N$ the adaptive and noise conclusions for real $T$, persist for the corresponding coherent powers $|Z_\chi|^2$ on that class of tests. Even a fixed local squared norm allows positive dilation of coherent data by changing the active zeros. This is a conditional application of the cited interpolation theorem. These tests need not be the particular arithmetic window of an explicit formula. No obstruction to positivity for that specific window follows.

## 8. Checks

Run `python -B verify_powers.py`. For $4\le N\le128$ even it checks the complex differential at $c=2i$ on the stated half-system. For $8\mid N$ in this range it also checks the real rank at a deterministic positive point. The exact rank calculations are in correlation coordinates, which are related by invertible Fourier transformation to the power coordinates. In detail $C(g)=\sum_z f(gz)\overline{f(z)}$ satisfies $C(g^{-1})=\overline{C(g)}$. For real weights keep one real coordinate per inverse orbit. For complex weights keep the real and imaginary parts except that elements of order at most two contribute only a real part. The matrices have integer entries. The two derivative checks and the formal finite witness do not assume any zero hypothesis.
