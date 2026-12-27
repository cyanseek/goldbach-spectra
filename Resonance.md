# A sharp denominator threshold for Goldbach sums in moving intervals

*27 December 2026.* The lower bound in this note needs no hypothesis about zeros or primes. The upper bound uses the same Dirichlet Riemann hypothesis as the [translated spectrum estimate](ShiftedGoldbach.md). We give a formula for **each real frequency** with an absolute implied constant and a logarithmic loss in the error. We then determine when substituting the nominal rational frequency in the main term still works. An obstruction comes from two frequencies within a fraction of a turn of one another over the entire interval being measured.

## 1. Two statements

Keep the notation of [the first note](ShiftedGoldbach.md). Thus $e(t)=\exp(2\pi it)$, $N$ ranges over even integers in $[X,2X]$, and
$$
 B_N(I;\xi)=\sum_{\substack{p+p'=N\\p\in I}}\log p\log p'\,e(\xi p)
$$
counts ordered prime pairs. Put
$$
 \mathcal L_N(\gamma)=\mathfrak S(N) A_N(\gamma),
 \qquad A_N(a/q)=
 \frac{\sum_{u\in\Omega_N(q)} e(au/q)}{|\Omega_N(q)|},\qquad
 \Omega_N(q)=\{u\bmod q\colon (u(N-u),q)=1\}.
$$
Write $\|Z\|_{\rm int}=(\sum_N\sup_{I\subset[0,N]}|Z_N(I)|^2)^{1/2}$, with the supremum over intervals.

**Theorem 1 (arbitrary real phase).** Suppose the Dirichlet zero hypothesis holds. Put $P=\lfloor X^{1/4}/4\rfloor$ and $U=X^{1/3}$. Given $\xi\in\mathbb R/\mathbb Z$, there is at most one reduced rational $\gamma$ of denominator at most $U$ at circular distance at most $P/(2X)$ from $\xi$. If there is one, put $\beta=\xi-\gamma$ in $[-1/2,1/2)$ and set
$$
 M_N(I;\xi)=\mathcal L_N(\gamma)\int_I e(\beta u)\,du.
$$
If there is none, put $M_N(I;\xi)=0$. Then uniformly for each such $\xi$,
$$
 \boxed{\quad \|B(\xi)-M(\xi)\|_{\rm int}\ll X^{5/4}(\log X)^C .\quad} \tag{1}
$$
The frequency is fixed before summing over $N$. The interval is free to change with $N$.

**Theorem 2 (rational frequencies).** For a real $1\le D\le X$ put
$$
 \mathcal E_X(D)=\max_{\substack{1\le d\le D\\b\bmod d}}
 \left\| B_N(I;b/d)-\mathcal L_N(b/d)|I| \right\|_{\rm int}.
$$
Let $Q_j$ be the product of the first $j$ odd primes, $Q_0=1$. For $m\ge1$ put
$$
 k(m)=\max\{j:Q_j\le m\},\qquad
 W(p)=\frac{p\sqrt{p(2p-3)}}{(p-1)^2},\qquad
 H(m)=\prod_{p\mid Q_{k(m)}}W(p).
$$
Then, with absolute implied constants,
$$
 \begin{aligned}
 \mathcal E_X(D)&\gg \sqrt X\, D\, H(X/D) &&(4\sqrt X\le D\le X),\\
 \mathcal E_X(D)&\ll X^{5/4}(\log X)^C+\sqrt X\,D\, H(X/D)
 &&(1\le D\le X;\ \text{Dirichlet RH}). \tag{2}
 \end{aligned}
$$
In particular the second term has **no logarithmic loss**. The lower bound is unconditional. For every fixed $\epsilon>0$, the estimate $\mathcal E_X(D)\ll X^{5/4}(\log X)^C$ holds under the stated hypothesis up to $D=X^{3/4-\epsilon}$. At $D=X^{3/4}/(\log X)^B$ it fails for every fixed $B$ and $C$.

More precisely, put
$$
 D_c(X)=X^{3/4}\exp\left(-c\,\frac{\log X}{\log\log X}\right).
$$
For $c>(\log 2)/8$ the estimate holds under the stated hypothesis. For $c\le(\log 2)/8$ it fails unconditionally, including equality. For arbitrary $D(X)$ the precise criterion up to powers of a logarithm is
$$
 D\,H(X/D)\le X^{3/4}(\log X)^{O(1)}.
$$
This is a threshold for the **specified rational main term**. It places no obstruction on the real-frequency formula (1).

## 2. Proof of Theorem 1

Use the functions $F,V$ from [Section 2 of the first note](ShiftedGoldbach.md). The normalized circle estimate for $F(\alpha)F(\alpha+\xi')-V(\alpha)V(\alpha+\xi')$ is uniform in every real translation $\xi'$. For the Fejér frequencies put $\xi'=\xi+j/(4X)$, $|j|<P$.

Group the model arc pairs by the reduced difference $\gamma=a/q$ between the second and first centers. Necessarily $q\le P^2$ and $\|\gamma-\xi\|_{\mathbb R/\mathbb Z}\le9P/(4X)$. For each group the integral in its coefficient is the same for every pair apart from the phase at the first center. Consequently the group's coefficient equals
$$
 J_P(N;\gamma)
 \int_{\substack{|\alpha|\le P/X\\|\alpha+s|\le P/X}}
 K(\alpha)K(\alpha+s)e(-N\alpha)\,d\alpha,
 \qquad s=\xi'-\gamma\bmod1,\quad |s|\le 1/2.
$$
The finite arithmetic coefficient $J_P$ is exactly that in Section 3 of the first note. The integral is $O(X)$ by Cauchy–Schwarz, uniformly in $s$.

Two bounds from the grouping by local types will be useful. Uniformly for $q\le P^2$,
$$
 \begin{aligned}
 |J_P(N;\gamma)-\mathcal L_N(\gamma)|&\ll P^{-1}(\log X)^C\tau(N)^2,\\
 |J_P(N;\gamma)|&\ll_\epsilon X^\epsilon/q .
 \end{aligned} \tag{3}
$$
The first is the proof of (6) in the first note, which already treated cutoffs below 1. Its calculation of the tail uses no restriction $q\le P$. For the second use absolute values of the grouped order types before truncation. Each prime $p\mid q$ contributes at most $2/(p-1)+(p-2)/(p-1)^2\le 6/p$. The remaining sum costs $O(\tau(N))$ by the dyadic argument there. Thus the bound follows from $6^{\omega(q)}\tau(N)\ll_\epsilon X^\epsilon$. If $q$ is not squarefree all terms are zero.

In a dyadic denominator range $Q<q\le2Q$ the candidate fractions have spacing at least $1/(4Q^2)$, so the number is $O(1+P Q^2/X)$. For $q>U$ their total contribution in one such range to the coefficient is
$$
 \ll_\epsilon X^\epsilon (X/Q+PQ)\ll_\epsilon X^{3/4+\epsilon}.
$$
For the desired bound without a power loss at $Q=P^2$, one needs a little more than this last estimate. The integral above is in fact
$$
 \ll \frac{X\log X}{1+X|s|}.
$$
Indeed one of $|\alpha|,|\alpha+s|$ is at least $|s|/2$, and the other kernel integrates in absolute value to $O(\log X)$ on its arc. Order the fractions by distance to $\xi'$. The closest contributes at most $O_\epsilon(X^{1+\epsilon}/Q)$ and the remaining weights $1/(1+X|s|)$ sum to $O((Q^2/X)\log X)$ by spacing. The improved bound is $O_\epsilon(X^\epsilon(X/Q+Q)\log^2 X)$, which for $Q\ge U/2$, $Q\le P^2$ saves a fixed power on $X^{3/4}$ on taking $\epsilon=1/48$. This absorbs the sum over the dyadic ranges.

For $q\le U$ there is at most one candidate within $9P/(4X)$ of $\xi$ since $9P/(2X)<U^{-2}$ for large $X$. Its sum of absolute pair weights is at most $\sum_{r\le P}1/\varphi(r)\ll(\log X)^2$ by Cauchy–Schwarz, independently of the shift. If the distance from $\xi$ exceeds $P/(2X)$ then $|s|\ge P/(4X)$, so the coefficient is $O((X/P)(\log X)^3)$. Otherwise $|s|\le3P/(4X)$ and we may extend the product integral to the real line with error $O(X/P)$. To see this, outside the overlap one argument has absolute value $>P/X$, the other is at least a quarter of it in absolute value. The extended integral gives
$$
 e^{-N/X}\int_0^N e((\beta+j/(4X))u)\,du.
$$
Use the first bound in (3) to replace its coefficient by $\mathcal L_N(\gamma)$. The fourth divisor-moment estimate in the first note shows that the resulting error has $\ell^2_N$ norm $O(X^{5/4}(\log X)^C)$.

Combine these estimates with (5) in the first note, remove the factor $e^{-N/X}$ and proper prime powers, and sum the Fejér coefficients as in Section 5 there. The additional phase on the continuous integral has modulus one, so the smoothing error does not change. This proves (1).

## 3. The second moment of the local factor

For odd squarefree $q$ write $W(q)=\prod_{p\mid q}W(p)$, including $W(1)=1$. For every reduced $\gamma=a/q$ with $q\le\sqrt X$ odd and squarefree,
$$
 \left(\sum_N|\mathcal L_N(\gamma)|^2\right)^{1/2}
 \asymp \sqrt X\,\frac{W(q)}q. \tag{4}
$$
For even squarefree $q$ the same assertion holds up to absolute constants with the odd part of $q$ in place of $q$. The local average at 2 has modulus one for even targets. A denominator containing a square gives zero.

To prove (4), use the complete local factor at $p\mid q$, including the singular factor. Its value as a function of $N\bmod p$ is
$$
 \begin{cases}
 -p/(p-1)^2,& N=0\bmod p,\\
 -p(1+e(a_p N/p))/(p-1)^2,& N\ne0\bmod p,
 \end{cases}
$$
where $a_p$ is a nonzero local numerator from the Chinese remainder theorem. Since $\sum_{j=1}^{p-1}|1+e(a_pj/p)|^2=2(p-2)$, the average square is exactly
$$
 \frac{p(2p-3)}{(p-1)^4}=\frac{W(p)^2}{p^2}.
$$
The average of the product over one period of even targets is the product of the local averages.

The remaining singular factors have a uniform positive lower bound. For the upper bound, conditional on any one class modulo $2q$, their squared product is at most
$$
 4\prod_{\substack{p\mid N\\p\nmid 2q}}\left(\frac{p-1}{p-2}\right)^2 .
$$
Expand the product into a divisor sum with nonnegative squarefree-supported multiplicative coefficients $g$, where $g(p)=((p-1)/(p-2))^2-1\le 9/p$ for $p\ge3$, $p\nmid q$, and $g(p)=0$ for $p\mid 2q$. There are $O(X/(qt)+1)$ integers in the class divisible by each $t$ with $g(t)>0$. The sum in one class is thus
$$
 \ll (X/q)\sum_{t\ge1}\frac{g(t)}t+\sum_{t\le2X}g(t)\ll X/q .
$$
Indeed the first sum converges by the Euler product, and the second is $O((1+\log(2X))^9)$ by bounding $9^{\omega(t)}$ on squarefree integers by the ordered nine-fold divisor function. Each class contains $\asymp X/q$ targets. This proves (4) with constants independent of the modulus.

The function $W(p)$ is decreasing for real $p\ge3$ since the logarithmic derivative has the sign of $9-5p$. It lies between $\sqrt2$ and $9/4$. For any odd squarefree $q$ and any $m\ge1$ it follows that
$$
 W(q)\min(1,m/q)\le(9/4) H(m). \tag{5}
$$
Indeed, if $j=\omega(q)\le k(m)$ we have $W(q)\le H(m)$. Otherwise $W(q)/q\le W(Q_j)/Q_j$. The first prime after $Q_{k(m)}$ in the product puts the new product above $m$, and each subsequent factor $W(p)/p$ is smaller than 1. This proves (5).

## 4. Proof of the upper bound in (2)

Reduce $b/d$. If this frequency is the selected rational in (1), the two main terms agree. Otherwise its reduced denominator exceeds $U$, since a denominator at most $U$ would give distance zero in the selection rule. The nominal main term then has norm $O_\epsilon(X^{3/2+\epsilon}/U)$ by the local product bound $|A_N(b/d)|\ll_\epsilon d^{-1+\epsilon}$ for a reduced fraction. For this bound use the two excluded residues at each odd prime, giving at most $2/(p-2)$, and use vanishing on nonsquarefree denominators.

If a different $\gamma=a/q$ is selected, then $|\beta|\ge1/(dq)$ by rational spacing. Hence
$$
 \left|\int_I e(\beta u)\,du\right|\ll\min(X,Dq).
$$
By (4), its main term has norm at most a constant times $\sqrt X\,D\,W(q)\min(1,X/(Dq))$, with a harmless constant for the prime 2. Equation (5) with $m=X/D$ finishes the proof.

## 5. An unconditional obstruction

Take $4\sqrt X\le D\le X$, $q=Q_{k(X/D)}$. Thus $q\le X/D\le\sqrt X/4$. Choose the largest $d\le D$ of the form $qb-1$ divisible by 4. Such values lie in one progression of step $4q$, hence $3D/4<d\le D$. We have
$$
 (b,d)=1,\qquad A_N(b/d)=0,\qquad
 \delta=b/d-1/q=1/(dq).
$$
Both $q$ and $d$ are allowed denominators. The case $q=1$ simply uses the zero frequency modulo one. Take $I=[0,dq/4]\subset[0,N]$ so that $|\int_I e(\delta u)\,du|=\sqrt2\,dq/(2\pi)$.

For each target let $R_N(\xi)$ denote the supremum of the absolute error with nominal rational main term at $\xi$. Partial summation on $I$ with respect to the signed complex discrepancy measure at $1/q$ gives
$$
 |\mathcal L_N(1/q)|\frac{\sqrt2\,dq}{2\pi}
 \le R_N(b/d)+(1+\pi/2)R_N(1/q).
$$
Indeed the perturbing factor $e(\delta u)$ has supremum norm 1 and total variation $\pi/2$ on this interval. Take the $\ell^2_N$ norm and apply (4). This gives the lower bound without invoking (1) or any information about the distribution of the primes in $B_N$.

## 6. Size of the threshold

The comparison $D\,H(X/D)\ll X^{3/4}(\log X)^C$ is automatic for $D<4\sqrt X$, since $H(m)=m^{o(1)}$ as $m\to\infty$. In the rest of the range (2) proves both directions of the criterion. For $D\le X^{3/4-\epsilon}$ it holds by the same subpower bound. To locate the transition more precisely, write $L=\log X$, $l=\log L$.

For $m\to\infty$,
$$
 \log H(m)=\tfrac12(\log 2)\,k(m)+O(\log\log(3m)),\qquad
 k(m)=\frac{\log m}{\log\log m}+\frac{\log m}{(\log\log m)^2}
        +O\left(\frac{\log m}{(\log\log m)^3}\right).
$$
For the first estimate use $\log W(p)=\tfrac12\log 2+O(1/p)$ and the bound on the reciprocal-prime sum. For the second, the last prime $y$ in $Q_{k(m)}$ satisfies $\vartheta(y)=\log m+O(\log y)$ by Bertrand's postulate. Thus $y=\log m+O(\log m/(\log\log m)^4)$ by the classical prime number theorem with logarithmic power saving. Apply its expansion for $\pi(y)$ and subtract one.

For $D=D_c(X)$ we have $\log(X/D)=L/4+cL/l$. Substitution gives
$$
 \log\frac{D H(X/D)}{X^{3/4}}
 =\left(\frac{\log2}{8}-c\right)\frac{L}{l}
 +\frac{\log 2}{2}\left(c+\frac{1+\log4}{4}\right)\frac{L}{l^2}
 +O_c(L/l^3).
$$
The second coefficient is positive at the critical $c=(\log2)/8$, proving the endpoint claim. The choice $D=X^{3/4}/(\log X)^B$ also fails by the leading term, or by monotonicity of $\mathcal E_X(D)$ and comparison with any sufficiently small fixed $c>0$.

## 7. Scope

The bound (1) uses the circle estimate [proved in Lean](Shifted.lean) and the [local Fourier identity](Matched.lean). The [additional formal file](Resonance.lean) computes the exact local mean square, constructs the nearby coprime fraction with its separation, and combines the two pointwise discrepancies in a sum of squares. The analytic input, the global mean-square estimates and the asymptotics are on paper. The rational lower obstruction only needs elementary finite identities, an integral and partial summation. It is an obstruction to a uniform estimate at the stated scale, with no assertion that any even target has zero representations.

Run `python3 verify_resonance.py` for [independent arithmetic checks](verify_resonance.py) of the averages in 312 local cases, 10,140 intervals for the envelope and 6,278 nearby rational pairs. The local sums are squared in the integral group ring before evaluation at a primitive root. No floating-point comparison is needed.
