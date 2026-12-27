# Localizing the flat part of a phase lowers the record-count exponent

This note strengthens [the scaled estimate](VCScale.md). It uses the Fourier and shattering argument of [VCExchange](VCExchange.md) with a different choice of twist. All arithmetic hypotheses for passing from local supports to records remain unchanged.

**Result.** Let $1/2\le\theta\le21/40$. Suppose that at each threshold $Y-1$ for a sparsely totient record, all but a bounded number of the changes of prime support from the primorial have total displacement at most $Y^{\theta+o(1)}$, uniformly as $Y\to\infty$. With the notation of [VCExchange, Section 6](VCExchange.md),

$$
\boxed{\displaystyle \log F(x)\le (\log x)^{76\theta/161+o(1)}.}
$$

At $\theta=21/40$ the exponent is $57/230=0.247826\ldots$. In particular $\log F(x)\ll(\log x)^{0.248}$. At $\theta=1/2$ the exponent would be $38/161$ under the corresponding displacement hypothesis. Only the final passage to records uses the displacement estimate.

The improvement comes from estimating the set where the first derivative is small. Outside it the count in (6) of [VCExchange](VCExchange.md) improves. Inside it a fixed proportion of the original labels, if present, lies in a shorter interval. We restart the Fourier argument on just those labels. The next twist may differ from the first.

## 1. A localized form of the strip bound

In the notation of [VCExchange, Section 3](VCExchange.md), take $k=4$. Thus $R$ is $C^4$ on an interval of length $W$, $|R^{(4)}|\ge h\lambda>0$, $\operatorname{osc}R\le M$, $P$ has integer coefficients, $q,h$ are positive integers and $0<h\delta<1/4$. For any $D>0$ set

$$
\mathcal E=\{z:|R'(z)|\le h\lambda D^3\}.
$$

This set is covered by at most three intervals of length $O(D)$. Outside this set one has

$$
\#\{n\in\mathbb Z\text{ in the interval},\ n\notin\mathcal E:
       \|R(n)+P(n)/q\|\le h\delta\}
\ll h\delta W+\frac{\delta}{\lambda D^3}+q(M+1).
\tag{1}
$$

Indeed $R''$ has at most two zeros by Rolle's theorem. On each of at most three intervals of monotonicity of $R'$, the part of $\mathcal E$ is an interval. If it has length $\ell$, the third forward difference of $R'$ with step $\ell/3$ has absolute value at most $8h\lambda D^3$ and at least $h\lambda(\ell/3)^3$ by three integrations. This proves the length bound. On each of the remaining intervals $R$ is monotone with $|R'|$ monotone. Use the inverse change of variable and the decomposition into residue classes in (6) of [VCExchange](VCExchange.md). The first strip encountered from the end of largest inverse derivative now has preimage length at most $2h\delta/(h\lambda D^3)$. The subsequent strips cost $O(h\delta W)$ in length per residue class by comparison with the preceding gaps. The endpoint counts give $O(q(M+1))$ as before. This proves (1).

## 2. Parameters on successively shorter intervals

Fix $\alpha$ with

$$
 76\theta/161<\alpha<1/4,\qquad r_0=\theta-2\alpha.
$$

In particular $0<r_0<9\alpha/76$. We will show that every set $S$ of at least $Y^\alpha$ distinct integers in $[Y-Y^{\alpha+r_0},Y+Y^{\alpha+r_0}]$ has a pair of disjoint subsets giving (1) of [VCExchange](VCExchange.md). No prime distribution theorem is used for this local claim.

At a given stage let $0\le r\le r_0$, $w=\alpha+r$, and assume that at least $cY^\alpha$ labels remain in an interval of length $\le 2Y^w$ inside the original one, with fixed $c>0$. The new interval need not be centered at $Y$. Choose

$$
 \max(1/5,8r)<v<\frac{4.5\alpha+2r}{5}.
 \tag{2}
$$

This is possible because $38r<4.5\alpha$ and $4.5\alpha>1$. We have $v<w$. Choose $v$ to be the midpoint of the indicated range at each $r$. There is a sufficiently small common $\eta>0$ for all $0\le r\le r_0$, by the strict inequalities below, continuity and compactness. Set

$$
 d=\alpha/2-\eta,\qquad
 \tau=5-4.5\alpha-3r+3\eta,\qquad
 \delta=Y^{-d},\qquad T=Y^\tau,\qquad H=\lfloor Y^{r+\eta}\rfloor.
$$

Use the notation $F_t=ta+Tb$ from [VCExchange](VCExchange.md). If the current set of labels has no order reversal, the Fourier argument (2)–(5) there supplies some $|t|\le Y^{\tau+\eta}$ such that

$$
 \sum_{p\in S}\|F_t(p)\|^2\le Y^\eta.
$$

Here and below $S$ means the current set. Indeed the lower bound in (3) is an inverse power of $Y$, while the Schwartz tail and the contribution from phases violating the display would both be smaller than every fixed inverse power. All but at most $Y^{2d+\eta}=Y^{\alpha-\eta}$ labels are good, meaning $\|F_t(p)\|\le\delta$.

Use blocks of length $W=\lfloor Y^w\rfloor$ for $|t|\le Y^{3.3}$ and $W=\lfloor Y^v\rfloor$ otherwise. A block contains $\gg_c W Y^{-r}$ good labels. Throughout all blocks, including a padded endpoint, $x=Y+O(Y^{\alpha+r_0})$ and $\alpha+r_0<0.28$. This last exponent can be used instead of $w$ in the expansion (7) of [VCExchange](VCExchange.md), since only $|x-Y|=o(Y)$ is needed there.

## 3. Uniform checks for the Fourier argument

Here $0.236<\alpha<0.25$, $0\le r<0.030$, $d>0.117$ for sufficiently small $\eta$, and $\tau-1<3.3<\tau$. Perform the fourth-degree Taylor, Fejér and rational approximation steps of [VCExchange, Section 4](VCExchange.md). We give the margins to account for the new exponents.

* The Taylor error after multiplication by $H$ has exponent at most $3.3-5+5w+r+\eta$ at low frequencies and $\tau+\eta-5+5v+r+\eta$ at high frequencies. Both are strictly negative, the latter by (2). Also $d>r+\eta$ and $H Y^{-r}\to\infty$. Thus the retained harmonics $1\le h<H$ with $|V_h|\ge W Y^{-r-\eta}$ satisfy $\sum |V_h|\gg_c HWY^{-r}$.
* Since $v>8r$, we have $r+\eta<v/8$ with fixed positive margin. This is the threshold for the fourth-degree case of Baker, Chen and Shparlinski, [equation (2.1)](https://arxiv.org/pdf/2108.10439#page=8) and [Lemma 5.5](https://arxiv.org/pdf/2108.10439#page=23). The common rational comparison works because $9(r+\eta)<3v$. For each of the third and fourth coefficients the reduced denominator is at most $Y^{4r+o(1)}$ by the divisor sum over all retained harmonics. The approximation error is at most $Y^{4(r+\eta)-3v+o(1)}=o(Y^{-4r})$.
* We have $4-\tau-\eta-4r=4.5\alpha-1-r-4\eta>0$ by the ranges just given. Therefore $|c_4|\ll Y^{\tau+\eta-4}=o(Y^{-4r})$, and its common rational is zero. In the case $|t-2T/Y|<T/(8Y)$, $|c_3|\ll Y^{\tau-4}$, so its rational is zero as well. For any retained harmonic the residual polynomial subtraction therefore gives $R=h F_t(u+\cdot)-P/q$ and $q(1+\operatorname{osc}R)\ll Y^{4(r+\eta)+o(1)}$ as in (9) there.

For all the counts below, $h\delta W=o(WY^{-r})$ because $d>2r+\eta$, and $q(1+\operatorname{osc}R)=o(WY^{-r})$ because $v>5r+4\eta$. A good label satisfies the strip condition for the harmonic $h$, since $\|hF_t\|\le h\delta$ there.

At high frequencies the fourth derivative case of the original (6) has $\lambda\asymp Y^{-0.7}$. The middle term has exponent $(0.7-d)/4<v-r$. This contradicts the required number of good labels. At low frequencies with $|t-2T/Y|<T/(8Y)$, use the third derivative and $\lambda\asymp Y^{\tau-4}$. The middle exponent is
$(4-\tau-d)/3=(4\alpha-1+3r-2\eta)/3<\alpha$. Again we have a contradiction.

## 4. A finite descent

The remaining case has low frequency and $|t-2T/Y|\ge T/(8Y)$, so the fourth derivative is bounded below with $\lambda\asymp Y^{\tau-5}$. The block contains $\gg_c Y^\alpha$ good labels.

If $r=0$, use the original (6). The middle exponent is $(5-\tau-d)/4=\alpha-\eta/2$, a contradiction. For $r>0$ choose once and for all an integer $J$ large enough that $\rho=r_0/J<\eta/4$. Use the successive values $r=r_0,r_0-\rho,\ldots,\rho,0$. At a positive step apply (1) above with $D=Y^{w-2\rho}$. The middle exponent is now

$$
 5-\tau-d-3(w-2\rho)=\alpha-2\eta+6\rho<\alpha .
$$

Thus all but $o(Y^\alpha)$ good labels in the block lie in at most three intervals of length $O(Y^{w-2\rho})$. Some interval contains $\gg_c Y^\alpha$ of them. Its length is at most $2Y^{w-\rho}$ for sufficiently large $Y$. Intersect with the original interval if needed. These labels are a valid input at the next step, with another positive constant independent of $Y$. A reversal there would already be a reversal on the original set. The number of steps is fixed before letting $Y$ grow, so every lower bound retains a fixed positive constant. This proves the local assertion.

Finally the Sauer–Shelah step in [VCExchange, Section 6](VCExchange.md) bounds the log count of record supports inside the initial interval by $O(Y^\alpha\log Y)$. Its radius is $Y^{\alpha+r_0}=Y^{\theta-\alpha}$. Thus at most $O(1)+Y^{\alpha+o(1)}$ changes lie outside under the stated displacement hypothesis. Their possible locations and the repeated factor are polynomially bounded in $Y$ by the [primorial comparison](SparseTotient.md). Summing over integer thresholds $Y\ll1+\log x$ and taking fixed $\alpha$ arbitrarily close to $76\theta/161$ proves the result.

The [parameter check](verify_descent.py) uses rational arithmetic on a compact polytope of limiting exponents. The analysis is a paper proof. The finite arithmetic exchange and shattering bound used in this argument are formalized separately in [VCExchange.lean](VCExchange.lean).
