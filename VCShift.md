# A cubic difference estimate for the high frequencies

This is a further refinement of [VCDescent](VCDescent.md). We keep its localized strip bound, finite descent and displacement hypothesis. We take short differences of good phases at high frequencies. The denominator comparison then runs over **both** the shifts and the Fejér harmonics.

For $1/2\le\theta\le21/40$, put

$$
a_{\rm shift}(\theta)=\max\left(\frac{2+6\theta}{21},\frac{64\theta}{137}\right).
$$

Under the uniform displacement hypothesis in [VCDescent](VCDescent.md),

$$
\log F(x)\le (\log x)^{a_{\rm shift}(\theta)+o(1)}.
$$

One can take the minimum of this exponent and $76\theta/161$ from that note. At $\theta=21/40$, the new exponent is $168/685=0.245255\ldots$, giving $\log F(x)\ll(\log x)^{0.246}$. The statement about the local support family requires no displacement hypothesis.

## 1. Setup

Fix $a_{\rm shift}(\theta)<\alpha<1/4$, put $r_0=\theta-2\alpha$ and take the stages $0\le r\le r_0$ of [VCDescent, Sections 2–4](VCDescent.md). We have

$$
 4.5\alpha-1>3r,\qquad 64r<9\alpha.
 \tag{1}
$$

In particular $0.238<\alpha<0.25$ and

$$
 r\le r_0<9\theta/137<0.035,\qquad w=\alpha+r\le\theta-\alpha<73\theta/137<0.28.
$$

Choose the midpoint $v$ of the range

$$
 \max(0.2,8r)<v<\min(w,9\alpha/8).
 \tag{2}
$$

Indeed $7r<\alpha$ by (1). The intervals have a positive uniform width for $0\le r\le r_0$. Choose a common $\eta>0$ sufficiently small using the strict margins below. Use

$$
 d=\alpha/2-\eta,\quad
 \delta=Y^{-d},\qquad \tau=5-4.5\alpha-3r+3\eta,\qquad T=Y^\tau.
$$

Assume the current set $S$ of at least $cY^\alpha$ labels in a length $2Y^w$ interval within the original window contains no order reversal. Here $c>0$ is fixed. By the Fourier argument of [VCExchange, Section 2](VCExchange.md), some $|t|\le Y^{\tau+\eta}$ has all but at most $Y^{\alpha-\eta}$ of these labels good, i.e. $\|F_t(p)\|\le\delta$, with

$$
F_t(x)=\frac{t+T}{2}\log x+\frac{t-T}{2}\log(x-1).
$$

We split at $|t|=Y^{3.55}$. All relevant $x$ are $Y+O(Y^{\alpha+r_0})$ even for shifted or padded blocks. In this range, for fixed $j\ge1$,

$$
 \frac{(-1)^{j-1}x^j}{(j-1)!}F_t^{(j)}(x)
   =t-\frac{jT}{2Y}
     +O_j\left(\frac{|t|}{Y}+\frac{T(1+|x-Y|)}{Y^2}\right).
 \tag{3}
$$

At low frequencies repeat the original fourth-degree argument with $W=\lfloor Y^w\rfloor$ and $H=\lfloor Y^{r+\eta}\rfloor$. The changed cutoff still gives a negative Taylor exponent $3.55-5+5w+r+\eta$. Also $w>8r$, $d>2r+\eta$ and $4-\tau-\eta>6r$ by the strict margins at $\eta=0$. These are stronger than needed for the low-frequency rational approximation, vanishing and residue terms in [VCDescent, Section 3](VCDescent.md). In particular $w>5r+4\eta$ and $3w>9(r+\eta)$. The low-frequency third derivative case has exponent $(4\alpha-1+3r-2\eta)/3<\alpha$. The low-frequency fourth derivative case either gives a contradiction at $r=0$ or restricts to a shorter interval as in Section 4 of that note. The rest of this proof excludes the high frequencies.

## 2. Many short differences

Assume $Y^{3.55}<|t|\le Y^{\tau+\eta}$. Take a block $u+1,\ldots,u+W$ of length $W=\lfloor Y^v\rfloor$ containing $\gg_c WY^{-r}$ good labels. Put

$$
 G=\lfloor Y^{r+\eta}\rfloor,\qquad H=\lfloor Y^{2r+\eta}\rfloor .
$$

For $1\le g\le G$ let $B_g$ be the number of indices $z$ such that $1\le z<z+g\le W$ and $u+z,u+z+g$ are good. Partition into subintervals of length at most $G$. By Cauchy–Schwarz the count of unordered pairs within subintervals is $\gg_c GW Y^{-2r}$, since the average number of good labels in them is $\gg_c GY^{-r}\to\infty$. Thus $\sum_g B_g\gg_c GW Y^{-2r}$. Retain the shifts $\mathcal G$ with $B_g\ge c' WY^{-2r}$ for a sufficiently small fixed $c'>0$. This preserves the lower bound on the sum.

Write $c_j=F_t^{(j)}(u)/j!$, and set

$$
 D_g(z)=F_t(u+z+g)-F_t(u+z),\quad
 P_g(z)=\sum_{j=1}^4 c_j((z+g)^j-z^j).
$$

The polynomial $P_g$ has degree three and leading coefficient $4g c_4$. Taylor approximation of $F_t'$ to degree three, followed by integration over the shift, gives

$$
 \sup_{0\le z\le W}|D_g(z)-P_g(z)|
  \ll GY^{\tau+\eta-5}W^4=o(1/H).
$$

Indeed $(r+\eta)+(2r+\eta)+\tau+\eta-5+4v=4v-4.5\alpha+6\eta<0$. At the $B_g$ indices we have $\|D_g(z)\|\le2\delta$, so $\|P_g(z)\|\le1/(4H)$ for large $Y$.

For $V_{g,h}=\sum_{z=1}^W e(hP_g(z))$, the Fejér kernel of length $H$ has sum at least a constant times $HB_g$ over this block. Its constant term $W$ is negligible since $H Y^{-2r}\to\infty$ for the retained shifts. Summing over $g\in\mathcal G$ gives

$$
 \sum_{g\in\mathcal G}\ \sum_{1\le h<H}|V_{g,h}|
  \gg_c GHWY^{-2r}.
$$

Retain just the pairs $\mathcal P$ with $|V_{g,h}|\ge W Y^{-2r-\eta}$. The discarded total is negligible, so the lower bound still holds.

## 3. Comparison across shifts and harmonics

Use Baker, Chen and Shparlinski, [*Large Weyl sums and Hausdorff dimension*, (2.1), p. 8](https://arxiv.org/pdf/2108.10439#page=8) and [Lemma 5.5, pp. 23–24](https://arxiv.org/pdf/2108.10439#page=23). Here the degree is three and $D=4$. The bound $|V_{g,h}|/2>W^{3/4+\epsilon_0}$ for some fixed $\epsilon_0>0$ follows from $2r+\eta<v/4$.

Let $p_{j,g}$ denote the coefficient of $z^j$ in $P_g$. For each retained pair write $D_{g,h}=W/|V_{g,h}|$. The lemma gives a positive denominator $q=q_{g,h}$ and integers $b_{j,g,h}$ with

$$
 q\le D_{g,h}^3Y^{o(1)},\qquad
 |q h p_{j,g}-b_{j,g,h}|\le D_{g,h}^3 W^{-j}Y^{o(1)}
 \quad(1\le j\le3).
 \tag{4}
$$

In the notation of that lemma take $q=q_2q_3\le(q_2^{1/2}q_3^{1/3})^3$, and use $q q_2^{-3/2}q_3^{-1}\le1$ for the errors. As in the fourth-degree case, integer parts can be restored and the constant term changes only the phase.

The rationals $b_{3,g,h}/(ghq_{g,h})$ all approximate the same number $4c_4$. Their denominators before reduction are at most $Y^{9r+5\eta+o(1)}$. Cross multiplication of two approximations bounds the absolute value of their integer cross-difference by

$$
 O(Y^{15r+8\eta+o(1)}W^{-3})=o(1)
$$

by (2) and (4). They are therefore identical. Let $Q$ be the common reduced denominator. We have $Q/\gcd(Q,gh)\mid q_{g,h}$, hence

$$
 |V_{g,h}|\le W Y^{o(1)}(\gcd(Q,gh)/Q)^{1/3}.
$$

For $U\ge1$,

$$
 \sum_{j\le U}\gcd(Q,j)^{1/3}
 \le U\sum_{m\mid Q}m^{-2/3}\le UY^{o(1)}
$$

by counting multiples and the divisor bound, since $Q$ is at most a fixed power of $Y$. Using $\gcd(Q,gh)\le\gcd(Q,g)\gcd(Q,h)$ yields

$$
 GHWY^{-2r}\ll_c\sum_{(g,h)\in\mathcal P}|V_{g,h}|
 \le GHWY^{o(1)}Q^{-1/3}.
$$

Thus $Q\le Y^{6r+o(1)}$. By (1) and (3), $|4c_4|\ll Y^{\tau+\eta-4}=o(Y^{-6r})$, since $4-\tau-\eta-6r=4.5\alpha-1-3r-4\eta>0$. The approximation error from (4) is at most $Y^{6r+3\eta+o(1)}W^{-3}=o(Y^{-6r})$. A nonzero rational of denominator $Q$ is impossible. Thus $b_{3,g,h}=0$ for every retained pair.

## 4. Contradiction and count

For any retained pair, (4) with $j=3$ and $b_{3,g,h}=0$ implies

$$
 |4c_4|\le Y^{6r+3\eta+o(1)}W^{-3}=o(Y^{-0.45}).
$$

Indeed $v-2r>0.15$ by $v>0.2$ and $v>8r$, since $2r<v/4$. But (3) and $|t|>Y^{3.55}$ give $|4c_4|\gg |t|Y^{-4}>Y^{-0.45}$ up to a fixed factor. This contradiction finishes the high-frequency argument. It uses the coefficient estimate directly, avoiding an extra harmonic factor that a strip count for $hD_g$ would incur.

The finite descent in [VCDescent, Section 4](VCDescent.md) now excludes sets without a reversal of size at least $Y^\alpha$ in the original window of radius $Y^{\theta-\alpha}$. Sauer–Shelah bounds the log count of prime supports there by $O(Y^\alpha\log Y)$ via [VCExchange, Section 6](VCExchange.md). Outside the window the displacement hypothesis permits at most $O(1)+Y^{\alpha+o(1)}$ changes. The same polynomial bounds for the locations, multiplicities and threshold give $\log F(x)\le(\log x)^{\alpha+o(1)}$. Letting fixed $\alpha$ decrease to $a_{\rm shift}(\theta)$ proves the result.

The [rational check](verify_shift.py) verifies the exponent margins, the two divisor bounds and the finite pair-count estimate in small cases. The analytic proof, including Lemma 5.5 of Baker, Chen and Shparlinski, has not been formalized. The finite arithmetic exchange and trace count are proved in [VCExchange.lean](VCExchange.lean).
