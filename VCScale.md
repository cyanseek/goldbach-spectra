# Dependence on the prime displacement estimate

This is an optional extension of [the order-reversal argument](VCExchange.md). The numerical case there has fixed parameters throughout. The extension below explains how to remove the logarithmic losses, and which exponent follows from a stronger localization input. It uses exactly the same analytic lemma, [Baker, Chen and Shparlinski, (2.1)](https://arxiv.org/pdf/2108.10439#page=8) and [Lemma 5.5](https://arxiv.org/pdf/2108.10439#page=23).

Keep the notation of that argument. Fix $1/2\le\theta\le21/40$ and assume that for every record with threshold $Y-1$, after deleting at most a bounded number of changes of prime support,

$$
 \sum_{p\text{ remaining}} |p-Y|\le Y^{\theta+o(1)}
 \quad (Y\to\infty),
$$

uniformly in the record. Here a change means a member of $S_n\triangle T_{Y-1}$. Define

$$
 a_*(\theta)=\max\left\{\frac{2+8\theta}{25},\,\frac{82\theta}{173}\right\}.
$$

Then

$$
 \log F(x)\le(\log x)^{a_*(\theta)+o(1)}.
$$

At $\theta=21/40$ this gives $a_*=861/3460<0.249$, so in particular $\log F(x)\ll(\log x)^{0.249}$ with no extra logarithm. At $\theta=1/2$ it gives $a_*=6/25$. The latter statement requires the corresponding stronger input. This note proves the implication for either exponent.

## Proof

It suffices to prove the exponent $\alpha+o(1)$ for all fixed $\alpha$ strictly above and sufficiently close to $a_*$. Choose

$$
 a_*<\alpha<\min(1/4,\theta/2),\qquad
 w=\theta-\alpha,\qquad r=\theta-2\alpha=w-\alpha .
$$

Then $\alpha>0.24$, $0<r<0.028$ and $0.24<w<0.285$. For the second bound, $r<9\theta/173\le 189/6920<0.028$ follows from $\alpha>82\theta/173$. The two defining inequalities for $\alpha$ give

$$
 4r<4.5\alpha-1,\qquad 41r<4.5\alpha.
 \tag{A}
$$

Use the original proof on sets of at least $Y^\alpha$ distinct labels inside $[Y-Y^w,Y+Y^w]$. Select a short-block exponent $v$ satisfying

$$
 \max\{0.2,8r\}<v<(4.5\alpha-r)/5 .
 \tag{B}
$$

This is possible by (A) and $4.5\alpha-r>1$. Also $v<0.225<w$. Fix a sufficiently small $\eta>0$ after $\alpha$ and $v$ have been chosen. Use the following parameters in Sections 2–5 of the order-reversal argument.

| Quantity | Choice |
|---|---|
| Good-phase tolerance $\delta$ | $Y^{-d}$ with $d=\alpha/2-\eta$ |
| Right side of the nonconcentration inequality (5) | $Y^\eta$ |
| Twist $T$ | $Y^\tau$ with $\tau=5-4.5\alpha+2\eta$ |
| Fourier tail starts at | $Y^{\tau+\eta}$ |
| Low and high frequency split | $Y^{3.3}$ |
| Block length $W$ | $\lfloor Y^w\rfloor$ at low frequencies, $\lfloor Y^v\rfloor$ at high frequencies |
| Number $H$ in the Fejér kernel | $\lfloor Y^{r+\eta}\rfloor$ |
| Retained harmonics | $|V_h|\ge W Y^{-r-\eta}$ |

We check the inequalities that change.

1. Failure of (5) leaves at most $Y^{2d+\eta}=Y^{\alpha-\eta}$ bad labels. Some block contains $\gg W Y^{-r}$ good ones. The harmonic cutoff exceeds the reciprocal of this density by a power, and $r+\eta<d$. For Taylor approximation the two exponents after multiplication by $H$ are at most
   $$
    3.3-5+5w+r+\eta,\qquad
    \tau+\eta-5+5v+r+\eta .
   $$
   Both are negative by $w<0.285$, $r<0.028$, and (B). We used $\tau-1<3.3$.
2. The large Weyl sum threshold has a fixed positive margin since $r+\eta<v/8$. The uniqueness comparison is valid because $9(r+\eta)<3v$. The common reduced denominator of each third or fourth coefficient approximation is at most $Y^{4r+o(1)}$. The coefficient error is at most $Y^{4(r+\eta)-3v+o(1)}=o(Y^{-4r})$. By (A) the fourth coefficient is $O(Y^{\tau+\eta-4})=o(Y^{-4r})$. When the fourth derivative cancels, the third coefficient is $O(Y^{\tau-4})=o(Y^{-4r})$ as well. The strict margins force the corresponding reduced rationals to vanish.
3. In (6) the first term is $O(WY^{r+\eta-d})=o(WY^{-r})$ since $d>2r+\eta$. The last term is $O(Y^{4(r+\eta)+o(1)})=o(WY^{-r})$ since $v>8r$. In the high range the middle term has exponent $(0.7-d)/4<v-r$, using $v>0.2$, $r<0.028$ and $d>0.119$. In the low range the fourth-derivative case has exponent
   $$
    (5-\tau-d)/4=\alpha-\eta/4<\alpha.
   $$
   In the low range with cancellation, the third-derivative case has exponent $(4-\tau-d)/3=(4\alpha-1-\eta)/3<0$. The required number of good points in the low range is $\gg Y^\alpha$. This yields the contradiction.

The Fourier inversion and shattering steps are unchanged. The log of the number of supports inside the window is $O(Y^\alpha\log Y)$. Outside it there are at most $O(1)+Y^{\theta-w+o(1)}=Y^{\alpha+o(1)}$ changes. The [primorial comparison](SparseTotient.md) bounds their possible locations and the remaining repeated factor by powers of $Y$. Summing over $Y\ll1+\log x$ and then letting the fixed exponent $\alpha$ decrease to $a_*$ gives the claim. No assertion about a uniform implied constant as $\alpha\downarrow a_*$ is needed.

The script [verify_scale.py](verify_scale.py) checks the rational endpoint computations and the variable-parameter inequalities by exact linear optimization over a polygon. The analytic steps remain paper arguments.
