# A finite common-denominator criterion

[Harmonic.lean](Harmonic.lean) formalizes a step used with fourth-degree Weyl sums in [VCExchange](VCExchange.md) and with cubic differences in [VCShift](VCShift.md). It has no arithmetic-distribution or asymptotic hypotheses. Its inputs are finite bounds on masses, denominators and approximation errors, supplied in those notes by the separate Fourier and large-sum arguments.

## Statement

Let $k\ge1$ be an integer, $G,H$ positive integers and $S\subseteq [1,G]\times[1,H]$ a set of integer pairs. For each $z=(g,h)\in S$ take $v_z\ge0$, an integer $q_z\ge1$, an integer $b_z$ of either sign, and put $m_z=ghq_z$. Suppose

$$
\sum_{z\in S}v_z\ge GH\mu,\qquad
v_z^k q_z\le C,\qquad
m_z\le D,\qquad |m_z\gamma-b_z|\le E
$$

for a common real $\gamma$ and nonnegative real parameters $\mu,C,D,E$. Let $B$ bound the number of positive divisors of every positive integer at most $D$. If

$$
 2DE<1,\qquad (|\gamma|+E)CB^2<\mu^k,
$$

then $b_z=0$ for every $z\in S$. This is **Harmonic.eliminate_of_mass** with $k=l+1$ and the names $r,\alpha$ for $\mu,\gamma$. The empty case is immediate. The second strict inequality cannot in general be weakened to a non-strict inequality. Take $G=H=1$, a single pair with $v=q=b=1$, $\gamma=\mu=C=D=B=1$ and $E=0$.

## Proof

The cross-difference of two approximations is an integer of absolute value at most $2DE<1$, so all $b_z/m_z$ are equal. Suppose one numerator is nonzero and let $Q$ be the reduced denominator. Then $1\le Q\le D$, $Q\mid ghq_z$ for each pair, and

$$
 1\le Q(|\gamma|+E).
$$

Divisibility implies $Q\mid q_z\gcd(Q,gh)$. Also $\gcd(Q,gh)$ divides $\gcd(Q,g)\gcd(Q,h)$. Both statements follow from the elementary fact that $a\mid Q$ and $a\mid mn$ imply $a\mid\gcd(Qn,mn)=n\gcd(Q,m)$. Grouping indices by $d=\gcd(Q,j)$ gives

$$
 \sum_{j=1}^U\gcd(Q,j)\le\sum_{d\mid Q}d\lfloor U/d\rfloor\le U B .
$$

By convexity of the $k$-th power on the nonnegative reals, extending $v$ by zero outside $S$,

$$
 QGH\mu^k
 \le Q\sum_{z\in S}v_z^k
 \le C\sum_{g=1}^G\sum_{h=1}^H\gcd(Q,gh)
 \le CGHB^2.
$$

In the Lean proof the first inequality follows by applying convexity on $S$ and then diluting to the whole box. This proves $Q\mu^k\le CB^2$, contradicting the second strict inequality and $1\le Q(|\gamma|+E)$.

## How to use the criterion in the two estimates

For [VCExchange, Section 4](VCExchange.md), take $G=1$, $k=4$, $v_{1,h}=|V_h|/W$ for the retained harmonics and $\gamma=c_j$ for $j=3$ or $4$ in the indicated ranges. Then $\mu\gg Y^{-0.027}$, $C=Y^{o(1)}$, $D\le Y^{5(0.02705)+o(1)}$ and $E\le Y^{4(0.02705)+o(1)}W^{-j}$. This gives $DE=o(1)$. When $|\gamma|\ll Y^{-0.119}$, the criterion applies because $B=Y^{o(1)}$ by the divisor estimate, and $0.119>4(0.027)$.

For [VCShift, Section 3](VCShift.md), take $k=3$, $v_{g,h}=|V_{g,h}|/W$ for the retained pairs and $\gamma=4c_4$. Then $\mu\gg_c Y^{-2r}$, $C=Y^{o(1)}$, $D\le Y^{9r+5\eta+o(1)}$ and $E\le Y^{6r+3\eta+o(1)}W^{-3}$. The inequalities $3v>15r+8\eta$, $3v>12r+3\eta$ and $4-\tau-\eta>6r$ from that argument give $DE=o(1)$ and $(|\gamma|+E)CB^2=o(Y^{-6r})$. Thus all the corresponding numerators vanish. Applying the criterion here avoids any separate fractional-power divisor estimate.

The two applications use the estimates of Baker, Chen and Shparlinski, [equation (2.1)](https://arxiv.org/pdf/2108.10439#page=8) and [Lemma 5.5](https://arxiv.org/pdf/2108.10439#page=23). Their theorem and the Fourier construction of the input bounds are outside the Lean formalization.
