# Most coordinates need no logarithmic amplification

In [the dyadic Fourier sampling lemma](SparseFourier.md), the
worst-coordinate noise constant grows as $(N/k)(1+\log k)$.
[An obstruction](SparseObstruction.md) rules out an absolute multiple
of $N/k$ for all coordinates simultaneously. For a prescribed finite
moment of the coordinatewise errors one can remove the dependence on
$\log k$ while retaining a worst-coordinate bound. The design below
is deterministic.

**Theorem.** Fix any $1\le p<\infty$. Under the hypotheses of the
sampling lemma, at most $4108 k$ coefficients suffice for a linear
decoder with
$$
 \left(\frac1k\sum_{i\in S}|\widetilde z_i-z_i|^p\right)^{1/p}
     \le C p\,\frac Nk E,
 \qquad
 \|\widetilde z-z\|_\infty
     \le (2+256(N/k)l)E .
$$
Here $l=1+\lfloor\log_2 k\rfloor$ and $C$ is absolute. One selected
set of Fourier indices works for all signal and error realizations
at this $p$. The stronger quantile assertion below also describes
how to trade off the gains of different coordinates.

## 1. A schedule of desired gains

For any prescribed positive nonincreasing sequence $u_0,\ldots,u_{l-1}$
of sum at most two, take the least dyadic $m_t$ at least
$$
 \max(512 k\,2^{-t},\ k/l,\ k u_t).
$$
This enlarges the Fourier budget to at most
$4(1024+1+2)k=4108 k$. The full-transform fallback is unchanged.
All the estimates of the sampling lemma continue to apply because
they need only the lower bounds on $m_t$. In its notation the
nonnegative vectors $h$ of error bounds start at one, and at stage $t$
the increment satisfies
$$
 \sum_i\Delta h_i=H'-H\le (2^{-t}/32)H
                      \le 2^{-t}N/16 .
$$
For the first $T$ stages with $1\le T\le l$,
$B_t=64H/m_t\le128 N/(k u_{T-1})$. At each coordinate $i$ the
total absolute row weight of the removed columns of $V$ over *all*
stages is at most $3/2$. Therefore
$$
 \sum_{0\le t<T}\Delta h_i
      \le (3/2)(4/3)\max_{0\le t<T} B_t
      \le \frac{256N}{k u_{T-1}} .
$$
After stage $T-1$ the sum of all remaining increments over *all*
coordinates is at most $2^{-T}N/8$. Put
$A_i=1+h_i^{\rm final}$ on $S$, so
$|\widetilde z_i-z_i|\le A_i E$ for all admissible input data.
For $1\le T\le l$ we obtain
$$
 \#\left\{i\in S:A_i>2+\frac{257N}{k u_{T-1}}\right\}
             \le k\,2^{-T}.
 \tag{1}
$$
Indeed any such $i$ requires a remaining increment exceeding
$N/(k u_{T-1})$, and $u_{T-1}\le2$. At $T=l$ no coordinates can
exceed the threshold. The exceptional sets are determined by the
design, without using any signal or error values. In the fallback
take $A_i=2$. The bound in maximum norm follows directly from the
original floor $m_t\ge k/l$.

## 2. Moment and simultaneous quantile consequences

For a given $p$ let $P=\lceil p\rceil$ and choose
$$
 u_t=\frac1{P(1+t/P)^2}.
$$
Its sum over all $t\ge0$ is at most $1/P+1\le2$ by integral
comparison. If $i$ is a uniformly chosen element of $S$, (1)
says that the nonnegative gain $A_i$ is stochastically bounded above by
$$
 2+257(N/k)P(1+J/P)^2,\qquad
 \Pr(J=j)=2^{-j-1},\quad j=0,1,2,\ldots .
$$
Indeed the tail at each successive threshold is at most $2^{-T}$.
The elementary estimate $\|J\|_{2p}\le C_0p$ follows, for example,
from $\mathbb E[2^{J/2}]<2$ and
$\sup_{x\ge0}x^{2p}2^{-x/2}=(4p/(e\log2))^{2p}$.
Minkowski's inequality and $p\le P\le2p$ give the theorem.

If only one design for all quantiles is desired, a separate choice is
$$
 u_t=\frac{1}{2(t+1)(\log_2(t+2))^2}.
$$
The sum is at most two by integral comparison starting with $t=1$.
Now at most a fraction $2^{-T}$ of the coordinates have gain beyond
$2+514(N/k)\,T(\log_2(T+1))^2$. Both consequences are compatible
with a growing worst-coordinate lower bound. No random measurement
or statistical noise assumption enters either argument.

## 3. Different budgets for measurement and ambient errors

There is also a single design with different gains for the two
sources of error. Suppose $\|e\|_\infty\le E_1$ before the transform
and each sampled Fourier value has error at most $E_2$. Then for the
fixed $p$ above we can achieve
$$
 \left(\frac1k\sum_{i\in S}|\widetilde z_i-z_i|^p\right)^{1/p}
 \le C p\left(\frac Nk E_1+E_2\right),\qquad
 \|\widetilde z-z\|_\infty
 \le C l\left(\frac Nk E_1+E_2\right).
$$
In particular the measurement-only part of this estimate does not
contain the factor $N/k$. The selection is independent of $E_1,E_2$.

For the proof assume the full-transform fallback was not taken and set
$\tau=m_0/N\le1$. Start the error-majorant vector with $h_i=\tau$
instead of one. Use the common budget $E=\max(E_1/\tau,E_2)$ in
the invariant for the residual. The untouched coordinates retain
$h_i=\tau$ and $H=\sum h_i$ starts at $m_0$. Since the schedule is
nonincreasing and the majorants are nondecreasing,
$$
 \mathbb E b_i\le1+\tau+2H/m_t\le4H/m_t .
$$
This is exactly the input needed to select the rows. All subsequent
estimates for $H$ are multiplicative, so $H\le2m_0$. Thus the
quantile argument of §1 holds with $N$ in the gains replaced by
$m_0$ and the initial term $2$ replaced by $2\tau$. In particular
the bound for the $p$th moment is $C p (m_0/k)E$, and similarly
with $l$ for the maximum. Use $m_0\le1024k$ and
$(m_0/k)E\le (N/k)E_1+1024E_2$.
In the fallback direct inversion has error at most $E_1+E_2$.
