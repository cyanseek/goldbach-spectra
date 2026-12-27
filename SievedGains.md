# Fourier error quantiles along the actual sieved progressions

The [worst-case obstruction](SparseObstruction.md) uses a support
containing translates of every sufficiently short pattern. A support
obtained by trial division and folded by sign and inversion need not
be such a set. This note counts error gains over the integers that
actually survive the sieve, including repeated occurrences in a
common coordinate and all stages at which a coordinate is needed.

Use the notation and assumptions of [LogPeriod](LogPeriod.md).
Let $\mathcal A$ be the candidates in $3\le n<Z$. Write $A=|\mathcal A|$.
At a dyadic stage $m$, let $S_m$ be the padded set of projected
coordinates and $k_m=|S_m|$. Use the same selection of Fourier
indices for both parities and every moment at that stage. As before,
a gain is an upper bound on the ratio between the maximum output
error at one coordinate and the larger of the input bounds for
spatial and Fourier errors, in the unnormalized Fourier convention.

**Theorem.** At each stage one may take at most $4108 k_m$ indices
per parity and moment, retaining the worst-coordinate estimate used in
[LogPeriod, §5](LogPeriod.md#5-error-propagation-and-a-stopping-rule).
For positive integers $T$, all but at most $C2^{-T/2}A$ candidates
have the following simultaneous property. At every stage through
their orbit's assigned order, all the projected coordinates in that
orbit have gain at most
$$
  2+514\,\frac{N}{k_m}\,T(\log_2(T+1))^2.                   \tag{1}
$$
The exceptional sets depend only on the design. There is no
probabilistic assumption on the candidate labels, measurement
errors or arithmetic tails. The same assertion holds with the
exceptional count expressed as $O(2^{-T/2})$ times the number of
candidate primes through $X$, even after restricting the count to
those primes. This last statement counts a subset after the fact
and does not use prime labels to choose the measurements.

In particular $k_1\asymp A\asymp X/x$ and $N/k_1\asymp x/K$.
More generally, for each fixed $1\le p<\infty$ an alternative design
gives an $O(p)$ bound for the normalized $p$th mean over candidates
of the maximum, across their stages and orbit coordinates, of the
gain times $k_m/N$.

## 1. Occupancy and pair count

The sieve upper bound gives $A\ll X/x$. Conversely, by the central
binomial coefficient estimate
$$
  4^v/(2v+1)\le\binom{2v}{v}\le(2v)^{\pi(2v)}
$$
we have $\pi(X)\gg X/\log X$. Indeed for each prime the terms
in the factorial-valuation difference at powers of that prime are
either zero or one, so its prime-power contribution to the binomial
coefficient is at most $2v$. Apply this with $v=\lfloor X/2\rfloor$.
After removing the primes at most $D_0=\lfloor Z^{1/8}\rfloor$, we
retain $\gg X/x$ candidate primes through $X$. Thus $A\asymp X/x$.

For any nonempty orbit put $w_{\mathcal O}=\sum_{a\in\mathcal O}r_a$.
The pair estimate [LogPeriod, (9)](LogPeriod.md#counting-pairs-in-a-common-progression)
implies
$$
 \sum_{\mathcal O} w_{\mathcal O}^2
 \le 4\sum_a r_a^2
 =4A+8\sum_{\ell\le4K} C_\ell
 \ll A+KZ/x^2\ll A .                                     \tag{2}
$$
By Cauchy–Schwarz the number of nonempty orbits is therefore
$\gg A$. Different orbits have disjoint projected coordinates,
so $k_1\gg A$. The upper bound and the stage sum both follow from
[LogPeriod, (11)](LogPeriod.md#3-choosing-the-moment-orders-from-the-actual-gaps),
$$
 \sum_{m\ {\rm dyadic}\le M}m k_m\ll A.                    \tag{3}
$$

## 2. Passing from coordinates to candidates and then to all stages

Use the simultaneous quantile construction of §3 below at each stage. With upper bounds $G_{m,i}$ for the gains, (1)
fails at at most $k_m2^{-T}$ coordinates of $S_m$.
Each such coordinate belongs to at most one active orbit. By (2)
the total number of candidates in these orbits is at most
$$
 \sqrt{k_m2^{-T}\sum_{\mathcal O}w_{\mathcal O}^2}
 \ll 2^{-T/2}\sqrt{k_m A}.
$$
Summing over stages incurs an absolute constant since (3) gives
$$
 \sum_{m\ {\rm dyadic}\le M}\sqrt{k_m}
 \le\left(\sum_m m k_m\right)^{1/2}
        \left(\sum_m 1/m\right)^{1/2}
 \ll\sqrt A.                                               \tag{4}
$$
No extra union over moments or parities is required. Their gain
majorants are identical. This proves (1), including the assertion
for candidate primes since they number $\gg A$.

For the $p$th mean, use the construction for the $2p$th mean at
each stage instead. Write $b_{m,i}=G_{m,i}k_m/N$ and let $B(n)$ be
the largest $b_{m,i}$ over all the relevant stages and projected
coordinates of the orbit of $n$. At each stage $m$,
$\sum_{i\in S_m} b_{m,i}^{2p}\le k_m(C_0p)^{2p}$. Summing the
$p$th powers over all candidates gives
$$
 \begin{aligned}
 \sum_{n\in\mathcal A} B(n)^p
 &\le\sum_m\sum_{\mathcal O\ {\rm active}}
          w_{\mathcal O}\max_{i\in\mathcal O_{\rm proj}} b_{m,i}^p\\
 &\le\sum_m
     \left(\sum_{\mathcal O} w_{\mathcal O}^2\right)^{1/2}
     \left(\sum_{i\in S_m} b_{m,i}^{2p}\right)^{1/2}
 \ll A(C_0p)^p .
 \end{aligned}
$$
This proves the second assertion. The gains here concern the Fourier
inversion step. Further multiplication by the localization
polynomials and successive removal of digits are controlled separately
in [LogPeriod](LogPeriod.md). Neither assertion proves or assumes
a uniform $O(N/k_m)$ worst-coordinate bound for these arithmetic masks.

## 3. Quantile estimates for one support

For completeness these are the changes to the construction in
[SparseFourier](SparseFourier.md). Write $k$ for a single support
size and $l=1+\lfloor\log_2 k\rfloor$. Choose a positive nonincreasing
sequence $u_t$ with sum at most two and use the least power of two at
least $\max(512k2^{-t}, k/l, k u_t)$ as the kernel length $m_t$ at
elimination step $0\le t<l$. Increasing lengths preserves every lower
bound used there. The total number of coefficients is at most
$4(1024+1+2)k=4108k$. In the full-transform fallback all gains are
at most two, so suppose all lengths are at most $N$.

Use the error majorants $h_i$ and their sum $H$ from
[SparseFourier, §4](SparseFourier.md#4-updating-the-linear-decoder-and-the-error-bounds).
The majorants start at one, are nondecreasing, and at each step satisfy
$$
 \sum_i\Delta h_i=\Delta H\le(2^{-t}/32)H\le 2^{-t}N/16.
$$
At one coordinate, the cumulative absolute row weight of removed
columns in that argument is at most $3/2$. For $t<T\le l$, its
multiplier in the increment is bounded by
$(4/3)\cdot64H/m_t\le(4/3)\cdot128N/(k u_{T-1})$.
Thus through the first $T$ steps the increase is at most
$256N/(k u_{T-1})$ at each coordinate. All later increases have
total at most $2^{-T}N/8$ summed over every coordinate. Taking
$G_i=1+h_i^{\rm final}$, this implies
$$
 \#\{i\in S:G_i>2+257N/(k u_{T-1})\}\le k 2^{-T}.
$$
Indeed an exceptional coordinate needs a further increase exceeding
$N/(k u_{T-1})$ and $u_{T-1}\le2$. For $T\ge l$ the same conclusion
holds since there are no steps after the first $l$.

Taking $u_t=1/(2(t+1)(\log_2(t+2))^2)$ gives (1). Its sum is at
most two by integral comparison. For a mean of order $2p$, take
$P=\lceil 2p\rceil$ and $u_t=P/(P+t)^2$, again of sum at most two.
At a uniform point of $S$, $G_i$ is then stochastically bounded by
$$
 2+257(N/k)P(1+J/P)^2,\qquad \Pr(J=j)=2^{-j-1},\quad j\ge0.
$$
This follows by comparing tails at the successive thresholds above.
Since $\mathbb E\,2^{J/2}<2$ and
$\sup_{v\ge0}v^{4p}2^{-v/2}=(8p/(e\log2))^{4p}$, one has
$\|J\|_{4p}\ll p$. Thus $\|G_i\|_{2p}\ll pN/k$ as used in §2.
The floor $m_t\ge k/l$ maintains the original maximum-norm bound
for both choices.
