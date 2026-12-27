# Sub-quarter bounds for the number of sparsely totient integers

Let $F(x)$ be the number of $n\le x$ for which every larger positive integer has larger Euler totient. The following are upper bounds on the exponent $\beta$ in

$$
 \log F(x)\le(\log x)^{\beta+o(1)} .
$$

| Prime distribution input | $\beta$ | Consequence for $\log F(x)$ |
|---|---:|---:|
| Baker, Harman and Pintz | $168/685$ | $O((\log x)^{0.246})$ |
| Runbo Li, Theorem 2, lower count at $0.520$ | $128/525$ | $O((\log x)^{0.244})$ |
| Classical RH via von Koch's bound | $38/161$ | $O((\log x)^{0.237})$ |

The first bound uses no RH, no recent short-interval preprint and no conjecture about the frequency of balanced semiprimes. The two refinements are stated with their precise external inputs so that each can be evaluated separately. Our proof is analytic. The [finite exchange and support count](VCExchange.lean) and a [finite common-denominator lemma](Harmonic.md) are proved in Lean. The estimates for Weyl sums and their applications are on paper.

## Why reversing the order matters

Suppose that disjoint prime sets $A,B$ have $\prod A<\prod B$ but $\prod_{p\in A}(p-1)>\prod_{p\in B}(p-1)$. A record cannot contain every prime in $A$ while avoiding every prime in $B$. Replacing those factors increases the integer and lowers its totient. This works even with repeated prime factors.

The main analytic step finds such a reversal in *every* large enough subset of a short window. Thus the traces of record supports have bounded Vapnik–Chervonenkis dimension there. The Sauer–Shelah inequality converts this into a bound on their number. To find the reversal one tests the simultaneous near-integrality of a family of logarithmic phases. Strong concentration would force a single rational approximation to work for many different harmonics. This gives a contradiction after restricting to shorter windows.

## Inputs and the bound

Let $P(y)=\prod_{p\le y}p$, $y=\max\{j:jP(j)\le n\}$, and $Y=y+1$. Our displacement hypothesis at exponent $\theta$ is that, after deleting a bounded number of primes, the sum of $|p-Y|$ over the symmetric difference between the prime supports of $P(y)$ and $n$ is at most $Y^{\theta+o(1)}$, uniformly over records.

1. For $\theta=21/40$ this is [Theorem 2, equation (1)](PrimeCap.md) with $t=1$, deleting at most the largest prime factor. This uses the positive lower count of [Baker, Harman and Pintz, p. 562](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf#page=31).
2. More generally, suppose the intervals $[Y-h,Y)$ and $(Y,Y+h]$ with $h=32Y^{\theta+\delta}$ contain $\gg_\delta h/\log Y$ primes for every sufficiently small fixed $\delta>0$. For $1/2\le\theta<21/40$, rerun that proof with $H=Y^{\theta+\delta}(\log Y)^4$. The [finite-difference construction](CubeSwitch.md) applies at each fixed exponent above $1/2$. For $t=1$ its mesh satisfies $Y\Delta\ll (\log Y)^{10}/Y=o((H/Y)^2)$ since $2(\theta+\delta)>1$. This is the comparison in equation (3) of that proof. The remaining estimates use $h/Y=o(1)$, $h\ll H$ and the same comparison, so total displacement after one deletion is $O_\delta(H)$. Taking $\delta$ arbitrarily small gives the hypothesis at $\theta$.
3. For $\theta=13/25$ use [R. Li, Theorem 2, p. 2](https://arxiv.org/pdf/2308.04458#page=2), with the lower bound at $0.520$ and its positive slack $\delta$. For the left interval take $x=Y$, and for the right take $x=Y+h$. Both prescribed shorter intervals fit, losing at most an endpoint. The claim that an interval contains *some* prime would not suffice. For $\theta=1/2$, the classical RH estimate $\sum_{p\le x}\log p=x+O(\sqrt{x}\log^2 x)$, for instance [Schoenfeld, Theorem 10](https://www.ams.org/journals/mcom/1976-30-134/S0025-5718-1976-0457374-X/), gives the required lower counts by subtraction. The [public statement on RH](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/) is separate from the present project's proof audit.

The exponents now follow by substituting these values of $\theta$ in

$$
 \beta(\theta)=\min\left\{\frac{76\theta}{161},
 \max\left(\frac{2+6\theta}{21},\frac{64\theta}{137}\right)\right\}.
$$

The first term comes from [localization by descent](VCDescent.md), the second from [short differences](VCShift.md). The proofs use the [basic fourth-degree argument](VCExchange.md) and [Baker, Chen and Shparlinski, Lemma 5.5](https://arxiv.org/pdf/2108.10439#page=23). An intermediate version with fixed window sizes is [here](VCScale.md). The [lower bound](RecordLowerPairs.md) is much smaller. No matching global order of growth is claimed.

## Checks

The scripts [verify_exchange.py](verify_exchange.py), [verify_scale.py](verify_scale.py), [verify_descent.py](verify_descent.py) and [verify_shift.py](verify_shift.py) use integer and rational arithmetic. They audit finite inequalities and parameter margins. They do not test the truth of an asymptotic statement on a finite range.
