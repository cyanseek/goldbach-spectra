# Ratios and collisions among predecessors of Goldbach summands

For even $N$ let
$$
 A=\{x-1:1\le x<N,\ x\text{ and }N-x\text{ prime}\},\qquad M=|A|,\quad
 L=\log N,\quad P=\frac{N-1}{\varphi(N-1)}.
$$
For $a,b\ge1$ put $\operatorname{red}(a,b)=(a/g,b/g)$ where $g=(a,b)$. Let $\mathcal V$ be the set of $\operatorname{red}(a,b)$ for $a,b\in A$ with both reduced coordinates at most $\sqrt N$.

## 1. Statements

**Theorem 1.** For every sufficiently large even $N$ the following estimates hold.

* For $1\le r<s$ coprime,
  $$
    \#\{(a,b)\in A^2:sa=rb\}\ll \frac{N(\log L)^4}{L^4}.
    \tag{1}
  $$
* The number of ordered quadruples in $A^4$ with $ab=cd$ and $a\ne c,d$ is
  $$
    \ll \frac{N^2(\log L)^8}{L^7}.
    \tag{2}
  $$
  The same bound holds for $a^2+b^2=c^2+d^2$ with $(c,d)$ neither $(a,b)$ nor $(b,a)$.
* The small ratios satisfy
  $$
    |\mathcal V|\le(1+o(1))N/P^2 .
    \tag{3}
  $$

**Theorem 2.** Given $A_0>0$, outside $O_{A_0}(X/(\log X)^{A_0})$ even targets $N\in[X,2X]$,
$$
  M\gg N/L^2,\qquad
  \boxed{|\mathcal V|\asymp \frac{N}{P^2}} .
  \tag{4}
$$

The arithmetic factor in (4) allows the set of prime divisors of $N-1$ to vary. In particular $P\ll\log L$, so $|\mathcal V|\ge N/L$ for sufficiently large good targets, as required by the [visible small ratios](https://www.goldbach.tech/?lang=en&lemma=L-goldbach-alpoge-research-visible-small-ratios) question. The same targets meet the numerical thresholds of the [quotient line cap](https://www.goldbach.tech/?lang=en&lemma=L-goldbach-alpoge-research-quotient-line-cap), [off-diagonal product](https://www.goldbach.tech/?lang=en&lemma=L-goldbach-alpoge-research-off-diagonal-multiplicative) and [circle spectrum](https://www.goldbach.tech/?lang=en&lemma=L-goldbach-alpoge-research-predecessor-circle-spectrum) questions. In fact (1) is $o(M/L)$ there, and (2) is $o(M^2/L^2)$. The circle collision count including permutations is at most $(2+o(1))M^2$, so Cauchy–Schwarz gives at least $(1/2-o(1))M^2$ distinct sums of two squares. These last three deductions hold pointwise whenever $M\gg N/L^2$. The absolute bounds (1)–(3) do not supply that lower bound for every even $N$.

## 2. A uniform sieve estimate

Consider $k=4$ or 8 integer affine forms $l_i(t)=a_i t+b_i$ with nonzero slopes, distinct rational roots and coefficients of absolute value at most $N^{O(1)}$. We count $t$ in an interval of length $T$ with $N^{2/5}\le T\le 4N$, such that each $l_i(t)$ is a positive prime or twice a positive prime. Put $\nu(p)=\#\{t\bmod p\colon\prod_i l_i(t)=0\bmod p\}$. Use primes $2k<p\le z$, choosing
$$
 D=\lfloor T^{1/16}\rfloor,\qquad z=D^{1/(4k)}.
$$
Then the count is at most a constant times
$$
 \frac{T}{L^k}\prod_{2k<p\le z}
       \frac{1-\nu(p)/p}{(1-1/p)^k}+O_k(D^4).
 \tag{5}
$$
If some form vanishes identically at a sieving prime, there are at most two possible values of $t$ for that form. Otherwise all $\nu(p)\le k$. Discard the $O_k(D)$ possible points at which a prime or half of a form is a prime at most $D$, then majorize the other points by the Selberg square of [WindowSieve, Section 4](WindowSieve.md) restricted to these primes. The argument there applies verbatim to $g(p)=\nu(p)/p$ on primes with $\nu(p)>0$, omitting the others. In the notation of that argument, $G\ge\tfrac12\prod_{2k<p\le z}(1-g(p))^{-1}$ because the expected $\log d$ is at most $2k\log z\le(\log D)/2$. Formula (8) there gives the main term $T/G$, and the CRT progression errors cost at most $D^4$ since $|\lambda_d|\le1$ and $\nu([d,e])\le[d,e]\le D^2$ for the multiplicative extension. Finally $\prod_{p\le z}(1-1/p)^{-1}\ge\sum_{n\le z}1/n\gg L$. This proves (5).

Outside primes dividing the nonzero integer
$$
 \Delta=\prod_i a_i\prod_{i<j}(a_ib_j-a_jb_i)
$$
we have $\nu(p)=k$ and the local factor in (5) is at most 1. For any nonzero integer $m$ of size $N^{O(1)}$, the product $\prod_{p\mid m}(1-1/p)^{-1}\ll\log L$. Indeed use the elementary harmonic prime bound from [Contact, Section 4](Contact.md) up to $L$, and the fact that $m$ has $O(L)$ prime divisors above $L$. This gives the same estimate for $P$ and the following consequence of (5),
$$
 \#\{t\text{ as above}\}\ll T(\log L)^k/L^k .
 \tag{6}
$$

## 3. Two parameterizations

For the line in (1) write $a=rt,\ b=st$ with $1\le t\le N/s$. When $N/s<N^{2/5}$ the trivial count suffices. Otherwise the four forms
$$
 1+rt,\quad N-1-rt,\quad 1+st,\quad N-1-st
 \tag{7}
$$
have distinct rational roots, and (6) applies.

For (2), $ab=cd$ gives
$$
 a=rg,\quad c=sg,\quad d=rh,\quad b=sh
$$
where $g=(a,c)$ and $(r,s)=1$. The exclusions give $r\ne s,\ g\ne h$. Also $\max(r,s)\max(g,h)<N$. If $U=\max(r,s)\le\sqrt N$, fix $r,s$ and apply (6) with the four forms (7) separately to $g,h$ in $[1,N/U]$. There are at most $2U$ choices of the fixed pair with this maximum. The contribution is
$$
 \ll \sum_{U\le\sqrt N} U \left(\frac{N(\log L)^4}{U L^4}\right)^2
 \ll N^2(\log L)^8/L^7 .
$$
If $\max(r,s)>\sqrt N$ then $\max(g,h)<\sqrt N$. Fix $g,h$ instead and use the same bound on $r,s$, for which dropping coprimality only enlarges the count.

For circle collisions we may suppose $a>c$, hence $d>b$, at a cost of a factor of two. Write
$$
 a-c=gu,\quad d-b=gv,\quad d+b=hu,\quad a+c=hv
$$
with $(u,v)=1$. This follows from $(a-c)(a+c)=(d-b)(d+b)$ and the preceding parameterization. Here $h>g>0$ and $h\max(u,v)<2N$. Also $u=v$ would give a permutation. The four doubled entries are
$$
 2a=hv+gu,\quad 2c=hv-gu,\quad
 2d=hu+gv,\quad 2b=hu-gv .
 \tag{8}
$$

If $U=\max(u,v)\le\sqrt{2N}$, fix $u,v$ and let $g,h$ range up to $T=2N/U$. To count possibilities for $g$ at a given $h$, require each of the four expressions $z$ in (8) to have $2+z$ and $2N-2-z$ twice prime. The eight resulting roots as functions of $h$ are affine, with slopes in $\{\pm v/u,\pm u/v\}$. The four slopes are distinct since $u,v>0$ and $u\ne v$. The two roots with each slope have different intercepts. Thus at most $\binom82$ values of $h$ cause a repeated root. Their contribution is $O(T)$. On all other rows (6) gives a total $O(T^2(\log L)^8/L^8)$, which absorbs $O(T)$.

If $U>\sqrt{2N}$, fix $g,h$ instead with $h<\sqrt{2N}$. Vary $u$ at fixed $v$ up to $T=2N/h$. The slopes in $v$ are now $\pm h/g,\pm g/h$, distinct by $h>g$, and the same root argument applies. Summing over the fixed pairs as before gives (2) for the non-permutation circle collisions as well.

## 4. A sharper four-form average

To count small ratios we need more than the worst-case loss in (6). Put $n=N-1$, $\sigma=\mathfrak S(N)$ with $\mathfrak S$ as in [Contact, Section 2](Contact.md), and $T=\lfloor\sqrt N\rfloor$. Consider the set
$$
 \mathcal B=\{(a,b):1\le a,b\le T,\ a\ne b,\ (ab,n)=1\}.
$$
For $N^{2/5}\le G\le\sqrt N$, let $R(a,b)$ count the $g\in[G,2G]$ with $ga,gb\in A$. We claim
$$
 \sum_{(a,b)\in\mathcal B} R(a,b)^2 \ll
                 \frac{N G^2\sigma^4}{L^8}.
 \tag{9}
$$

Use (5) on (7) with slopes $a,b$. Define
$$
 D(a,b)=ab(a-b)(na+b)(nb+a),\qquad
 F(m)=\prod_{p\mid m}(1+C/p)
$$
for an absolute constant $C$ sufficiently large. Away from $p\mid D(a,b)$ the number of forbidden roots modulo $p>8$ is 4 except that it is 2 for $p\mid N$ and 3 for $p\mid n$. This follows by comparing the four roots $-1/a,n/a,-1/b,n/b$. In the first exceptional case the local factor in (5) is at most
$$
 \left(\frac{p-1}{p-2}\right)^2 (1+O(p^{-2})),
$$
and in the second at most $(1-1/p)^{-1}(1+O(p^{-2}))$. For primes of $D(a,b)$ the crude local factor $(1-1/p)^{-4}$ is at most $1+C/p$. Since $\sigma\ge1$ and the ordinary product in the singular series is a positive absolute constant, we have
$$
 R(a,b)\ll G L^{-4}\sigma^2 P F(D(a,b)).
 \tag{10}
$$

For the second moment of $F$ we use
$$
 \sum_{(a,b)\in\mathcal B} F(D(a,b))^2\ll N/P^2 .
 \tag{11}
$$
Expand $F(m)^2$ over squarefree $d\mid m$ with nonnegative coefficients bounded by $C_1^{\omega(d)}/d$. Here $\omega$ counts distinct prime factors. Since $0<|D(a,b)|\le N^{O(1)}$, the part $d>N^{1/10}$ costs at most $N^{-1/10+o(1)}$ per pair, by the elementary divisor bound or directly by $(1+C_1)^{\omega(|D|)}=N^{o(1)}$. For each prime, the zero set of $D(a,b)$ is contained in at most five lines and has at most $5p$ points, including when $p\mid n$. For squarefree $d\le N^{1/10}$, at most $5^{\omega(d)}d$ pairs of residues give zero.

In a fixed residue class modulo $d$, the number of $a\le T$ coprime to $n$ is
$$
 \le \frac{T}{dP}\prod_{p\mid d}(1-1/p)^{-1}+O(\tau(n))
 \ll \frac{T}{dP}\frac d{\varphi(d)} .
$$
Indeed remove the primes of $n$ away from $d$ by ordinary inclusion-exclusion, dropping restrictions at primes dividing $d$ for an upper bound. The error is absorbed because $P\ll\log L$ and $\tau(n)=N^{o(1)}$. This bounds the small-$d$ part of (11) by
$$
 \ll\frac N{P^2}\sum_{d\ {\rm squarefree}}
 \frac{(5C_1)^{\omega(d)}}{d^2}\left(\frac d{\varphi(d)}\right)^2
 \ll \frac N{P^2}
$$
by the convergent Euler product. This proves (11) and hence (9).

## 5. Producing many small ratios

Here we use the flexibility in the **position of the prime interval** in the binary mean theorem. Let $L_X=\log X$, and take
$$
 Y=\lfloor X L_X^{-C}\rfloor,\qquad G=\lceil4Y/\sqrt X\rceil .
$$
The constant $C$ is chosen below. For $g$ in $[G,2G]$ coprime to $n=N-1$, let $m_g$ count prime summands $x$ with $Y<x\le 2Y$ and $x\equiv1\bmod g$. We first show that on the good targets
$$
 \sum_{\substack{G\le g\le2G\\(g,n)=1}}m_g
 \gg \frac{Y\sigma}{L^2 P}.
 \tag{12}
$$

Apply Karin Halupczok, [Theorem 4 of the author's preprint, p. 9](https://arxiv.org/pdf/1212.4406#page=9), published as [Theorem 2.2, (2.4)](https://doi.org/10.5802/jtnb.839), with $a_2=1$, $X_2=Y$ and $Q_2=2G$. Cover $X/2\le k\le X$ by $O(X/Y)$ intervals of length $Y$ with left endpoint $X_1\asymp X$. For $N=2k$ let $w_g$ be the sum defining $m_g$ weighted by $\log x\log(N-x)$. The cited estimate on each such interval gives, for any fixed $J>0$,
$$
 \sum_k\sum_{\substack{G\le g\le2G\\ (g,2k-1)=1}}
 \left| w_g-\frac{Y\mathfrak S(2k)}{D_{2k}(g)}\right|
 \ll_J Y^2 L_X^{-J},
 \tag{13}
$$
where $D_N(g)=\#\{a\bmod g:(a(N-a),g)=1\}$ as in [Contact, Section 2](Contact.md). The singular series here follows from [p. 4, (1)–(2)](https://arxiv.org/pdf/1212.4406#page=4). The restriction on $g$ makes class 1 admissible. Changing an interval endpoint by one lattice point costs at most $O(G Y L_X^2)$ per target block, which is harmless.

Choose $J>A_0+4$, then $C>2B(J)+4$ for the exponent in the cited theorem. Indeed $Y\gg X_1^{2/3+1/12}$, $Y=X_2\le2X_1-Y$, and
$$
 2G\ll Y/\sqrt X\ll Y X_2^{-1/2} L_X^{-B(J)}.
$$
The gain here comes from putting the moving prime at distance $Y$ from zero. The sum over $g$ of absolute errors in (13) is at most $Y/L_X^2$ except at $O_J(X L_X^{2-J})$ targets. There are $G/P+O(\tau(n))\asymp G/P$ allowed $g$ by inclusion-exclusion, each with $D_N(g)\le 2G$. Since $\sigma\ge1$ and $P\ll\log L$, the main term dominates the error. Bounding the weights from above by $L^2$ proves (12).

Every counted summand gives $a=(x-1)/g\le\sqrt X/2\le T$ and $(a,n)=1$. In fact $N-x=n-(x-1)>n/2$ is a prime smaller than $n$, so it cannot divide $n$, and $(x-1,n)=1$. By Cauchy–Schwarz and (12),
$$
 \sum_{\mathcal B} R(a,b)\ \ge\ \sum_{(g,n)=1}(m_g^2-m_g)
 \gg \frac{Y^2\sigma^2}{G L^4 P}
 \gg \frac{N G\sigma^2}{L^4 P},
 \tag{14}
$$
where $G\le g\le2G$ is understood. The removed diagonal is negligible, for instance $\sum m_g\ll G\sqrt N$. Another Cauchy–Schwarz estimate using (9) and (14) gives
$$
 \#\{(a,b)\in\mathcal B:R(a,b)>0\}\gg N/P^2 .
$$

Reduction of ratios does not cost a logarithm. For a fixed positive integer $K$ the number of pairs in $\mathcal B$ with $(a,b)>K$ is
$$
 \ll \frac{N}{P^2 K}+o(N/P^2).
$$
Indeed sum over common divisors $d>K$ with $(d,n)=1$, using $(T/(dP)+O(\tau(n)))^2$ as a bound for $d\le N^{1/10}$ and $(T/d)^2$ above that cutoff. Thus a sufficiently large absolute $K$ leaves $\gg N/P^2$ pairs with $(a,b)\le K$. At most $K$ such pairs give any one reduced ratio. Also $\operatorname{red}(ga,gb)=\operatorname{red}(a,b)$. Hence these pairs give $\gg N/P^2$ distinct members of $\mathcal V$. Applying the same binary mean theorem at modulus one in a central interval, or [Contact, Section 2](Contact.md), gives the lower bound on $M$ outside the required exceptional set.

Finally, a predecessor $a=x-1$ which is not a unit modulo $n$ forces the prime $N-x=n-a$ to divide $n$. Thus there are at most $\omega(n)$ such predecessors. For each one the corresponding reduced coordinate is a divisor of $a$, and the other reduced coordinate is at most $T$, for a total of $N^{1/2+o(1)}$ exceptional ratios including both orientations. Remaining reduced coordinates are each units and there are $T/P+O(\tau(n))$ such integers up to $T$. This proves (3), and with the lower bound completes (4).

## 6. Checks and limits

[Predecessor.lean](Predecessor.lean) proves the line and rectangle reductions, the circle parameterization, finite slope separation, the second-moment support inequality and the bound on fibres under reduction at bounded gcd. [verify_predecessor.py](verify_predecessor.py) tests the finite identities directly. The sieve and the use of the binary mean theorem are paper arguments. There is no assertion that all even targets are good.

Original text released under the [Apache License 2.0](https://www.apache.org/licenses/LICENSE-2.0).
