# Approximating a product by exchanges of nearby primes

This lemma uses just a lower bound on the number of available primes on each side of a cutoff. It requires no estimates for correlations between primes. Equal sums of pairs give the smaller of two families of logarithmic increments. The choices in this proof are deterministic.

## Statement

Fix positive constants $c,K,A$, and fix $0<\eta<1/2$. Let $Y$ be sufficiently large in terms of these constants, put $\ell=\log Y$, and suppose

$$
Y^{1/2+\eta}\le W\le Y/2.
$$

Suppose each of the intervals $[Y-W,Y)$ and $(Y,Y+W]$ contains at least $cW/\ell$ primes. Let a forbidden set of at most $K\sqrt Y$ elements be given. Then there are disjoint sets of available primes

$$
B\subset[Y-W,Y),\qquad P\subset(Y,Y+W],\qquad
|B|=m,\quad |P|=2m,\quad m=O_{c,A}(\ell^5).
$$

There is a family of $m$-element subsets $T$ of $P$ whose values

$$
r(T)=\log\frac{\prod_{p\in T}p}{\prod_{q\in B}q}
$$

have minimum $b$ and maximum $b+S$ with

$$
0<b,\qquad S\ge(A+1)W/Y,\qquad b+S\le3mW/Y.
$$

Set $\Delta=\lceil\ell^3\rceil^2/Y^2$. For every $b\le t<b+S$ there is an attainable value in $(t,t+\Delta]$. For every $b<t\le b+S$ there is an attainable value in $[t-\Delta,t)$. Both endpoints themselves are attained. In particular every target in $[b,b+AW/Y]$ can be **strictly exceeded** with overshoot at most $\Delta$. For any fixed $\epsilon>0$ this error is at most $Y^{-2+\epsilon}$ once $Y$ is sufficiently large.

The baseline $b$ is fixed by the chosen sets before one specifies the target. It need not be zero. This distinction matters when arranging the other factors of a competitor to a record.

## Two changes of scale

Let $L_0=\lceil\ell^3\rceil$ and $L_j=2^jL_0$ for $0\le j\le J$ with $L_J\le W<2L_J$. Write $\alpha=\min(1,c/4)$ and $\gamma=\alpha^4/2304$.

During construction allow a further $O_{c,A}(\ell^5)$ primes to have been reserved for earlier choices. Since $(K\sqrt Y+O_{c,A}(\ell^5))\ell/W=o(1)$, at least $cW/(2\ell)$ primes remain on either side. For each scale $L=L_j$, split the upper interval into at most $\lceil W/L\rceil\le2W/L$ pieces of length at most $L$. One piece contains a set $E$ of available primes with $M=|E|\ge\alpha L/\ell$. This step can be repeated after each choice. Only the original density on the full interval is needed.

**One-prime exchange.** Choose the smallest and largest elements $x,w$ of $E$. The displacement $v=\log(w/x)$ satisfies

$$
\frac{\gamma}{\ell^4}\frac{L}{Y}\le
\frac{M-1}{2Y}\le v\le \frac{L}{Y}.
$$

Indeed $w-x\ge M-1$ and $(w-x)/w\le\log(w/x)\le(w-x)/x$.

**Two-prime exchange.** Take $h=\lfloor\alpha^2L/(12\ell^2)\rfloor$. Uniformly in the scales, $h\ge\alpha^2L/(24\ell^2)>0$ for large $Y$. Among the $M^2$ ordered pairs from $E$ there are at most $2L+1$ sums. A sum $s$ has at least

$$
\frac{M^2}{2L+1}\ge\frac{\alpha^2L}{3\ell^2}>2h+1
$$

ordered representations. Let $x$ be the smallest first coordinate of such a representation and put $w=s-x$. Symmetry makes $w$ the largest first coordinate. Discard the at most $h$ coordinates in $[x,x+h)$, the at most $h$ in $(w-h,w]$, and the possible midpoint $s/2$. A remaining representation, put in increasing order, gives

$$
 x+h\le y<z\le w-h,\qquad x+w=y+z.
$$

All four primes are distinct. Replacing $\{x,w\}$ by $\{y,z\}$ changes the logarithm by $v=\log(yz/(xw))$. The identity

$$
 yz-xw=(y-x)(z-x)
$$

puts the product difference between $h^2$ and $L^2$. Bounding the logarithm by the two relative differences now gives

$$
\frac{\gamma}{\ell^4}\left(\frac L Y\right)^2
\le \frac{h^2}{4Y^2}\le v\le\frac{L^2}{Y^2}.
$$

## Covering the interval of logarithms

Order the blocks by taking all two-prime exchanges at scales $L_0,\ldots,L_J$ followed by all one-prime exchanges at the same successive scales. In a block let $u=(L/Y)^2$ or $L/Y$, as appropriate. Each exchange has displacement in $[\gamma u/\ell^4,u]$. Reserve

$$
N=\left\lceil\frac{\max(4,2A+2)}{\gamma}\ell^4\right\rceil
$$

disjoint exchanges per block. Their total displacement in the block is at least $\max(4,2A+2)u$. The total number of upper primes used is $6N(J+1)=O_{c,A}(\ell^5)$, as allowed in the density argument.

The first upper bound $u$ is exactly $\Delta$. Moving to the next block multiplies $u$ by at most four. At the transition between the families this follows from

$$
\frac{L_0}{Y}\le\frac{L_J^2}{Y^2},
$$

since $W^2/(4Y)\ge Y^{2\eta}/4\ge L_0$ eventually. Thus each displacement $v_i$ is positive and at most $\Delta+\sum_{k<i}v_k$.

For clarity, start with attainable sum 0. Suppose the subset sums of the earlier displacements reach $s_0$, with 0 and $s_0$ attained, and every $0\le t<s_0$ can be strictly exceeded by at most $\Delta$. Adjoin a displacement $v\le s_0+\Delta$. If $t<s_0$, keep the previous choice. If $s_0\le t<v$, take $v$ alone. If $t\ge \max(s_0,v)$ and $t<s_0+v$, apply the previous property to $t-v$ and add $v$. This proves the upper approximation including the left endpoint. Complementing the selected displacements gives the lower approximation. The last block alone has total displacement at least $(2A+2)L_J/Y\ge (A+1)W/Y$.

For each exchange start with the smaller product and optionally switch to the larger. Their union always has $m=3N(J+1)$ primes. Take any $m$ distinct available primes from the lower interval for the denominator. This is possible since $m=O_{c,A}(\ell^5)$ and the available count is at least $cW/(2\ell)$. The smaller-product choices give $b$, and all switches together give $b+S$. Every ratio is greater than one and its logarithm is at most

$$
m\log\frac{Y+W}{Y-W}\le 3mW/Y,
$$

using $W/Y\le1/2$. The claim follows.

## Scope

The proof concerns products of distinct available primes. To preserve distinctness in a later construction, all previously committed upper factors must be forbidden, and all selected lower factors must be available for removal. An independent argument must still compare the arithmetic function on the two integers. The mesh alone does not make either integer a record.

## A shorter starting interval

One may replace $Y^{1/2+\eta}\le W$ by $C\sqrt Y\log Y\le W$ for a sufficiently large fixed $C=C(c,K)$. Take
$L_0=\lceil24\ell^2/\alpha^2\rceil$, retain $\Delta=L_0^2/Y^2$, and require $C>\max(4K/c,10/\alpha)$. Then $K\sqrt Y<cW/(4\ell)$ and the extra reserved points eventually cost at most another $cW/(4\ell)$. Also $L_0\le W^2/(4Y)$, and $\alpha^2L/(12\ell^2)\ge2$ at every scale, so the floor and the strict representation bound above remain valid. This version has $\Delta=O_c(\log^4 Y/Y^2)$.

## Finite verification

[PrimeSwitch.lean](PrimeSwitch.lean) proves the finite equal-sum construction under the explicit condition $(2L+1)(2h+1)<M^2$, the logarithmic bounds, the overlap condition, the block extension rule, and the strict subset-sum approximation in both directions. The proof of how to allocate disjoint prime sets from a density bound and the asymptotic choices of parameters are given above on paper. The Lean file uses arbitrary distinct integers in the boxes, so it applies to the available primes without a primality oracle.

Follow the [build instructions](README.md#reproduce) to check all 16 principal declarations in [Audit.lean](Audit.lean). The [higher-order version](CubeSwitch.md) gives any fixed inverse power of precision.
