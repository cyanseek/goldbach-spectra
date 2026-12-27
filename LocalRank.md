# How many odd character rows preserve the order of vanishing?

[Lean proof of the matrix theorem](LocalRank.lean) · [Exact checks](verify_rank.py) · [Scalar moments](Energy.md)

The order of vanishing of a Gram determinant can count reflected pairs of prime labels. Discarding character rows can introduce spurious zeros. The formula below measures this loss exactly, with a sharp sampling rule, a positive leading coefficient and a quantitative separation of the remaining singular values.

The motivating distinction between an order of vanishing and a positive leading coefficient comes from the [OpenAI arithmetic cohomology and BSD release, family 387](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15). The argument here uses finite Fourier analysis and linear algebra. It has no dependence on a BSD conjecture or on an identification of a Goldbach count with an arithmetic cohomology group.

## 1. The order before and after restriction

Let $N\ge6$ be even. Write $U_N=(\mathbb Z/N)^\times$, $H=U_N/\{\pm1\}$, $n=|H|=\varphi(N)/2$. Take a set $P\subset\{1,\ldots,N-1\}$ of $m$ distinct labels coprime to $N$. The case of interest takes the prime labels in $I=(3N/8,5N/8)$. A prime midpoint $N/2$ can be tested separately. Distinct prime summands of $N$ are both units, since any prime dividing one summand and $N$ divides the other.

Let $r$ count unordered pairs $\{x,N-x\}\subset P$. The full matrix has rows indexed by odd characters,

$$
 A_{\chi x}=n^{-1/2}\chi(x),\qquad V_A(t)=\det(tI_m+A^*A).
$$

The Gram entry is $[x=y]-[x+y=N]$ by odd orthogonality. Each single label contributes eigenvalue 1. Each pair contributes 0 and 2. Hence

$$
 V_A(t)=t^r(t+2)^r(t+1)^{m-2r}.
$$

We keep the original normalization throughout the restriction.

Choose any cyclic subgroup $B\le H$ of size $s$, put $Q=H/B$, and let $\theta$ be a character of $H$ whose restriction generates $\widehat B$. Fix an odd character $\chi_0$ of $U_N$. Both choices exist by character extension. In a finite abelian group, to extend a character from a subgroup by an element $g$, take the least $d>0$ with $g^d$ in the subgroup and choose any $d$-th root of the prescribed value at $g^d$. This gives a well-defined character on the enlarged subgroup. Iterate.

All odd characters occur once as $\chi_0\theta^k\psi$, $0\le k<s$, $\psi\in\widehat Q$, with quotient characters pulled back. Indeed the quotient by $\chi_0$ is even, restriction to $B$ determines $k$, and the remaining factor is trivial on $B$. Keep $h$ consecutive values of $k$ with all $\psi$ for each. An arbitrary first frequency can be absorbed into $\chi_0$, since $\theta^s$ factors through $Q$.

For $b\in Q$, let $m_b$ be the number of labels above $b$, and $a_b$ the number of distinct classes in $H$ among them. Thus $r=\sum_b(m_b-a_b)$. Write $A_h$ for the resulting matrix.

**Theorem 1.** For $0\le h\le s$,

$$
 \boxed{\operatorname{ord}_{t=0} V_{A_h}(t)
       =r+\sum_{b\in Q}\max(0,a_b-h).}
$$

Consequently the original order is preserved exactly when $h\ge\max_b a_b$. No other choice of $h$ whole frequency blocks can give a smaller order.

**Proof.** Write $[x]$ for a class in $H$ and $b(x)$ for its image in $Q$. In the block above $b$ let $z_{bj}$ be the distinct values of $\theta([x])$ and let $\pi_b(x)$ index the corresponding node. Equal values at two labels in the same block imply the quotient of their classes belongs to the kernel of $\theta|_B$, hence those classes coincide. We have

$$
 (A_h)_{(k,\psi),x}
 =\frac{\psi(b(x))}{\sqrt{|Q|}}\, z_{b(x),\pi_{b(x)}(x)}^{\,k}
   \frac{\chi_0(x)}{\sqrt{s}}.
$$

For each $k$, invert the unitary character table of $Q$. After a row permutation this leaves independent rectangular Vandermonde blocks with repeated nodes and nonzero column multipliers. The first $\min(h,a_b)$ rows and that many distinct nodes give a nonsingular minor. The rank is exactly $\min(h,a_b)$, which also bounds the rank for arbitrary $h$ frequencies. Summing the nullities gives the claimed order, since $\ker C^*C=\ker C$ and the Gram matrix is Hermitian. This also covers empty blocks and $h=0$. $\square$

The Lean theorem **LocalRank.detector** proves the displayed order for arbitrary invertible mixing matrices, arbitrary nonzero complex column factors and all surjective label maps onto distinct nodes. **LocalRank.optimal** proves the local extremality against arbitrary functions of those nodes. The character parametrization and the estimates below are mathematical arguments outside that formalization.

## 2. Leading term and quantitative stability

For each occupied node let $d_{bj}\in\{1,2\}$ be its multiplicity. Unitary changes among columns with the same node produce zero columns and one effective column $\sqrt{d_{bj}/s}\,(z_{bj}^k)_{0\le k<h}$, up to a unit scalar. If $h\ge\max_b a_b$, Cauchy–Binet now gives

$$
 [t^r]V_{A_h}
 =2^r s^{-\sum_b a_b}
 \prod_{b\in Q}
 \sum_{0\le k_1<\cdots< k_{a_b}<h}
   \left|\det(z_{bj}^{k_i})_{i,j=1}^{a_b}\right|^2.
$$

The empty determinant and the contribution of an empty block are 1. The term for consecutive powers is positive in each nonempty block.

With exactly one frequency block removed the formula simplifies to

$$
 [t^r]V_{A_{s-1}}=2^r\prod_b(1-a_b/s).
$$

Indeed, before multiplying by $\sqrt{d_{bj}}$ on the columns, the local Gram matrix is $I-u u^*$ with $|u_j|=s^{-1/2}$. Its determinant is $1-a_b/s$. The formula still holds when some block loses rank, as both sides then vanish. With any $t_0$ omitted frequencies the subtracted positive matrix has trace $t_0 a_b/s$, so the retained local Gram matrix is bounded below by $(1-t_0 a_b/s)I$ whenever that scalar is positive. Multiplying on both sides by the diagonal square roots of the multiplicities preserves this lower bound.

**A uniform application.** Suppose $N=\ell M$, $\ell$ an odd prime and $M>2$. Use the kernel $B$ of $H_N\to H_M$. Each signed kernel class has one representative congruent to $1\bmod M$. When $\ell\mid M$ these form a cyclic group of order $\ell$ by $1+Mu\mapsto u\bmod\ell$. Otherwise the Chinese remainder theorem gives a cyclic group of order $\ell-1$. Reduction is onto in both cases.

In the symmetric interval $I$, choose the sign of each occupied class above $b$ to give the same residue modulo $M$. Reflection about $N/2$ stays in $I$. The resulting distinct representatives are spaced by at least $M$, so

$$
 a_b\le \lceil\ell/4\rceil\le s/2.
$$

The last inequality follows from $\ell=3,5$ directly and $(\ell+3)/4\le(\ell-1)/2$ for $\ell\ge5$. Thus deleting one whole block preserves the order, and **every nonzero singular value is at least $1/\sqrt2$**. If the observed matrix has operator-norm error strictly below $1/(2\sqrt2)$, exactly $r$ of the $m$ singular values, padded with zeros on the column side, lie below $1/(2\sqrt2)$. This follows by applying the triangle inequality in the min–max characterization of singular values. It is conditional on already having the indicated labels and an error certificate.

There is also a positive bound in the full range of Theorem 1, including cases where the trace estimate gives nothing. For a nonempty local block with $a=a_b\le h$, put

$$
 \Delta_{s,a}=\prod_{j=1}^{a-1}2\sin\left(\frac{\pi\lceil j/2\rceil}{s}\right).
$$

The nodes are a subset of a rotated regular $s$-gon. For each node, its product of distances to all other nodes is at least $\Delta_{s,a}$, by taking the nearest available nodes on both sides first. For the first $a$ rows the inverse transpose of the square Vandermonde matrix consists of the coefficients of its Lagrange polynomials, arranged as columns. In degree $k$ a numerator coefficient is at most $\binom{a-1}{k}$ in absolute value, since the nodes have modulus one. The squared Frobenius norm of this inverse is at most $a\binom{2a-2}{a-1}/\Delta_{s,a}^2$. Restoring the column factors and the other rows, the smallest positive squared singular value in the block is at least

$$
 \frac{\Delta_{s,a}^2}{s a\binom{2a-2}{a-1}}.
$$

This bound can be small. Preservation of rank alone gives no uniform stability for aggressive restriction.

## 3. Two sharp failures

* For $N=38$ the unit primes in $I$ are $17,23$. The signed class of $3$ generates $H$ of order 9. Take $B=H$. There is no pair among these two labels. One row gives an extra zero, while two consecutive rows give none.
* For $N=122$ the six labels are $47,53,59,67,71,73$. Take $B=H$ generated by the signed class of $7$, of order 30. Six consecutive rows have rank six. The rows $k=0,2,4,6,8,10$ have rank five, since $73\equiv-7^2$ and $71\equiv-7^{17}$ modulo 122 give equal squared nodes. The other four squared nodes are distinct from each other and from that one.

Both examples omit a prime midpoint. They test exactly the unit-label determinant, and neither is an exception to Goldbach.

## 4. Moving a protected determinant to a primitive family

Write $R=\operatorname{rad}(N)$ and $T=NR$. The kernel of $U_T\to U_N$ is

$$
 K=\{1+Nb:b\bmod R\}\simeq \mathbb Z/R,
$$

by multiplication and $R\mid N$. For $t\bmod R$ prescribe the character $1+Nb\mapsto e^{2\pi i tb/R}$. Its extensions to $U_T$ form a coset of $\widehat U_N$ of size $\varphi(N)$. They all have conductor $T$ precisely for $(t,R)=1$. In fact the kernel of $U_T\to U_{T/p}$ for $p\mid R$ is generated by $1+N(R/p)$, and descent to any proper divisor implies descent to some $T/p$. Each coset contains equally many even and odd extensions because $N>2$ admits an odd character.

Fix one even extension $\tau$ with $(t,R)=1$. Replace each selected odd row $\chi$ by $\tau\cdot(\chi\bmod N)$ at modulus $T$. This multiplies the column for label $x$ by $\tau(x)$, of modulus one. All singular values and the whole determinant polynomial are unchanged, even after any restriction of the original rows. This argument transports the matrix invariant. A scalar energy at the lifted modulus would also require the opposite phase on each input weight to make the same assertion.

Averaging instead over **all** primitive characters of parity $\sigma$ at $T$, without correcting phases, gives an explicit loss. For any complex weights $c_x$ on $1\le x<N$ coprime to $N$ and zero elsewhere in this range,

$$
 \mathbb E_{\mathrm{prim},\sigma}\left|\sum_x c_x\chi(x)\right|^2
 =\sum_x|c_x|^2+
   \sigma\frac{\mu(R)}{\varphi(R)}\sum_x\overline{c_x}c_{N-x}.
$$

Inside each extension coset parity orthogonality keeps only the diagonal and the reflection. At a reflected pair the phase is $\sigma\exp(-2\pi i t x^{-1}/R)$ because $(N-x)/x=-(1-Nx^{-1})$ modulo $T$. Averaging over unit $t$ yields $\mu(R)/\varphi(R)$ by factoring the sum over the prime divisors of $R$, each giving $-1$ before normalization. This explains why a primitive lift of the determinant need not preserve the unmodified scalar signal.

## Reproduction

Run **python -B verify_rank.py** with Python 3.10 or newer. The script constructs character tables by extension, computes Gram determinants by a subset expansion, and reduces the coefficients modulo cyclotomic polynomials. It uses no floating point or external data. The test set covers 352 determinant polynomials, including 130 instances with an extra zero, the two boundary examples, 35 primitive extension cosets and 1,560 primitive parity Gram entries. These finite tests complement the general proof.
