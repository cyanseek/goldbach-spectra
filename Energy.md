# Two odd character moments for the same fixed sum

[Lean proof of the finite identity](OddPair.lean) · [Exact tests](verify_energy.py) · [Determinant version](LocalRank.md)

Let $N\ge6$ be even and $I=(3N/8,5N/8)$. The positive and negative reflection energies on this window can both be obtained from **odd** Dirichlet characters. The two families use moduli $N$ and $2N$, with the same test function and the same integral from the trivial zeros. This removes the diagonal without introducing a principal character. A further restriction of each family preserves its energy. For powers of two, one quarter of the original odd family, all of full conductor, recovers the original full zero moment with a single explicit scalar correction.

The starting formulas are due to Jiamin Li and Jianya Liu, [*Equations in primes and parity violation in physics*, pp. 4–6, equations (2.1), (2.2), (2.5)–(2.7)](https://mrc.sdu.edu.cn/__local/8/3B/CE/92471062DAEC380907F376E5E53_8D394CB9_8075A.pdf#page=4). They use the odd and even families at modulus $N$ for the two arithmetic energies. The changes of modulus, block restrictions and corrections below are derived here. All zero sums are over the entire open critical strip with multiplicity. The explicit formula needs no GRH. No assertion about a hard truncation or the removal of central zeros follows.

## 1. The two sectors

Let $a_x$ be arbitrary real weights on $1\le x<N$ coprime to $N$, extended by zero elsewhere. Write

$$
 P_\chi=\sum_x a_x\chi(x),\qquad D=\sum_x a_x^2,\qquad
 G=\sum_x a_x a_{N-x}.
$$

At modulus $2N$ take the two sectors

$$
 F_\sigma=\{\chi\mid\chi(-1)=-1,\ \chi(1+N)=-\sigma\},\qquad \sigma=\pm1.
$$

The element $1+N$ generates the order-two kernel of reduction to modulus $N$. It is distinct from $-1$. The two signs can be prescribed independently by extension of characters from the four-element subgroup they generate. Consequently $|F_\sigma|=\varphi(2N)/4=\varphi(N)/2$. The sector $F_-$ is the pullback of all odd characters modulo $N$. The sector $F_+$ has maximal conductor at the prime 2. Its conductor need not contain the entire odd part of $N$.

**Theorem 1.** With uniform averages,

$$
 \mathbb E_{F_\sigma}\overline{\chi(x)}\chi(y)
 =[x=y]+\sigma[x+y=N],\qquad
 \mathbb E_{F_\sigma}|P_\chi|^2=D+\sigma G.
$$

Here $x,y$ are the unit labels in the stated range. To see this, each sector is a translate of the even characters modulo $N$. Their average keeps $x\equiv\pm y\bmod N$. For $1\le x,y<N$ this means $x=y$ or $x+y=N$, disjoint cases since $N/2$ is a nonunit. In the second case $x$ is odd, so

$$
 (N-x)x^{-1}\equiv -(1+N)\pmod{2N}.
$$

The ratio of character values is therefore $\sigma$. Summing gives the energy formula.

For any common real constant $t$, if $a_1=a_{N-1}=0$ then $\mathbb E_{F_\sigma}P_\chi=0$ by the kernel with $x=1$. In particular

$$
 \boxed{2G=\mathbb E_{F_+}|-P_\chi-t|^2-
                   \mathbb E_{F_-}|-P_\chi-t|^2.}
$$

This is exact for each $N$. The two diagonal terms are equal, including $t^2$. The condition at $N-1$ matters, as adjoining the same constant is equivalent to adding a label at 1, whose reflection is $N-1$.

In Lean put $N=2m$. **OddPair.kernel** and **OddPair.energy** prove the signed kernel and the unnormalized energy difference by expanding $\chi(-(1+N))-\chi(1+N)$. **OddPair.lower_size** and **Quarter.sector_size** justify the two denominators. **OddPair.interior** proves the common-constant formula for an arbitrary finite interior support. It uses [Quarter.lean](Quarter.lean) and [DoubledGoldbach.lean](DoubledGoldbach.lean). The remaining character and analytic arguments in this note are outside these formal theorems.

## 2. Exact compression on the central window

Take $M=N/q>2$ for an integer $q\mid N$. Fix any $\chi_0\in F_\sigma$ and retain just its translate of all even characters modulo $M$,

$$
 B=\{\chi_0\psi\mid\psi\bmod M,\ \psi(-1)=1\}.
$$

This has $\varphi(M)/2$ members. The retained fraction is $\varphi(M)/\varphi(N)$. For unit labels $x,y\in I$ the new kernel is

$$
 \overline{\chi_0(x)}\chi_0(y)\,[x\equiv y\ \text{or}\ -y\bmod M].
$$

If $q\le4$, both $|x-y|$ and $|x+y-N|$ are strictly less than $N/4\le M$. Thus the kernel of Theorem 1 holds **unchanged** and $\mathbb E_B|P_\chi|^2=D+\sigma G$ for all such weights. For $M$ odd, a nonzero multiple of $M$ among these even differences has magnitude at least $2M$, so $q\le8$ also suffices. In that case $2\mid q$ and the same blocks can be described at modulus $2M$.

| Divisor $q$ | Number of blocks in each sector, assuming $M>2$ |
|---|---|
| 2 | 2 if $4\mid N$, otherwise 1 |
| 3 | 3 if $9\mid N$, otherwise 2 |
| 4 | 4 if $8\mid N$, otherwise 2 |

Only divisors of $N$ are used. For $q=5$ the conclusion may fail. At $N=130$ the prime labels $53,79\in I$ differ by $26=M$. In the lower block induced from the odd characters of modulus 26, their character values agree. Assigning weight 1 to each gives moment 4 in that block and 2 in the full lower sector.

The first moment on a block is also explicit,

$$
 b_B=\mathbb E_B P_\chi
   =\sum_{x\in I,\ x\equiv\pm1\bmod M} a_x\chi_0(x).
$$

Some blocks retain a nonzero first moment. The formula with a common constant becomes $\mathbb E_B|-P_\chi-t|^2=D+\sigma G+t^2+2t\Re b_B$. For $q=3$, $M\ge8$, there are no such labels since $I=(9M/8,15M/8)$. Thus a third or half of each sector suffices without any correction for $t$ in this case.

## 3. The original smooth test and true primes

Let $w$ be real, smooth, symmetric about $1/2$, supported on $[3/8,5/8]$, with $0\le w\le1$. Endpoints have value zero. Put $v_x=N^{-1/2}\Lambda(x)w(x/N)$. For each character here, let $\chi^*$ be its primitive inducer. The normalized explicit formula of Li and Liu gives

$$
 Z_\chi=\frac1{\sqrt N}\sum_{\rho\ \text{of }L(s,\chi^*)}
       \int_1^\infty w(t/N)t^{\rho-1}\,dt
   =-\sum_{x\in I}v_x\chi^*(x)-\tau,\qquad
 \tau=\frac1{\sqrt N}\int_1^\infty\frac{w(t/N)}{t^2-1}\,dt.
$$

In particular $0\le\tau\le2N^{-3/2}$ by bounding $(t^2-1)^{-1}\le4/(3t^2)$ on the support. The scale in this formula is $N$ even for a character at modulus $2N$.

Take $a_x=v_x$ on the unit labels and zero elsewhere. Adding $\sum_{x\in I,\ (x,N)>1}v_x\chi^*(x)$ to $Z_\chi$ gives exactly $-P_\chi-\tau$. This supplies the full von Mangoldt reflection $G$ from Theorem 1. For a pure prime version define

$$
 E_N=\{N/2\}\cup\{h\in I:h=u^k,\ u,k\in\mathbb Z,\ u\ge2,\ k\ge2\},\qquad
 Y_\chi=Z_\chi+\sum_{h\in E_N} v_h\chi^*(h).
$$

The set uses all perfect powers and the midpoint. Other composite labels have zero von Mangoldt weight. Any prime in $I$ dividing $N$ must equal $N/2$, since the integer $N/p$ lies strictly between $8/5$ and $8/3$. Hence $Y_\chi=-P_{\chi,\mathbb P}-\tau$ with $a_x=v_x$ only at unit primes. No knowledge of reflected prime pairs enters this correction. It uses at most $1+\sqrt{N}+(\log_2 N)N^{1/3}$ labels, by counting squares and then bounding each higher exponent separately.

For either pair of allowed blocks, one of each sign, the ordered unit-prime weight satisfies

$$
 \boxed{2G_{\mathbb P}=\mathbb E_{B_+}|Y_\chi+\tau|^2-
                         \mathbb E_{B_-}|Y_\chi+\tau|^2.}
$$

For the full sectors or for $q=3,\ M\ge8$, the two added $\tau$ terms may be dropped. A prime midpoint can be restored by adding its one ordered contribution $v_{N/2}^2$. For positive test weights a positive difference supplies a pair, but the identity alone gives no positive lower bound. At $N=20$ the interval contains $9+11$ and no prime pair, illustrating why keeping proper powers can give a positive signal with no prime representation in that window.

One can also avoid the explicit label correction if the smooth test may depend on $N$. Choose $0\le\eta\le1$ smooth with support in $(-1/2,1/2)$ and $\eta(0)=1$. Use $w_N(u)=w(u)\prod_{h\in E_N}(1-\eta(Nu-h))$. It gives exactly the desired samples and one common integral for both sectors. The explicit formula (2.2) permits nonsymmetric tests. Symmetrizing by deleting reflected labels as well preserves the pair weight, although it can change the separate diagonal terms. The rapidly varying factors may have derivatives of size $O_j(N^j)$, so this construction gives no fixed-test low-height estimate.

## 4. One primitive quarter at a dyadic modulus

Now take $N=2^a$ with $a\ge4$ and view $F_-$ at modulus $N$. Put $M=N/4$, $g=1+M$. Then $g^2\equiv1+N/2\bmod N$ since $N\mid M^2$. The element $g$ has order four and generates the kernel of reduction to $M$. The odd characters with $\chi(g)=i$ form exactly one block $B_i$ of Section 2. They have $\chi(1+N/2)=-1$, so none descend to $N/2$. As every proper divisor of $N$ divides $N/2$, **all $\varphi(N)/8$ of them are primitive**.

There is no missing Euler term in the lower sector. Every odd character of a dyadic modulus has even conductor and its primitive inducer vanishes on even integers. On odd integers the two characters agree. Only $N/2-1$ and $N/2+1$ in $I$ are congruent to $\pm1\bmod M$. Oddness and the value at $g^2$ give, in that order,

$$
 \chi(N/2-1)=\chi(-(1+N/2))=+1,\qquad
 \chi(N/2+1)=-1.
$$

Thus $b=v_{N/2-1}-v_{N/2+1}$ is the real first moment of $P_\chi$ on $B_i$. With $C_A=\mathbb E_A|Z_\chi|^2$ and the full unit von Mangoldt weights,

$$
 \boxed{\mathbb E_{B_i}|P_\chi|^2=D-G,\qquad
 C_{B_i}=C_{F_-}+2\tau b=D-G+\tau^2+2\tau b.}
$$

In particular $|2\tau b|\le4\log N/N^2$ since $0\le v_x\le\log N/\sqrt N$. A condition $C_{F_-}\le D-c$ is equivalent to $C_{B_i}\le D-c+2\tau b$, with the **plus** sign on the right. Conjugating characters sends $B_i$ to $B_{-i}$ and preserves both norms because the test is real. The two blocks have identical first moments, so averaging these conjugate blocks does not remove the correction. At $N=16$ the adjacent labels are 7 and 9, at $N=32$ they are 15 and 17. Even the sign of $b$ can change for symmetric weights positive at these labels.

In the upper sector the same modulus $M$ yields blocks whose values at $1+N/2$ are $\pm i$, since $(1+N/2)^2\equiv1+N\bmod 2N$. The two adjacent labels now have equal character values by positive reflection. Their contribution to $b_B$ is purely imaginary for real weights. Therefore $C_{B_+}=D+G+\tau^2$ for every such upper block and

$$
 2G=C_{B_+}-C_{B_i}+2\tau b.
$$

The dyadic lower bound $N\ge16$ matters. At $N=8$, $M=2$ and $g=3$ has order two. Even for $8\mid N$, the value $i$ at $1+N/4$ need not be available. For example at $N=24$ the square of 7 is 1 modulo 24. The block compression of Section 2 still holds at 24.

## 5. Recovering a full unmodified zero moment for general $N$

A single block also determines the *original* full-sector moment after an explicitly computable boundary correction. This formulation keeps the original test, uses no zeros from the discarded characters and does not assume that all characters are primitive.

Let $L=2N$, $A$ be either a block of Section 2 or its full sector (take $M=N$ in the latter case), and write

$$
 H_A(x,y)=\mathbb E_A\overline{\chi^*(x)}\chi^*(y).
$$

Set $c_1=\tau$ and $c_x=v_x$ on $I$. Let $S$ be the unit labels in $I$, and let $E$ consist of 1 and the nonunit prime powers in $I$, including exponent one. Each prime dividing $N$ contributes at most one power since the ratio of endpoints is $5/3<2$. Then

$$
 C_{F_\sigma}=C_B+
 \sum_{\substack{x,y\in S\cup E\\x\in E\ \mathrm{or}\ y\in E}}
 c_xc_y\big(H_{F_\sigma}(x,y)-H_B(x,y)\big).
$$

Indeed on $S\times S$ the two kernels are identical by Section 2. All other possible terms in the expanded absolute square are included in the displayed sum. There are at most $1+\omega(N)$ exceptional labels. A boundary label can interact with many ordinary labels.

**Computing a boundary kernel.** Delete from $L$ and $M$ all prime-power factors supported on primes dividing $xy$, obtaining $L'$ and $M'$. Retain the characters of $A$ trivial on the kernel of reduction $U_L\to U_{L'}$, obtaining $A'$. If it is empty, $H_A(x,y)=0$. Otherwise choose any member of $A'$ and let $\lambda$ be its descent to $U_{L'}$. Then

$$
 H_A(x,y)=\frac{|A'|}{|A|}\,
 \overline{\lambda(x)}\lambda(y)\,
 [x\equiv y\ \mathrm{or}\ -y\bmod M'].
$$

The indicator counts a union only once, including $M'=1,2$. For the proof, a character outside $A'$ has a nontrivial local factor at a prime dividing $xy$ and its primitive inducer vanishes at one of the two labels. On $A'$ the labels are units after descent. Ratios of two members are even characters modulo $M$ trivial at every deleted factor, hence are exactly the pullbacks of even characters of $M'$. Conversely all such ratios preserve membership in $A'$. This proves the formula by even orthogonality and gives $|A'|=\varphi(M')/2$ for $M'>2$, or 1 otherwise, whenever $A'$ is nonempty.

## 6. Verification and scope

Run **python -B verify_energy.py** beside [verify_rank.py](verify_rank.py) with Python 3.10 or newer. The code builds the character tables independently of the formulas under test and evaluates exact sums of roots of unity modulo cyclotomic polynomials. Across all even $N$ from 6 through 128 it checks 688 blocks, 40,568 central kernel entries, 12,382 boundary entries and eight dyadic sign cases. The negative examples use $N=8,24,130$. The tests concern finite identities and use synthetic integer weights in place of logarithms. They do not certify any numerical zero sum.

The analytic input is the cited smooth explicit formula. Nothing here establishes a uniform positive gap, the positivity of each central prime-pair count, or a bound for omitted zeros.
