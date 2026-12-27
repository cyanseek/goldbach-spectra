# Recovering an exact Goldbach count from one low set of Dirichlet zeros

For each even $N\ge4$, let $R(N)$ count ordered prime pairs with sum $N$. Use **all** Dirichlet characters modulo $Q=2N$ and put

$$
M=\lceil\log_2 Q\rceil,\qquad r=M+6,\qquad T=24r .
$$

**Finite-height theorem.** The construction below gives a real number $B_T(N)$ with

$$
|B_T(N)-R(N)|\le25/64.
$$

Only nontrivial zeros $\rho$ with $|\Im\rho|\le T$ of the inducing primitive functions enter the formula. Retain their actual real parts and multiplicities, including any central zero. Besides these zeros one needs the characters, the primes dividing $2N$, one primality bit at $N/2$, and explicit integrals and finite sums. No GRH hypothesis is needed. All prime powers are removed by a fixed linear map before the final quadratic form.

Thus $B_T(N)>1/2$ is equivalent to a representation of this particular $N$. We have no uniform lower bound of this kind. The formula still uses $\varphi(2N)$ characters. No computational speedup over a sieve is claimed.

## 1. Positive translations with a compact support budget

In [Artin holomorphy and positive interpolation, Lemma 6.7](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Artin-holomorphy-and-positive-interpolation-December-25-2026/paper.pdf) a symmetric random translation by $\pm u$ introduces the factor $\cosh(uz)$ in a bilateral Laplace transform. The paper chooses $u$ to kill prescribed frequencies. For our application we choose dyadic steps $u=d/2^j$, $j=1,2,\ldots$, where $d=1/(6r)$. One such series of independent signs is uniform on $[-d,d]$. Equivalently,

$$
\prod_{j\ge1}\cosh(dz/2^j)=\frac{\sinh(dz)}{dz}.
$$

Take $r$ independent copies. Their sum has absolute value at most $1/6$, deterministically. Write $L=\log N$, $a=1/2$, $b=L+1/6$, and let $W$ be the convolution of $\mathbf 1_{[a,b]}$ with their law. Then

$$
0\le W\le1,\qquad \mathrm{supp}\,W\subset[1/3,L+1/3],\qquad W|_{[2/3,L]}=1.
$$

For integers $n\ge2$ put $w(n)=W(\log n)$. The inequalities $e^{2/3}<2$ and $e^{1/3}<3/2$ give the plateau $w(n)=1$ for $2\le n\le N$ and the strict cutoff $w(n)=0$ for $2n\ge3N$. This is a varying, finitely smooth window. Its positive averaging factors damp a whole tail at once. No support-changing interpolation theorem is invoked.

The factor $1/x$ in the next transform removes the logarithm of the integer in the prime sum. Define

$$
H(s)=\frac{e^{bs}-e^{as}}s\left(\frac{\sinh(ds)}{ds}\right)^r,\qquad
F(s)=\int_0^\infty W(x)e^{sx}\,\frac{dx}{x}
    =\int_0^\infty H(s-u)\,du.
$$

Use the removable values at zero. The last equality follows from $1/x=\int_0^\infty e^{-ux}du$ on the support. For $0\le\sigma\le1$ and $t\ne0$ we have

$$
|F(\sigma+it)|\le\frac{9N^\sigma}{|t|}\left(\frac{6r}{|t|}\right)^r. \tag{1}
$$

Indeed, for $z=\sigma-u+it$, the numerator difference is bounded by $2\max(e^{a\Re z},e^{b\Re z})$ and $|\sinh(dz)|^r\le e^{rd|\Re z|}$. Their product is at most $2\exp((L+1/3)\sigma-u/3)$, by the support endpoints. Bound all denominators using $|z|\ge|t|$, integrate in $u$ and use $6e^{1/3}<9$.

## 2. One truncated transform per character

Let $\chi$ have primitive inducer $\psi$ of conductor $q\mid Q$. Define $m=2$ for $q=1$, $m=0$ for a nontrivial even $\psi$, and $m=1$ for an odd $\psi$. Form

$$
\begin{aligned}
X_\chi={}&\mathbf1_{q=1}F(1)-\sum_{|\Im\rho|\le T} F(\rho)
 -\int_0^\infty \frac{W(x)e^{-mx}}{x(1-e^{-2x})}\,dx\\
&-\sum_{p\mid Q}\sum_{j\ge1}\frac{\psi(p)^j}{j}\,W(j\log p).
\end{aligned} \tag{2}
$$

Here $p$ runs over prime divisors only. The last sum is finite by support. It restores the missing Euler factors in passing from $\psi$ to $\chi$. The integral adds the contributions of all trivial zeros with their minus sign. In particular, counting $0$ as a trivial zero of the Riemann zeta function would give an incorrect formula.

With the full nontrivial zero sum this expression equals

$$
A_\chi=\sum_{n\ge2}\frac{\Lambda(n)}{\log n}w(n)\chi(n).
$$

For completeness, integrate $-(L'/L)(s,\psi)F(s)$ on $\Re s=2$, with measure $ds/(2\pi i)$. Mellin inversion gives the primitive sum. Shifting left crosses the pole of $\zeta$ when $q=1$, the nontrivial zeros, and the trivial zeros $-m-2j$, $j\ge0$. Their geometric series gives the integral in (2). The shift is justified by the following bounds. For any fixed strip the transform decays as $O_{N,\mathrm{strip}}((1+|t|)^{-r-1})$, by the calculation of (1). On $\Re s=-u$, $u\ge1$, the same proof and the direct integral for $|t|\le1$ give $O_N(e^{-u/3}(1+|t|)^{-r-1})$. At positive half-integer $u$, the functional equation, the digamma reflection formula and absolute convergence on $\Re s=1+u$ give $L'/L=O(\log(q(2+u+|t|)))$ on that left line. Fix this line first and send the horizontal edges to infinity. The unit-height count below allows heights at distance $\gg1/\log(q(2+|t|))$ from all nearby nontrivial ordinates. Subtract the Hadamard logarithmic derivatives at $s$ and $2+it$ on these edges. The nearby terms cost $O(\log^2(q(2+|t|)))$ and the far terms are summable by inverse squared distance, with strip-dependent constants. Now send the left line to $-\infty$. This derivation needs the classical functional equation and order-one factorization for primitive Dirichlet completions, also recalled in [the same paper, §2.1](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Artin-holomorphy-and-positive-interpolation-December-25-2026/paper.pdf).

## 3. An explicit tail bound

For every integer $v\ge2$, the number of nontrivial zeros with $v\le|\Im\rho|<v+1$ is at most

$$
4\{\log Q+\log(v+2)+9\}. \tag{3}
$$

Here is a direct proof, including the zeta case. Let $\Xi_\psi$ be the completed function with its poles cleared by $s(s-1)$ when $q=1$. At $s=2+it$,

$$
\Re\frac{\Xi_\psi'}{\Xi_\psi}(s)
=\sum_{\rho=\beta+i\gamma}\frac{2-\beta}{(2-\beta)^2+(t-\gamma)^2}.
$$

The real constant in the Hadamard logarithmic derivative is zero. Evaluate away from zeros on the critical line, where the functional equation makes the real part zero, and pair $\rho$ with $1-\bar\rho$ there. The real-part sum converges absolutely. At $t=\pm(v+1/2)$ each zero in the corresponding unit interval contributes at least $1/4$. The conductor contributes at most $\tfrac12\log Q$, the pole-clearing factors at most $3/2$, and $|L'/L|\le\sum_{n\ge2}(\log n)/n^2<2$ by integral comparison. For $z=(2+\mathfrak a+it)/2$ with parity $\mathfrak a=0,1$, take $J=\lceil |z|\rceil\le v+2$. The real part of the digamma series

$$
-\gamma_{\rm E}+\sum_{j\ge0}\left(\frac1{j+1}-\frac1{j+z}\right)
$$

is at most $1+\log J+1$. Bound the first $J$ terms by the harmonic sum and the tail by $|z-1|\sum_{j\ge J}(j+1)^{-2}\le1$. The digamma enters with factor $1/2$. Combining both signs of $t$ gives (3).

We allow $1\le k\le M$ for an independent check in §6. Put $U=kT$, $D=\log Q+\log(U+2)+9$. For $v\ge U$, the braces in (3) are at most $Dv/U$, by $\log(v/U)\le v/U-1$. We have $D\le2r+1$ since $\log Q\le M$ and $\log(24M(M+6)+2)\le M+4$ for $M\ge3$ (check $M=3$ and differentiate). Equations (1) and (3) give

$$
\begin{aligned}
\sum_{|\Im\rho|>U}|F(\rho/k)|
&\le\frac{36NkD}{U}\,4^{-r}\sum_{v=U}^\infty(U/v)^r\\
&\le36NkD\,4^{-r}\left(\frac1U+\frac1{r-1}\right)
\le90Nk\,4^{-r}. \tag{4}
\end{aligned}
$$

For the last inequality use $r\ge9$, $U\ge24r$ and $(2r+1)(1/(24r)+1/(r-1))\le5/2$. In particular $|X_\chi-A_\chi|\le90N4^{-r}$, uniformly in $\chi$.

## 4. Remove prime powers without higher zeros

Put $U_N=\{n\ge2:(n,2N)=1,\ 2n<3N\}$. Define the restricted character transform and its normalized adjoint by

$$
(Vf)_\chi=\sum_{n\in U_N} f_n\chi(n),\qquad
(IX)_n=\frac{1}{\varphi(Q)}\sum_{\chi\bmod Q}X_\chi\overline{\chi(n)}.
$$

Distinct indices of $U_N$ are distinct residues. Thus $IV=1$, and $V$ is an isometry from ordinary Euclidean norm to root mean square over the characters. Its adjoint $I$ is a contraction. Write $a_n=w(n)\Lambda(n)/\log n$ on $U_N$, so $Va=A$.

Define $P_1=1$. For $k\ge2$ put

$$
(P_k f)_m=w(m)\sum_{\substack{n\in U_N\\ n^k=m}} f_n,\qquad
C=\sum_{k=1}^M\frac{\mu(k)}k P_k.
$$

These operators only require integer powers and known weights. Every $P_k$ is a contraction because $n\mapsto n^k$ is injective and $0\le w\le1$. All corrections read the *original* input $f$. Reapplying them to already corrected coordinates would change the map.

For $m=p^j\in U_N$ we have $j\le M$. Every genuine root $n\ge2$ of $m=n^k$, $k\ge2$, belongs to $U_N$ and is at most $N$, so $w(n)=1$. Thus

$$
(Ca)_{p^j}=\frac{w(p^j)}j \sum_{k\mid j}\mu(k)
=\mathbf1_{j=1}\,w(p^j).
$$

For $m$ that is not a prime power each term is zero. This explains the asymmetric window in $P_1$ and $P_k$. In particular, $S=VCa$ is the transform of true primes alone. Our input from the zeros is $S_T=VCIX$. The important point is that $VCI$ is linear and independent of which sampled integers are prime. The final statistic stays quadratic in the raw data.

For the root mean square norm over $\chi$, (4) now implies

$$
\|S_T-S\|_{\rm rms}\le\left(\sum_{k=1}^M 1/k\right)90N4^{-r}
\le90MN4^{-r}\le \frac{1}{16\sqrt N}.
$$

The last inequality follows on squaring from $N\le2^M$ and $M^2\le4\cdot2^M$ for $M\ge3$, by induction. The weaker operator bound $M$ is sufficient and is the one formalized.

## 5. Count and round

For a vector $Y$ let

$$
B(Y)=\mathbf1_{\mathbb P}(N/2)+
\frac1{\varphi(Q)}\sum_{\chi\bmod Q}\Re\chi(N-1)\,|Y_\chi|^2.
$$

Set $B_T(N)=B(S_T)$. On odd $p$ we have $(N-1)p\equiv N-p\pmod{2N}$. Orthogonality in $B(S)$ selects precisely the pairs with sum congruent to $N$ modulo $2N$. The support gives a sum strictly below $3N$, hence exactly $N$, and the plateau gives weight one. For a prime pair $p+q=N$, a nonunit endpoint must divide the other prime and hence equal it. The midpoint bit restores precisely that pair. Therefore $B(S)=R(N)$.

More generally, $\|Y-S\|_{\rm rms}^2\le1/(64N)$ gives $|B(Y)-R(N)|\le25/64$. Indeed $\|S\|_{\rm rms}^2\le2N$ by Parseval. For $d=|Y_\chi-S_\chi|$,

$$
8N\left| |Y_\chi|^2-|S_\chi|^2\right|
\le8N d^2+16N d|S_\chi|\le72N^2d^2+|S_\chi|^2 .
$$

Average and divide by $8N$. In particular (4) leaves room for numerical error. A verified root mean square error of at most $1/(16\sqrt N)$ **after** the correction can be added to the stated analytic bound and still preserve rounding.

The finite proof is in [DoubledGoldbach.lean](DoubledGoldbach.lean) and [PowerFilter.lean](PowerFilter.lean). The theorem `DoubledGoldbach.count_of_raw_tail` takes the support, plateau and raw error bound as hypotheses. It verifies the character identities, the power cancellation for the actual von Mangoldt function, the operator estimate, constants and the threshold equivalence. The analytic construction and the zero estimate (1)–(4) are mathematical arguments outside Lean.

## 6. Reproducible interval check

[certify.py](certify.py) computes (2) in complex ball arithmetic. [certificates.json](certificates.json) records the enclosures and counts by primitive character. Each row also uses a second formula to check the power filter. In this second calculation only, replace $\chi$ by $\chi^k$, replace $W(x)$ by $W(kx)$ and $F(s)$ by $F(s/k)$, and take height $kT$. In particular, the pole term becomes $F(1/k)$ and the trivial-zero integral uses $e^{-mx/k}/(1-e^{-2x/k})$ against $W(x)\,dx/x$. Multiply this channel by $\mu(k)/k$ and sum. At $p^j$ the coefficient is again $w(p^j)\sum_{k\mid j}\mu(k)/j$. Skip channels with $\mu(k)=0$ or $2\cdot3^k\ge3N$, since $3$ is the least possible unit greater than $1$. This second method uses higher ordinates. The first method takes no input from them.

| $N$ | $T$ | Zero terms used at height $T$ | Enclosure using only height $T$ | Ordered count |
|---:|---:|---:|---:|---:|
| 4 | 216 | 1,082 | $1\pm0.00552$ | 1 |
| 6 | 240 | 1,190 | $1\pm0.00207$ | 1 |
| 8 | 240 | 2,888 | $2\pm0.0133$ | 2 |
| 10 | 264 | 3,122 | $3\pm0.00356$ | 3 |
| 12 | 264 | 3,140 | $2\pm0.00389$ | 2 |

The sum of the third column is 11,422. With additional powered channels the total is 14,766. These are evaluation counts by modulus, primitive character and channel. A primitive zero can occur in several evaluations. Both calculations use (4) to enlarge the balls before extracting a unique integer. The ordinary prime-pair enumeration runs last as a cross-check.

### Checking completeness of the root list

The script uses [python-flint](https://python-flint.readthedocs.io/en/stable/dirichlet.html) with 88-bit working precision and one thread. SciPy only proposes brackets. Each proposed ordinate $t_0$ is enclosed in the exact dyadic interval $[t_0-2^{-33},t_0+2^{-33}]$. Both endpoints are checked by Hardy-function signs. The intervals are disjoint and strictly inside the cutoff. A separate count by the argument principle includes *all* zeros, even ones off the line or of even multiplicity.

In detail, use the pole-cleared completion on $[-1,2]\times[-U,U]$. Reflection across the critical line conjugates values up to a constant of modulus one. Its total change of argument is twice that along the right half of the boundary from $1/2-iU$ to $1/2+iU$. With $\alpha_\pm$ the continued arguments of $L(1/2\pm iU,\psi)$, the number of zeros is

$$
2\mathbf1_{q=1}+
\frac{U\log(q/\pi)+2\Im\log\Gamma((1/2+\mathfrak a+iU)/2)
+\alpha_+-\alpha_-}{\pi}.
$$

On $\Re s=2$, $|L(s)-1|\le\zeta(2)-1<1$, so use the principal argument there. Continue along each horizontal by subdivision. Each accepted image lies strictly inside a rotated open half-plane, as checked on the whole subinterval, so the principal argument of the endpoint ratio gives the increment. The pole-clearing factor $s(s-1)$ contributes $2\pi$ on this half-boundary in the zeta case. Require the resulting ball to contain exactly one integer and that integer to equal the number of disjoint sign-change intervals. If the lists disagree the script does not certify a count. This finite check does not imply a global assertion about zeros.

For $F((1/2+it_0)/k)$ use [validated integration](https://python-flint.readthedocs.io/en/latest/acb.html) in the Laplace parameter up to 108. The remaining integral is bounded by $2N\cdot3e^{-36}$ since $x\ge1/3$ and $\int_{\mathrm{supp}\,W}e^x\,dx<2N$. Moving from the midpoint to the true ordinate costs at most $2N\cdot2^{-33}/k$ by differentiation. For the pole and trivial-zero terms integrate the polynomial pieces of the uniform convolutions directly. The enclosures depend on the numerical library's ball arithmetic and the analytic proof here. They are separate from the Lean finite identities.

### Commands

Tested with CPython 3.13.5. In a clean virtual environment run

```sh
python -m pip install python-flint==0.9.0 numpy==2.1.3 scipy==1.15.3
python -B certify.py
```

The program uses no external root tables, no network requests and no credentials. It regenerates `certificates.json` in its own directory. With the repository's pinned Lean environment run

```sh
lake build PowerFilter
lake env lean -DwarningAsError=true Audit.lean
```

For the antecedent parity method see [Jiamin Li and Jianya Liu, §2](https://mrc.sdu.edu.cn/__local/8/3B/CE/92471062DAEC380907F376E5E53_8D394CB9_8075A.pdf). Their fixed central weight and parity average differ from this doubled-modulus construction. No assertion about their original fixed cutoff follows from the count above.
