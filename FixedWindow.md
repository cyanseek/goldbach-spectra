# Hard height cutoffs for the original smooth Goldbach window

Let $N\ge N_0=625001627654$ be even and $L=\log N$. Use exactly the [fixed window of the project](https://www.goldbach.tech/?lang=en&lemma=L-goldbach-alpoge-li-liu-fixed-smooth-height-cutoff-gap),

$$
\phi(u)=S(16(u-3/8))S(16(5/8-u)),\qquad
S(x)=\frac{g(x)}{g(x)+g(1-x)},\qquad
g(x)=\begin{cases}e^{-1/x}&x>0,\\0&x\le0.\end{cases}
$$

Write $\Phi(s)=\int_0^\infty \phi(u)u^{s-1}\,du$, $v(a)=\Lambda(a)\phi(a/N)$, and use a star for $(a,N)=1$, $1\le a\le N$. Set

$$
D=N^{-1}\sum_a^*v(a)^2,\qquad
G=N^{-1}\sum_a^*v(a)v(N-a).
$$

Write $G_{\mathbb P}$ for the part of $G$ where both arguments are primes. Put $E^-=(2/\varphi(N))\sum_{\chi\bmod N,\ \chi(-1)=-1}$. Every sum over zeros uses multiplicities and the primitive inducer of $\chi$. In the open strip, the zeros of an imprimitive character agree with those of its inducer, including their orders, since all deleted Euler factors are nonzero there.

## Two different statements

**1. Critical-line noncentral moment.** Let $C_*(T)$ be $E^-$ applied to the squared modulus of the sum of $N^{i\gamma}\Phi(1/2+i\gamma)$ over zeros on the critical line with $0<|\gamma|\le T$. Put

$$
j_0=\lceil2\log L\rceil+9,\qquad T_0=40j_0^2 .
$$

For every odd character, the sum of the absolute values of the omitted terms is at most $1/(2048L)$. In particular,

$$
\boxed{C_*(T_0)\le D-\frac{17}{128}
\quad\Longrightarrow\quad C_*(\infty)\le D-\frac18.} \tag{1}
$$

This is the conclusion of the [noncentral-gap problem](https://www.goldbach.tech/?lang=en&lemma=L-goldbach-alpoge-li-liu-fixed-smooth-noncentral-gap). The implication itself requires no GRH since both sides concern critical-line zeros only. Its low moment premise remains open. One cannot discard central or off-line zeros when passing to primes.

For comparison, the project's [height-cutoff-gap problem](https://www.goldbach.tech/?lang=en&lemma=L-goldbach-alpoge-li-liu-fixed-smooth-height-cutoff-gap) asks for $5/32$ at height $L^4$. Its large-height tail estimates already exist in [HighZeroTail](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/663d184205df58a9f1aff6488284cbc95fce721b/lean/Conjectures/Goldbach/AlpogeLiLiuFixedSmoothHighZeroTail.lean) and [PointwiseHighTail](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/663d184205df58a9f1aff6488284cbc95fce721b/lean/Conjectures/Goldbach/AlpogeLiLiuFixedSmoothPointwiseHighTail.lean). Here an all-orders estimate gives $T_0=O((\log\log N)^2)$ and $T_0\le L^4$. At $N_0$ the height is 10240. The two low-moment conditions involve different sums, so comparing just their numerical gaps gives no logical ordering.

**2. Full strip and the prime-pair signal.** Define

$$
Z_\chi(T)=\sum_{\substack{0<\Re\rho<1\\|\Im\rho|\le T}}
       N^{\rho-1/2}\Phi(\rho),\qquad C(T)=E^-|Z_\chi(T)|^2,
\qquad T_1=40(\lceil L\rceil+4)^2.
$$

Include every central and real zero in the strip, with its actual real part. No GRH is assumed. Then

$$
\boxed{\begin{aligned}
G_{\mathbb P}&>D-C(T_1)-10^{-5} &&(N\ge N_0),\\
G_{\mathbb P}&>D-C(T_1)-\frac{L}{4\sqrt N} &&(N\ge4\cdot10^{18}).
\end{aligned}} \tag{2}
$$

Thus either lower bound on $D-C(T_1)$ given by the corresponding loss suffices for a true prime pair. Both use the exact $D$. There is no proof here that these lower bounds hold for all the indicated $N$.

The motivation is to suppress unwanted frequencies under a support constraint, as in the positive translations in [Artin holomorphy and positive interpolation, Lemma 6.7](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Artin-holomorphy-and-positive-interpolation-December-25-2026/paper.pdf). The [variable-window construction](FiniteHeight.md) can use translations directly. The fixed profile here rules out that modification. We instead vary the order of integration by parts in a single profile. No zero-location claim from that preprint is used.

## A uniform Mellin bound

For all integers $j\ge1$,

$$
\sup_{x\in\mathbb R}|S^{(j)}(x)|\le 27\cdot 4^j(j!)^2 . \tag{3}
$$

Indeed, for $0<x\le1/4$ use the complex disk $|z-x|\le x/3$. On it
$\Re(1/z)\ge3/(4x)$ by inversion of the disk, and $\Re(1/(1-z))\le3/2$.
Thus $w=\exp(-1/z+1/(1-z))$ has $|w|\le e^{3/2-3/(4x)}<1/4$ and $|w/(1+w)|\le 6e^{-3/(4x)}$. Cauchy's estimate gives
$6j!(3/x)^j e^{-3/(4x)}\le6\cdot4^j(j!)^2$, by $y^je^{-y}\le j!$ for $y\ge0$. Use $S(1-x)=1-S(x)$ for $3/4\le x<1$.

For $1/4\le x\le3/4$ use radius $1/20$. The absolute imaginary part of $1/z-1/(1-z)$ is at most

$$
\frac1{20}\left(\frac1{(x-1/20)^2}+
                 \frac1{(1-x-1/20)^2}\right)
\le \frac{25+100/49}{20}<\frac{\pi}2 ,
$$

by convexity in $x$. Hence $|1/(1+\exp(1/z-1/(1-z)))|\le1$. The resulting $j!20^j$ satisfies (3) since $\max_j 5^j/j!=625/24<27$. The smooth real extension is constant outside the transition interval, including flat endpoints.

The two transition intervals of $\phi$ have total length $1/8$. On each, the other factor is identically one. Integrating by parts $j$ times gives, for $s=\beta+it$ with $0\le\beta\le1$ and $t\ne0$,

$$
\begin{aligned}
|\Phi(s)|
&=\left|\frac{\int \phi^{(j)}(u)u^{s+j-1}du}{s(s+1)\cdots(s+j-1)}\right|\\
&\le \frac{27}{8}(5/8)^{j-1}(64/|t|)^j(j!)^2
\le 6(40/|t|)^j(j!)^2 . \tag{4}
\end{aligned}
$$

## Summing the hard tail

Use the unit-interval count proved in [FiniteHeight.md, §3](FiniteHeight.md) with $Q=N$. For $v\ge2$ an integer, the number of primitive zeros with $v\le|\gamma|<v+1$ is at most $4(L+\log(v+2)+9)$. It follows by taking real parts of the completed logarithmic derivative at $2\pm i(v+1/2)$. Its proof is uniform in the conductor dividing $N$ and includes multiplicities.

Let $j\ge16$ be an integer, $h=40j^2$ and $A=L+\log(h+2)+9$. For $v\ge h$, $L+\log(v+2)+9\le Av/h$. Thus for any subset of the strip zeros,

$$
\sum_{|\gamma|>h}|\Phi(\beta+i\gamma)|
\le 24A\,\frac{(j!)^2}{j^{2j}}\sum_{v=h}^\infty(h/v)^{j-1}
\le 24A\,\frac{(j!)^2}{j^{2j}}\left(1+\frac h{j-2}\right).
$$

The trapezoidal lower bound for the integral of the concave function $\log x$ from 1 to $j$ gives
$\log(j!)-\frac12\log j\le j\log j-j+1$. Since $1+h/(j-2)\le47j$, the last expression is bounded above by

$$
B_j=10000 A j^2 e^{-2j} . \tag{5}
$$

This proves absolute convergence. For zeros on the critical line the phase has modulus one. For arbitrary strip zeros one can always multiply (5) by $\sqrt N$.

Since $L\ge27$, $\log L\le L/8+2$ by the tangent bound at 8. Both $j_0$ and $j_1=\lceil L\rceil+4$ lie between 16 and $1.2L$, so $h+2\le64L^2$ and $A\le2L$. Also $j_0\le L$. It follows that

$$
B_{j_0}\le20000 e^{-18}/L<1/(2048L),\qquad
\sqrt N B_{j_1}\le 28800 e^{-8}L^3/N^{3/2}<12L^3/N^{3/2}. \tag{6}
$$

For (1), $D\le L^2$ since $\Lambda(n)\le\log n$. With the low-gap hypothesis the root mean square of the low sum is at most $L$. The triangle inequality in this norm increases the moment by at most $2L/(2048L)+(2048L)^{-2}<1/128$. This proves (1).

## Relating the full sum to primes

We give the argument, including the conductor correction, so that the remaining margin in (2) can be checked. The odd-character orthogonality and primitive explicit formula used here are [Li and Liu, equations (2.1), (2.2), (2.5)](https://mrc.sdu.edu.cn/__local/8/3B/CE/92471062DAEC380907F376E5E53_8D394CB9_8075A.pdf#page=4). Put

$$
P_\chi=N^{-1/2}\sum_a^*v(a)\chi(a),\qquad
\delta_\chi=N^{-1/2}\!\!\!\sum_{p\mid N,\ p\nmid d_\chi}\sum_{k\ge1}v(p^k)\chi^*(p^k),
\qquad \tau=N^{-1/2}\int_1^\infty\frac{\phi(t/N)}{t^2-1}\,dt ,
$$

where $p$ runs over primes and $\chi^*$ has conductor $d_\chi$. Then
$E^-|P_\chi|^2=D-G$, $E^-P_\chi=0$ and $Z_\chi(\infty)=-P_\chi-\delta_\chi-\tau$.
The support contains at most one nonzero power of each $p$ since the endpoint ratio is below two. Hence $|\delta_\chi|\le L/\sqrt N$. Also $0\le\tau\le2N^{-3/2}$ by the support and $1/(t^2-1)\le4/(3t^2)$ there. Consequently $\sqrt{C(\infty)}\le 2L$. Equation (6) bounds the root mean square of the discarded terms by $\eta=12L^3/N^{3/2}\le L$. Thus

$$
|C(T_1)-C(\infty)|\le4L\eta+\eta^2\le 60L^4/N^{3/2}
<10^{-5}L/\sqrt N, \tag{7}
$$

using $60\cdot27^3 e^{-27}<10^{-5}$ and monotonicity.

Averaging the cross term before taking absolute values gives a smaller conductor loss. For $p\mid N$ write $Q=p^{v_p(N)}$, $M=N/Q$. The condition $p\nmid d_\chi$ says the component modulo $Q$ is principal. The remaining odd character ranges over all odd characters modulo $M$. There are none for $M\le2$. With $b=p^k$, odd orthogonality modulo $M$ gives

$$
E^-(P_\chi\overline{\delta_\chi})=
\frac1N\sum_{\substack{p\mid N\\ M>2}}\sum_{k\ge1}
\frac{v(b)}{\varphi(Q)}
\left(\sum_{a\equiv b\bmod M}^*v(a)-\sum_{a\equiv-b\bmod M}^*v(a)\right).
$$

A single residue class contains at most $\lceil Q/4\rceil\le\varphi(Q)$ nonzero terms in our open support. Both sums are nonnegative, so the absolute difference divided by $\varphi(Q)$ is at most $L$. Since $\sum_{p\mid N}\sum_k v(p^k)\le L$, the absolute cross term is at most $L^2/N$. Expanding the square and keeping $E^-|\delta_\chi+\tau|^2\ge0$ yields

$$
G\ge D-C(\infty)-2L^2/N. \tag{8}
$$

## The loss from proper prime powers

Here it matters that $\phi(1-u)=\phi(u)$. Bound the other Mangoldt factor by $L$, count both orientations and retain **both copies** of the weight. Thus

$$
G-G_{\mathbb P}\le\frac{2L}{N}\sum_{k\ge2}\sum_p
                         (\log p)\,\phi(p^k/N)^2. \tag{9}
$$

We detail the finite rational calculation in [window_constants.py](window_constants.py). It needs only the following bounds on $\theta(x)=\sum_{p\le x}\log p$ from [Broadbent et al., Corollary 2.1](https://arxiv.org/pdf/2002.11068#page=4) and [Corollary 11.2](https://arxiv.org/pdf/2002.11068#page=16). Use $\theta(x)\le1.000001x$ for all $x\ge0$, and the following lower factors.

| Range | Lower bound on $\theta(x)/x$ | Bound on the relative error used |
|---|---|---|
| $x\ge6000$ | $0.93$ | $3.965/(\log x)^2$ |
| $x\ge480000$ | $0.995$ | $10/(\log x)^3$ |
| $x\ge1.2\cdot10^9$ | $15999/16000$ | $0.5/(\log x)^3$ |

**Squares.** Let $m=1024$, $a_i=3/8+i/(16m)$, and take nondecreasing rational $b_i\ge S(i/m)^2$ with $b_0=0$, $b_m=1$. By monotonicity of $S$,

$$
\phi(u)^2\le\sum_{i=0}^{m-1}(b_{i+1}-b_i)\mathbf 1_{a_i<u<1-a_i}.
$$

At boundary points the strict inequalities still give the required bound. Taking $\alpha=0.995$ for $N\ge N_0$ or $15999/16000$ for $N\ge H=4\cdot10^{18}$, the square contribution in (9), divided by $L/\sqrt N$, is at most

$$
s(\alpha)=2\sum_{i=0}^{m-1}(b_{i+1}-b_i)
       \left(1.000001\sqrt{1-a_i}-\alpha\sqrt{a_i}\right). \tag{10}
$$

Indeed, apply the $\theta$ upper bound at $\sqrt{(1-a_i)N}$ and lower bound at $\sqrt{a_iN}$. Their lower arguments exceed 480000 or $1.2\cdot10^9$, respectively.

For $0<t<1$, $S(t)^2=(1+\exp(1/t-1/(1-t)))^{-2}$. The script bounds $\exp(x)$ for $0\le x\le20$ by its degree-80 Taylor sum below and that sum plus twice term 81 above. The omitted ratios are at most $20/82$. Use reciprocals for negative arguments, cap positive arguments at 20 for a lower bound, and use zero as the exponential lower bound below $-20$. Round the weight upper bounds up to multiples of $10^{-9}$ and take running maxima. Bound the square roots outward at the same precision with integer square roots. In particular,

$$
s(0.995)\le0.256004107575,\qquad
s(15999/16000)\le0.249665080256.
$$

**Higher powers.** Write $c(\alpha)=2(1.000001\cdot0.855-\alpha\cdot0.721)$. Since
$0.721^3<3/8<5/8<0.855^3$, the cube loss is at most
$c(\alpha)L/N^{2/3}$ with $\alpha=0.93$ at $N_0$ and $0.995$ at $H$ and above. The corresponding lower arguments exceed 6000 and $10^6$. For $k=4,5,6$ use $\theta(N^{1/k})\le1.001N^{1/k}$ and for all $k\ge7$ together use $1.001 N^{1/7}L/\log2$.

**Adding the losses.** By (7)–(10) the total cost to subtract from $D-C(T_1)$ is bounded by

$$
\frac{2L^2}{N}+\frac{L}{\sqrt N}(10^{-5}+s(\alpha_2))+
 \frac{L}{N^{2/3}}c(\alpha_3)+
 2.002L\left(N^{-3/4}+N^{-4/5}+N^{-5/6}+
                 \frac{L}{\log2}N^{-6/7}\right).
$$

Each term is decreasing on $[N_0,\infty)$. After division by $L/\sqrt N$, each term is constant or decreasing for $N\ge H$. The [rational checks](window_constants.log) give an absolute bound $0.000009521613$ at $N_0$ and a coefficient bound $0.249976869730$ at $H$. These strict margins prove (2).

## An optional change of observable

If corrections to the statistic are permitted, compute
$U_\chi=N^{-1/2}\sum_{a=p^k,\ k\ge2}^*v(a)\chi(a)$ and
$D_{\mathbb P}=D-N^{-1}\sum_{a=p^k,\ k\ge2}^*v(a)^2$.
These extra sums use only prime bases up to $\sqrt{5N/8}$.
Then $Z_\chi(\infty)+\delta_\chi+\tau+U_\chi$ is the negative of the prime-only transform. By odd orthogonality its second moment is exactly $D_{\mathbb P}-G_{\mathbb P}$. Its root mean square is at most $L$, so the same tail estimate gives

$$
\left|D_{\mathbb P}-
 E^-|Z_\chi(T_1)+\delta_\chi+\tau+U_\chi|^2-G_{\mathbb P}\right|
 \le 36L^4/N^{3/2}.
$$

This is a different statistic from the project's uncorrected moment. It can resolve the weight of even one central plateau pair at large $N$. A uniform sign is still needed.

## Verification boundary

- [FixedWindow.lean](FixedWindow.lean) proves the arithmetic of $T_0$, (5) to the first bound in (6), $D\le L^2$, and the conditional transfer (1) for the exact critical-line sums.
- [GevreyTail.lean](GevreyTail.lean) proves (5) for those sums from the unit-interval zero count and (4). It uses Mathlib's monotonicity of the Stirling sequence for the factorial estimate. A discrete telescoping bound via Bernoulli's inequality replaces integral comparison in the sum over unit intervals. The analytic inputs are named `countInput` and `mellinInput`. The underlying zero count, (3)–(4) and (7)–(10) are paper proofs.
- [CheckWindow.lean](CheckWindow.lean) checks the conclusion against the original noncentral-gap statement. The final implication assumes the two analytic inputs and the modified short-height gap. It does not establish the low-moment premise.
- Run `python window_constants.py` with Python 3.10 or later. Only standard-library exact rationals and integers enter the inequalities. The program checks the scalar estimates, conditional on the cited analytic results. It does not enumerate zeros.

With Lean 4.36 and matching Mathlib, run these commands from this directory in a Lake project. The audit prints the dependencies of the principal declarations.

```sh
lake build
lake env lean -DwarningAsError=true Audit.lean
```
