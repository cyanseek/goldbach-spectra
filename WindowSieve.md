# Simultaneous quadratic windows on a sifted sample

The [local image question](https://www.goldbach.tech/?lang=en&lemma=L-goldbach-alpoge-research-local-image-window) asks for every shift of a window of length $\lfloor\sqrt q\rfloor+1$ in the values of $x(N-x)\bmod q$ on Goldbach summands. We bound the number of exceptional primes in a block, up to and including $q=\sqrt N$. The proof uses the small-prime restrictions on both endpoints, a fourth moment of the Fourier coefficients of the window preimage, and the distinct frequencies contributed by the other prime moduli in the block.

The argument has two parts. First we obtain a simultaneous estimate for **any** sufficiently large subset of actual prime pairs. Then we construct reflected subsets retaining arbitrarily high fixed proportions of the pairs, with the same order of exceptional primes. Thus passing to the entire collection of prime pairs matters if one aims to eliminate every exception.

## 1. Statements

Let $N$ be even, $L=\log N$ and

$$
 \begin{aligned}
 S_N&=\{1\le x<N\colon x,\ N-x\text{ prime}\}, & U(x)&=x(N-x),\\
 \mathfrak S(N)&=2\prod_{p>2}\left(1-\frac1{(p-1)^2}\right)
      \prod_{\substack{p>2\\p\mid N}}\frac{p-1}{p-2},
 &W&=\frac{N\mathfrak S(N)}{L^2}.
 \end{aligned}
$$

All products indexed by $p$ are over primes. The singular series is at least 1, by comparison of the first product with the telescoping product over all integers from 3. Let $S\subseteq S_N$, $M=|S|$. Use prime moduli

$$
 \mathcal P=\{q\colon q\text{ prime},\quad Q\le q<2Q,\quad q\le\sqrt N\},
 \qquad N^{1/4}\le Q\le\sqrt N .
$$

Fix $0<\kappa\le1/2$, $0<\eta<1/4$. For a length parameter $Q^\kappa\le H\le Q^{1-\kappa}$ put

$$
 \rho=H/Q,\qquad m=\min(H,Q/H).
$$

An interval $I\bmod q$ consists of consecutive residues, possibly wrapping around zero. Define

$$
 K_q(I)=\#\{a\bmod q:U(a)\in I\},\qquad
 T_q(S,I)=\#\{x\in S:U(x)\bmod q\in I\}.
$$

For $M>0$ use the unscaled discrepancy

$$
 d_q(S)=\max_{H/2\le |I|\le4H}\left|\frac{T_q(S,I)}M-\frac{K_q(I)}q\right|.
$$

The maximum is over all shifts and integer lengths in this range. For large $Q$, $4H<q$.

**Theorem 1 (sparse second moment).** For every $\mathcal R\subseteq\mathcal P$ of size $R\le \rho^{-1}m^{1/2-\eta}$,

$$
 \sum_{q\in\mathcal R}\ \max_{H/2\le |I|\le4H}
 \left|T_q(S,I)-M K_q(I)/q\right|^2
 \ll_{\kappa,\eta} M W\rho .
 \tag{1}
$$

This bound is unconditional at each sufficiently large even $N$ and includes the empty sample. For $M\ge c W$ with fixed $c>0$, and $m^{-1/4+\eta}\le t\le1$, it implies

$$
 \boxed{\#\{q\in\mathcal P:d_q(S)>t\rho\}
    \ll_{c,\kappa,\eta}\frac1{\rho t^2}.}
 \tag{2}
$$

Indeed if there were at least $\lfloor\rho^{-1}m^{1/2-\eta}\rfloor$ such primes, (1) on that many of them would require $m^\eta\ll_{c,\kappa,\eta}1$. Otherwise apply (1) to all of them. Factors of fixed size in the threshold only change the constants.

For $H=\sqrt Q$ the order on the right of (2) is $\sqrt Q/t^2$. Section 2 passes to the main term $M|I|/q$ in this case. Section 6 proves sharpness in the following sense.

**Theorem 2 (reflected subsets).** Assume $S\subseteq S_N$ is reflected and $M\ge cW$. Fix $0<\delta<1$ and $C>0$. Use the same $H,t$ as in (2). Choose **any** list $\mathcal R\subseteq\mathcal P$ of $R=\lfloor 1/(\rho t^2)\rfloor$ primes not dividing $N$, any integer lengths $H_q\in[H/2,4H]$, and a family $\mathcal F$ of at most $N^C$ real functions on $S$ with absolute value at most 1. For sufficiently large $N$ there is a reflected subset $S'\subseteq S$ of size $M'\ge(1-\delta)M$ such that

$$
 \sup_{f\in\mathcal F}
 \left|\frac1{M'}\sum_{x\in S'} f(x)-\frac1M\sum_{x\in S} f(x)\right|
 \ll L^{5/2}Q^{-\kappa/2}.
 \tag{3}
$$

At least $c_1 R$ primes in the list admit an interval $I_q$ of length $H_q$ with

$$
 \frac{T_q(S',I_q)}{M'}\le
 \min\left(\frac{H_q}{q},\frac{K_q(I_q)}q\right)-c_2\rho t .
 \tag{4}
$$

Here $c_1,c_2>0$ and the constants in (3) may depend on the fixed parameters. For **every** prime in the list we may simultaneously require that $S'$ miss the critical class $N/2\bmod q$, fail the interpolation rank test in [the companion note](ResidueWindow.md), and miss a regular lift modulo $q^2$. In (4), when $H_q=\lfloor\sqrt q\rfloor+1$ and $H=\sqrt Q$, replacing $H_q/q$ by $1/\sqrt q$ only changes the constant $c_2$ for large $N$.

The list exists in any full block $2Q\le\sqrt N$ for large $N$. Indeed $R\le Q/\sqrt H$, at most four primes in the block divide $N$, and $[Q,2Q)$ contains $\gg Q/\log Q$ primes. For the last fact one can use $\vartheta(x)=\sum_{p\le x}\log p\le 2x\log2+O(\log^2 x)$ by dyadic summation of $\vartheta(2n)-\vartheta(n)\le\log\binom{2n}{n}\le2n\log2$, allowing a rounding error $O(\log x)$ per step. In $\log\binom{2n}{n}=2n\log2+O(\log n)$, primes through $\sqrt{2n}$ contribute $O(\sqrt n\log n)$ since each power contributes at most one copy of $\log p$. Larger primes through $2n/3$ contribute at most $\vartheta(2n/3)$, and those from above $2n/3$ through $n$ contribute zero. This leaves $\gg n$ for $\vartheta(2n)-\vartheta(n)$.

## 2. The Goldbach application and the main term

For any fixed $A>0$ the full sample satisfies $M=(1+O(1/L))W$ outside $O_A(X/(\log X)^A)$ even targets $N\in[X,2X]$. This is the modulus-one consequence proved in [Contact, Section 2](Contact.md) from Karin Halupczok's [binary mean estimate, Theorem 4 of the preprint](https://arxiv.org/pdf/1212.4406#page=9), published as [Theorem 2.2, (2.4)](https://doi.org/10.5802/jtnb.839). No additional exceptional targets are required when $Q,H,t$ vary.

The complete preimage size is

$$
 K_q(I)=|I|+\sum_{b\in I}\chi(N^2-4b)
$$

for the quadratic character $\chi\bmod q$ extended by zero. The character argument factors as $-4(b-N^2/4)$. A translated cyclic interval can be represented by consecutive integers starting at a positive integer by periodicity. Enrique Treviño's [Theorem 2, p. 3](https://arxiv.org/pdf/1412.3062#page=3) and [Table 3, p. 4](https://arxiv.org/pdf/1412.3062#page=4), with $r=2$, give

$$
 |K_q(I)-|I|| \le 3.66 |I|^{1/2}q^{3/16}(\log q)^{1/4}
 \qquad(q\ge 10^{10},\ 1\le |I|\le 2q^{5/8}).
 \tag{5}
$$

This is $O(|I|Q^{-1/16}(\log Q)^{1/4})$ uniformly for $\sqrt q\le |I|\le 2\sqrt q+1$. Every longer interval is a disjoint concatenation of intervals of integer length from $\lceil\sqrt q\rceil$ to $2\lceil\sqrt q\rceil-1$, by merging a final short piece. All these lengths are admissible for (1) with $H=\sqrt Q$.

Take $\kappa=1/2$, $\eta=1/16$ and replace any $0<t\le1$ by $\max(t,Q^{-1/16})$. This meets the lower threshold in (2). Use that estimate with a fixed smaller constant in front of the threshold so that $\rho q/|I|\le 2$ is absorbed. Combining (2), (5) and the concatenation proves [Theorem 1 of the companion note](ResidueWindow.md), simultaneously for all $|I|\ge\sqrt q$, including the required integer window and every shift.

For shorter intervals the normalized complete main term is still $1+o(1)$ for $H\ge Q^{1/4+\epsilon}$ with fixed $\epsilon>0$. The [classical Burgess estimate, pp. 1–2](https://arxiv.org/pdf/1412.3062#page=1), for prime modulus and fixed integer $r>1/(4\epsilon)$, gives a relative saving $Q^{-\epsilon/r+1/(4r^2)+o(1)}$. This variant uses (2) with the actual length scale.

## 3. A fourth moment valid at every translation

Take an arbitrary interval $I$ of $h$ consecutive residues, $H/2\le h\le 4H$. Write

$$
 f_q(x)=\mathbf1_{U(x)\bmod q\in I}-K_q(I)/q,\qquad
 b_q(u)=\frac1q\sum_{x\bmod q} f_q(x)e(-ux/q),\qquad e(z)=\exp(2\pi i z).
$$

Thus $b_q(0)=0$. For any fixed $\xi>0$ we claim

$$
 \sum_{u\bmod q}|b_q(u)|^4 \ll_\xi
       \rho^3 m^{-1/2} Q^\xi.
 \tag{6}
$$

Here is the arithmetic argument. It uses the difference-of-squares count in the spirit of Kerr, Shkredov, Shparlinski and Zaharescu, [*Energy bounds for modular roots and their applications*, proof near (3.16)](https://arxiv.org/pdf/2103.09405#page=14). We give the translated-interval bound directly.

Translating $x$ by $N/2$ turns the preimage into $A=\{x:x^2\in J\}$ for another interval $J=b+\{0,\dots,h-1\}$. We have $|A|\le2h$. For $v\ne0$ let $r(v)=\#\{x:x,x+v\in A\}$. Write $x^2=b+i,\ (x+v)^2=b+j$ modulo $q$, with $0\le i,j<h$. Then the integers $n=j-i,\ s=i+j$ satisfy

$$
 n^2\equiv 2v^2(2b+s)-v^4\pmod q .
$$

For fixed $v$, the residue of $n$ uniquely determines $x$ since $n\equiv 2vx+v^2$. In comparing two solutions, at most $2r(v)$ ordered pairs have $n_1^2=n_2^2$ as integers. Otherwise

$$
 0\ne d=n_1^2-n_2^2\equiv 2v^2(s_1-s_2)\pmod q,\qquad |d|\le(h-1)^2 .
$$

There are $O(h)$ choices for $s_1-s_2$, then $O(1+h^2/q)$ possible integers $d$. For each $d$ there are at most $2\tau(|d|)$ ordered pairs $n_1,n_2$ by factoring the difference of squares, and at most that many pairs of solutions. This proves

$$
 r(v)^2\le 2r(v)+O_\xi\big(H(1+H^2/Q)Q^\xi\big).
$$

Since $r(0)=|A|$, $\sum_v r(v)=|A|^2$ and $H(1+H^2/Q)\le2H^2/m$, we obtain

$$
 \sum_v r(v)^2\ll_\xi H^3 m^{-1/2}Q^\xi .
$$

The elementary divisor estimate used here follows from $e+1\le p^{\xi e/2}$ for all $e\ge0$ at large primes, with a bounded extra factor at each of the finitely many smaller primes. Fourth-power Fourier orthogonality gives $q^{-3}\sum_v r(v)^2$ for the uncentred indicator. Centering removes the nonnegative contribution at frequency zero, proving (6).

## 4. A majorant for the prime endpoints

Set $D=\lfloor Q^{\kappa\eta/16}\rfloor$. Use squarefree positive integers $d\le D$ including 1, and multiplicative functions on squarefree integers

$$
 \nu(p)=\begin{cases}1&p\mid N,\\2&p\nmid N,\end{cases}
 \qquad g(p)=\nu(p)/p,\qquad w(p)=g(p)/(1-g(p)).
$$

All factors are finite and positive since $N$ is even. Let $G=\sum_{d\le D}^{\flat} w(d)$, with the superscript denoting squarefree summation. The elementary lower bound

$$
 G\gg_{\kappa,\eta} \frac{L^2}{\mathfrak S(N)}
 \tag{7}
$$

can be seen by restricting to primes $p\le y=D^{1/8}$. In the product with weights $w(d)$ over subsets of these primes, the expected value of $\log d$ after normalization is

$$
 \sum_{p\le y}\nu(p)\frac{\log p}{p}\le 4\log y=\tfrac12\log D .
$$

Indeed $\sum_{p\le y}\lfloor y/p\rfloor\log p\le\log(\lfloor y\rfloor!)$ and $\lfloor y/p\rfloor\ge y/(2p)$. At least half the product is therefore supported on $d\le D$. Its full value is

$$
 \prod_{p\le y}(1-g(p))^{-1}
 \ \ge\ \frac12\prod_{p\le y}(1-1/p)^{-2}
      \prod_{\substack{p\mid N\\p>2}}\frac{p-2}{p-1}.
$$

This follows by comparing each odd factor with the one for $\nu(p)=2$. The first product on the right is at least $(\sum_{n\le y}1/n)^2$. Since $\log Q\ge L/4$ this proves (7).

Define Selberg weights using the Möbius function $\mu$,

$$
 \lambda_d=\frac{\mu(d)}{Gg(d)}
             \sum_{\substack{r\le D\\d\mid r}}^\flat w(r),\qquad
 \Lambda(x)=\left(\sum_{\substack{d\le D\\d\mid x(N-x)}}^\flat\lambda_d\right)^2 .
$$

They satisfy $\lambda_1=1$, $|\lambda_d|\le1$. Indeed the numerator sum is $w(d)\sum_{s\le D/d,(s,d)=1}^\flat w(s)$, while $G$ includes each such $s$ times all divisors of $d$ and $w(d)/g(d)=\prod_{p\mid d}(1+w(p))$. Furthermore,

$$
 \sum_{d,e\le D}^{\flat}\lambda_d\lambda_e g([d,e])
 =\sum_{r\le D}^{\flat}\frac1{w(r)}
       \left(\sum_{\substack{d\le D\\r\mid d}}^{\flat}\lambda_d g(d)\right)^2
 =\frac1G .
 \tag{8}
$$

Here $[d,e]$ is the least common multiple. Use $g([d,e])=g(d)g(e)\sum_{r\mid(d,e)}1/w(r)$, then Möbius inversion gives the inner sum as $\mu(r)w(r)/G$. The majorant is nonnegative and equals 1 for each $x\in S$ with $x,N-x>D$.

## 5. Simultaneous completion and the proof of (1)

For each prime in $\mathcal R$ choose its own interval as in Section 3, with arbitrary shift. For all real coefficients $a_q$ we prove

$$
 \sum_{x=1}^{N-1}\Lambda(x)\left|\sum_{q\in\mathcal R}a_q f_q(x)\right|^2
 \ll_{\kappa,\eta} W\rho\sum_q a_q^2.
 \tag{9}
$$

In the expansion of $\Lambda$, each pair $d,e$ restricts $x$ to $\nu(\ell)$ classes modulo $\ell=[d,e]\le D^2$, by the Chinese remainder theorem. These moduli are coprime to every prime in $\mathcal R$. There are at most $D^4$ such progressions counted with multiplicity across all $d,e$.

**Diagonal.** For one progression the sum of $f_q^2$ equals

$$
 \frac N\ell\,\frac{K_q(I)}q\left(1-\frac{K_q(I)}q\right)+O(H).
$$

Indeed a complete period of $q$ consecutive progression entries has this mean, and its full nonnegative sum is at most $K_q(I)\le 8H$. The incomplete period and rounding are absorbed. Summing with the signs of the sieve weights intact in the main term and using (8), the diagonal is

$$
 \ll (N\rho/G+D^4 H)\sum_q a_q^2\ll_{\kappa,\eta} W\rho\sum_q a_q^2,
$$

by (7), $N\ge Q^2$ and $\mathfrak S(N)\ge1$.

**Distinct primes.** On one progression modulo $\ell$ expand $f_q f_p$ in its Fourier series, $q\ne p$. For $u\ne0\bmod q$, $v\ne0\bmod p$, use the unique integer $k$ with $|k|\le qp/2$ and

$$
 k\equiv\ell(pu+qv)\pmod{qp}.
$$

It is coprime to $qp$, and every such $k$ corresponds to exactly one pair of frequencies. The geometric progression sum has modulus at most $qp/(2|k|)$. Thus, for each fixed $1\le |k|\le 2Q^2$, it suffices to bound

$$
 \sum_{q,p\in\mathcal R}|a_q b_{qp}|\ |a_p b_{pq}|,\qquad
 b_{qp}=b_q\big(k(\ell p)^{-1}\bmod q\big).
$$

Set $b_{qp}=0$ for $q=p$, $(k,qp)>1$ or $|k|>qp/2$. For fixed $q,k$, the remaining indices in $b_q$ are distinct as $p$ varies. Indeed two different primes in $[Q,2Q)$ differ by less than $q$, and $k/\ell$ is a unit modulo $q$. Therefore by (6),

$$
 \sum_p |b_{qp}|^2\le R^{1/2}\left(\sum_u |b_q(u)|^4\right)^{1/2}
 \ll_\xi R^{1/2}\rho^{3/2}m^{-1/4}Q^\xi .
$$

Using $2uv\le u^2+v^2$ in the double sum, then summing $Q^2/|k|$ over $k$ and adding all progressions, bounds the off-diagonal contribution by

$$
 \ll_\xi D^4 Q^2\log Q\ R^{1/2}\rho^{3/2} m^{-1/4} Q^\xi
      \sum_q a_q^2.
$$

Relative to $W\rho$ the coefficient here is

$$
 \ll_\xi D^4(\log Q)^3 (R\rho)^{1/2}m^{-1/4} Q^\xi
 \le D^4(\log Q)^3 m^{-\eta/2}Q^\xi=o(1)
$$

up to a constant, taking $\xi=\kappa\eta/8$ and using $m\ge Q^\kappa$. This proves (9). The use of different frequencies within each row is important at $Q$ close to $\sqrt N$.

Restrict the left side of (9) to $S_0=\{x\in S:x,N-x>D\}$, where $\Lambda=1$. Taking $a_q=\sum_{x\in S_0} f_q(x)$ and applying Cauchy–Schwarz in $x$ gives $\sum_q a_q^2\ll |S_0| W\rho$. If this sum is zero the conclusion is immediate. For the at most $2D$ omitted points the sum of squares of their contributions is at most $R M\cdot2D$, by Cauchy–Schwarz and $|f_q|\le1$. This is $O(M W\rho)$ since $R\le2Q$, $W\rho\ge QH/L^2$ and $D L^2\ll H$. Combining the two estimates and choosing each interval to attain its individual maximum proves (1).

## 6. A matching construction on reflected subsets

We now prove Theorem 2. For each selected prime first delete the classes $0,N,N/2$ and one more orbit $\{a,N-a\}$ with $a\in A$ noncritical, using $A=\mathbb F_q\setminus\{0,N\}$ as in [the companion note](ResidueWindow.md). This removes at most $O(R N/Q)$ points. Since $R/Q\le H^{-1/2}$ and $M\ge cW$, the remaining reflected set $S_0$ has size $M_0=(1+O_c(L^2 Q^{-\kappa/2}))M$. The removed classes force the packet and rank failures by (3)–(4) of the companion note. Every lift of the extra deleted orbit is absent, giving the regular lift failure there as well.

Choose the shifts of the $I_q$ independently and uniformly, with the prescribed lengths $H_q$. Put

$$
 \rho_q=H_q/q,\qquad \mu=\sum_{q\in\mathcal R}\rho_q\asymp R\rho\asymp t^{-2},\qquad
 Z_x=\sum_{q\in\mathcal R}\big(\mathbf1_{U(x)\in I_q}-\rho_q\big)
 \quad (x\in S_0).
$$

For each fixed $x$ the law is the same sum of independent centred Bernoulli variables. Dependence between different $x$ is allowed. Since $\mu\ge1/8$ for large $N$ and all $\rho_q\le 1/2$,

$$
 \mathbb E Z_x=0,\quad \mu/2\le\mathbb E Z_x^2\le\mu,\quad
 \mathbb E Z_x^4\le\mu+3\mu^2\le11\mu^2 .
$$

The fourth moment bound follows by expanding, keeping the fourth powers and pairs of squares, and bounding the fourth powers by the squares in expectation.

For $\operatorname{clip}(z)=\max(-1,\min(1,z))$, set

$$
 g(Z)=1-\delta/4-(\delta/4)\operatorname{clip}\left(\frac{Z}{8\sqrt\mu}\right).
$$

Given the shifts, keep each reflection orbit in $S_0$ independently with probability $g(Z_x)$. This is well defined since $U(N-x)=U(x)$. Call the retained set $S'$. Its individual retention probability $\bar g=\mathbb E g(Z_x)$ lies in $[1-\delta/2,1]$ and is independent of $x$. The dependence of retention on $Z_x$ creates a detectable deficit. For $z=Z_x/(8\sqrt\mu)$ we have $\mathbb E z^2\ge1/128$, $\mathbb E z^4\le1/256$, and

$$
 z\,\operatorname{clip}(z)\ \ge\ z^2-z^4.
$$

Consequently $\mathbb E[g(Z_x)Z_x]\le-\delta\sqrt\mu/128$. Set $Y=-\sum_{x\in S'} Z_x$. Then $\mathbb E Y\ge\delta M_0\sqrt\mu/128$ and $\mathbb E Y^2\le M_0\sum_{x\in S_0}\mathbb E Z_x^2\le M_0^2\mu$. Cauchy–Schwarz applied on the event that $Y$ exceeds half its stated lower mean bound shows that

$$
 Y\ge \delta M_0\sqrt\mu/256
 \tag{10}
$$

with probability bounded below by a positive constant depending only on $\delta$.

**Other sample averages.** Include the constant function 1 in the prescribed family. For each fixed $f$ in it, the random variable $\sum_{x\in S_0}f(x)g(Z_x)$ has mean $\bar g\sum_{x\in S_0}f(x)$. Changing one shift affects at most $O(N\rho)$ points since each image value has at most two preimages modulo that prime. At each affected point $Z_x$ changes by at most one and $g$ has Lipschitz constant at most $1/(8\sqrt\mu)$. The sum of squares of the bounds for changing individual shifts is thus $O(RN^2\rho^2/\mu)=O(N^2\rho)$. Given the shifts, the new independent orbit decisions have corresponding sum of squares at most $4M_0$.

For clarity, independent variables with change bounds $c_j$ give a tail at most $2\exp(-u^2/(2\sum_j c_j^2))$ for absolute deviation $u$ from the mean. Reveal the variables in order and difference the successive conditional means. Each difference has conditional mean zero and absolute value at most $c_j$. By convexity its conditional exponential moment at $s$ is at most $\cosh(sc_j)\le\exp(s^2c_j^2/2)$. Iteration and the two signs of $s=u/\sum_j c_j^2$ prove the tail bound. Apply this first to the shifts and then conditionally to the orbit decisions. Since $N^2\rho\ge N$ and the family has polynomial size, a union bound gives

$$
 \sum_{x\in S'}f(x)=\bar g\sum_{x\in S_0} f(x)
                  +O_C(N\sqrt{\rho L})
$$

simultaneously for the family with probability $1-o(1)$. Taking $f=1$ and using the initial deletion bound gives $M'\ge(1-\delta)M$ for large $N$. Dividing by $M'$ and restoring the initially deleted points proves (3).

**Control of shifts in the complete model.** For a uniform shift of an interval of length $H_q$, one has

$$
 \mathbb E (K_q(I_q)-H_q)^2=H_q(1-H_q/q).
$$

Indeed each term of the translated character sum in Section 2 has second moment $1-1/q$, and distinct terms have mixed moment $-1/q$ by $\sum_x\chi(x(x+d))=-1$ when $d\ne0$. Thus

$$
 \mathbb E\sum_{q\in\mathcal R}\big(K_q(I_q)/q-\rho_q\big)^2
 \ll R\rho/Q=o(\rho).
$$

By Markov's inequality the sum is $o(\rho)$ with probability $1-o(1)$, for example at threshold $\rho\sqrt{R/Q}$. We may fix one outcome with this property, (3), the size bound and (10), since (10) has positive probability bounded away from zero.

For that outcome put $a_q=\rho_q-T_q(S',I_q)/M'$. We have

$$
 \sum_q a_q=Y/M'\gg_\delta\sqrt{R\rho},\qquad
 \sum_q a_q^2\ll_{c,\kappa,\eta,\delta}\rho .
$$

The second estimate follows from the complete shift bound just proved and (1) on the actual subset $S'$ with $M'\gg W$. The size condition on $R$ holds by the assumed lower bound for $t$. The terms $a_q\le c_3\sqrt{\rho/R}$ contribute at most $c_3\sqrt{R\rho}$ to the first sum. For small fixed $c_3>0$, Cauchy–Schwarz on the remaining terms now forces $\gg R$ such terms. Moreover at most $o(R)$ primes can have $|K_q(I_q)/q-\rho_q|>(c_3/2)\sqrt{\rho/R}$. Since $\sqrt{\rho/R}\asymp\rho t$, this proves (4).

### Consequences for other tests

Any polynomial-size collection of prescribed bounded tests is allowed in (3). For example, all intervals in the position $x/N$ and all intersections of such intervals with a single class modulo any $d\le N$ form a family of polynomial size on the lattice. The absolute error in (3) is smaller than every fixed negative power of $L$. It therefore preserves the joint position and polylogarithmic progression estimates of [Contact, Section 2](Contact.md) when they hold for $S_N$, even after summing over all classes of a polylogarithmic modulus.

On the density-one targets there, one may impose a position resolution $L^{-10}$ by taking the accuracy power sufficiently large in the modulus-one estimate. In fact on a trimmed interval $[L^{-K},1-L^{-K}]$ the weight $w$ in that proof is at least one and $\int w=1+O(1/L)$. Thus every interval of length $L^{-10}$ has full-sample mass $\gg L^{-10}$ when $K$ is large, and (3) preserves this. The polynomial derivative bound $\|P'\|_\infty\le 2\sqrt2\,(d+1)^{5/2}\|P\|_\infty$ on $[0,1]$ from [PairEnergy, Section 1](PairEnergy.md) gives the proposed norming bound for $d\le L^3$ on $S'$ as well, since the distance to a retained point is at most $L^{-10}$. The norming implications for stable nodes and capacity therefore apply.

The normalized log and Riesz pair averages from [PairEnergy](PairEnergy.md) also change by less than any fixed negative power of $L$. Here are details. Denote the position discrepancy in (3) by $D_0$ and put $u=Q^{-\kappa/4}$. For the log kernel replace distances below $1/N$ by $1/N$, and for the Riesz kernel replace distances below $u$ by $u$. The resulting one-variable sections have variations $O(L)$ and $O(u^{-1/2})$ respectively. Integration by parts twice, replacing one probability measure at a time, bounds the changes by $O(L D_0)$ and $O(u^{-1/2}D_0)$. The inserted diagonal costs $O((L+u^{-1/2})/M')$. The omitted Riesz tail for either sample is $O(L^2\sqrt u)$ since each point has at most two neighbours at distance $j/N$ and $\sum_{j\le Nu}(N/j)^{1/2}\ll N\sqrt u$. For reflected sets the parabolic log average equals twice the ordinary one up to $O(L/M')$, by factoring the difference and removing the reflected diagonal. This proves the claim.

The construction consequently distinguishes stable position sampling from simultaneous coverage of quadratic residues, even among large reflected subsets of actual prime pairs. It gives no failure result for $S_N$ itself.

## 7. Checks and limits

[ResidueBudget.lean](ResidueBudget.lean) proves the difference identity and injectivity, the pair count from the allowed integer differences and their multiplicities, the energy bound from the nonzero differences, the row and double-sum estimates from fourth moments, the finite dual inequality, and the two moment arguments **many** and **mean_gain**. The Fourier arguments, sieve weights, concentration proof, estimates in $N$ and quoted theorems are mathematical proofs outside Lean. No verification of the full all-even or all-prime assertion is claimed.

[verify_budget.py](verify_budget.py) independently tests 1,638 translated square-root sets, 24,460 nonempty offsets, 100 Selberg quadratic forms over the rationals, 70 completion comparisons with absolute tolerance $10^{-8}$, and an exact counting calculation for $435,656,388,001$ shift tuples. It enumerates the law of the number of hits by multiplying the counting polynomials for individual primes. The DFT comparisons use floating point. The other checks are exact. [verify_residue.py](verify_residue.py) contains two deterministic small examples of reflected deletion.

Original text released under the [Apache License 2.0](https://www.apache.org/licenses/LICENSE-2.0).
