# Recovering all prime pairs up to a cutoff from one logarithm per character

A single value of each Dirichlet $L$-function at $s=2$ suffices to recover a whole interval of prime indicators, with an explicit tolerance for errors in the logarithms. One modulus works simultaneously for every target in the interval. The proof below, including the choice of logarithm, the infinite tail and the error estimate, is formalized in [OneSample.lean](OneSample.lean) using Mathlib alone.

## The theorem

Let $q>0$ be an integer. For every Dirichlet character $\chi$ modulo $q$, including imprimitive characters, let $U_\chi$ be a complex number. Use the principal logarithm and suppose
$$
 4q^2\sum_{\chi\bmod q}|U_\chi-\log L(2,\chi)|\le\varphi(q).
 \tag{1}
$$
Uniform errors at most $1/(4q^2)$ suffice. For each integer $a$ with $1\le a\le q/2$ and $(a,q)=1$, set
$$
 D_U(a)=\frac{a^2}{\varphi(q)}
 \Re\sum_{\chi\bmod q}\overline{\chi(a)}\,U_\chi.
 \tag{2}
$$
Then
$$
 \begin{array}{ll}
  D_U(a)\ge 15/16 & \text{if }a\text{ is prime},\\
  D_U(a)\le 13/16 & \text{otherwise}.
 \end{array}
$$
In particular the test $D_U(a)>7/8$ is exact. The inequalities permit a further absolute error strictly below $1/16$ in evaluating (2).

When $q$ is a power of two, declare 2 prime and test the positive odd integers by (2), treating all remaining inputs as nonprime. Let $P_U$ denote the resulting subset of $[0,q/2]$. Simultaneously for **every** integer $0\le N\le q/2$,
$$
 \{a\in[0,N]:a\in P_U,\ N-a\in P_U\}
 =
 \{a\in[0,N]:a\text{ and }N-a\text{ are prime}\}.
 \tag{3}
$$
Each left endpoint determines its ordered pair. In particular a diagonal pair occurs exactly once. Taking the least power of two $q\ge 2X$ for an integer $X\ge2$ needs $\varphi(q)=q/2<2X$ logarithmic inputs for all targets up to $X$. Conjugate pairs of characters may share a complex evaluation because the series below has real coefficients apart from the character.

For a single even $N\ge4$ one can also use $q=2N$. Formula (2) catches all distinct prime pairs summing to $N$. Each endpoint is then odd and coprime to $N$, since any prime divisor shared with $N$ would divide both endpoints. Add the diagonal separately exactly when $N/2$ is prime. The power-of-two version of (3) needs no separate diagonal test.

## Proof

Define $b(0)=b(1)=0$ and $b(n)=\Lambda(n)/\log n$ for $n\ge2$. Thus $b(p)=1$ for primes, $b(p^r)=1/r$ for $r\ge2$, and $b(n)=0$ otherwise. For all $n$, $0\le b(n)\le1$. Nonprimes satisfy the sharper bound $b(n)\le1/2$.

**The branch.** The absolutely convergent Euler product and logarithmic series give
$$
 L(2,\chi)=\exp\!\left(\sum_{n\ge2}\frac{b(n)\chi(n)}{n^2}\right).
$$
The exponent has modulus at most $\zeta(2)-1<1$, so its imaginary part is in the principal strip. Hence the series is exactly $\log L(2,\chi)$. Keeping the original modulus in this step matters, since a primitive inducing character can have additional Euler factors.

**The tail.** Write $V_\chi=\log L(2,\chi)$. Interchange the finite character sum with the absolutely convergent series. Orthogonality on the unit class $a$ gives
$$
 D_V(a)=b(a)+\sum_{h\ge1} b(a+hq)\frac{a^2}{(a+hq)^2}.
$$
The tail is nonnegative. Since $q\ge2a$, it is at most
$$
 \sum_{h\ge1}\frac{1}{(2h+1)^2}
 \le \frac14\sum_{h\ge1}\left(\frac1h-\frac1{h+1}\right)=\frac14.
$$
The inequality follows term by term from $(2h+1)^2=4h(h+1)+1$. In particular a proper prime power and all the later terms together contribute at most $3/4$.

**The noise.** By (1) and $a\le q/2$,
$$
 |D_U(a)-D_V(a)|\le \frac{a^2}{\varphi(q)}
 \sum_{\chi\bmod q}|U_\chi-V_\chi|
 \le \frac{a^2}{4q^2}\le\frac1{16}.
$$
Subtract this amount from the prime lower bound 1 and add it to the nonprime upper bound $3/4$. This proves both separation inequalities and (3).

## Relation to prior work

The character inversion of logarithmic Euler products is classical. See [K. Kedlaya, Primes in arithmetic progressions](https://kskedlaya.org/ant/chap-primes-in-ap.html) and the mathematical inputs in Mathlib, [the logarithmic Dirichlet series](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/EulerProduct/DirichletLSeries.lean) and [character orthogonality](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/DirichletCharacter/Orthogonality.lean).

The motivation for treating exactness and stability separately came from [OpenAI's December 25 elliptic preprint, Corollary 15.7, Proposition 17.2 and Lemma 18.1](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-strong-Birch-and-Swinnerton-Dyer-conjecture-for-elliptic-curves-over-Q-December-25-2026/paper.pdf). There, arithmetic discreteness turns convergence along a progression into exact equality on a tail, and a growth bound gives analytic uniqueness. Here the discrete separation is between the coefficient 1 and every possible nonprime coefficient. Choosing the modulus relative to the requested interval makes the entire later progression fit inside that gap. The argument needs neither BSD nor analytic continuation from integer samples.

The contribution of this note is the explicit finite threshold, the aggregate error budget, simultaneous recovery of the complete pair sets, and their Lean proof. No priority claim is made. With $q$ of order $X$ there are still order $X$ characters for the power-of-two choice. Evaluating them can cost more than sieving. The formulas give no uniform positive lower bound for the cardinality in (3) and do not solve the binary Goldbach conjecture.

## Verification

Use Lean 4.36.0 and Mathlib commit [fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). With the files in the working directory of an initialized project, run

~~~sh
lake build
lake env lean -j1 -DwarningAsError=true Audit.lean
~~~

[Audit.lean](Audit.lean) audits the main theorems. The only reported axioms are propext, Classical.choice and Quot.sound. In particular OneSample.recover_exact has no hypothesis about numerical data. OneSample.recover_all makes (1) explicit for noisy data.

[verify_one.py](verify_one.py) is an independent local interval check using Python 3 and python-flint 0.9.0, with no network or input files required at runtime. Run

~~~sh
python -B verify_one.py
~~~

The [recorded checks](one-checks.json) use 112-bit ball arithmetic for all eight powers of two from 8 through 1024. They test rounded logarithms, perturbations aligned at one residue, and an error concentrated on one character. Both stress tests spend approximately $255/256$ of the permitted total budget. At $q=1024$, the same 512 values recover all 97 primes through 512. Each scenario agrees with independent enumeration of all 5,558 ordered pairs over the 513 targets $0,\ldots,512$. These finite checks illustrate the theorem. Its general proof is in Lean.
