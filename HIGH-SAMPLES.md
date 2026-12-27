# One integer argument, variable modulus and finite precision

The decoder uses one value per Dirichlet character. Increasing the integer argument allows a smaller modulus and requires more bits. The input can be a single approximate complex logarithm of the Riemann zeta function when the target range is fixed in advance.

## Uniform statement

Let $X,q,d$ be positive integers with $dq\ge 2X$, and put $s=d+1$. Let $E$ be a finite set of primes containing every prime divisor of $q$. Use all characters modulo $q$, including the imprimitive ones. Suppose that complex input data $U_\chi$ satisfy

$$
8X^s\sum_{\chi\bmod q} |U_\chi-\log L(s,\chi)|\le \varphi(q).
$$

A sufficient per-character absolute tolerance is $1/(8X^s)$. Then the recursion below recovers the full set of primes through $X$, and consequently every ordered set $\{p\le N:p,\ N-p\text{ prime}\}$ for $0\le N\le X$. The diagonal is included once. For $q=1$ take $E=\varnothing$ and $s=2X+1$. A single $\log\zeta(2X+1)$ with the stated precision suffices. This statement leaves the positivity of individual counts open.

The Lean theorems [correct_decode, recover_all and zeta_recovery](HighSamples.lean) prove these statements from Mathlib's actual $L$-functions. They have no hypothesis about an unproved series approximation or prime distribution. They are mathematical statements about exact real arithmetic and perturbed inputs. The interval tests below separately check rounding inside an implementation.

## Decoding and proof

Set $b(p^k)=1/k$ for primes $p$ and positive integers $k$, and $b(m)=0$ otherwise. Use the principal logarithm. Its Euler series is valid here since the absolute sum is bounded by $\zeta(2)<\pi$. For a unit $a$ modulo $q$, let

$$
T_U(a)=\frac{1}{\varphi(q)}\Re\sum_{\chi\bmod q}\chi(a^{-1})U_\chi .
$$

Character orthogonality gives $T_{\log L}(a)=\sum_{m\ge1,\ m\equiv a\bmod q} b(m)m^{-s}$.

Start with an empty set $S$ and process the integers $a=1,\ldots,X$ in order. Accept a member of $E$ immediately. Reject other nonunits. For remaining $a$, compute

$$
D(a)=a^s\left(T_U(a)-
  \sum_{\substack{p\in S,\ k\ge1,\ p^k\le a\\p^k\equiv a\bmod q}}
  \frac{1}{k p^{ks}}\right).
$$

Insert $a$ into $S$ exactly when $D(a)>3/4$. All powers in the correction come from earlier decisions.

Assume inductively that $S$ consists of all primes below $a$. At exact inputs the correction removes every earlier term of this residue class, including the current term if $a$ is a proper prime power. The remaining score is

$$
\mathbf 1_{\mathbb P}(a)+a^s\sum_{j\ge1}\frac{b(a+jq)}{(a+jq)^s}.
$$

The tail lies in $[0,1/2]$. Indeed, Bernoulli's inequality gives

$$
\frac{dq}{(x+q)^{d+1}}\le x^{-d}-(x+q)^{-d}
\qquad(x>0).
$$

Telescope from $x=a$ in steps of $q$ and multiply by $a^{d+1}/(dq)$ to get $a/(dq)\le1/2$. Perturbing the data changes the score by at most $1/8$. Hence composites and 1 have score at most $5/8$, while a prime has score at least $7/8$. This closes the induction. The decision margin remains at least $1/8$ at every step because earlier decisions are exact and the original data are reused.

## Relation to previous formulas and costs

Prime extraction by removing Euler factors has a long history. See [Golomb, Formulas for the next prime, Theorem 1](https://msp.org/pjm/1976/63-2/pjm-v63-n2-p11-p.pdf) and [Cloitre, An effective analytic recurrence for prime numbers, Theorems 10, 12, 21 and 22](https://arxiv.org/pdf/2508.02690). The latter studies finite exponents in the Golomb–Keller recurrence and residues of the next prime modulo four. The statement proved here specifies an arbitrary modulus, one common argument for the full range, and a deterministic total perturbation budget for recursive recovery from logarithms. It makes no claim of optimal exponents or priority for the general idea of prime extraction.

With $s=1+\lceil 2X/q\rceil$, the sufficient absolute tolerance costs $\lceil3+s\log_2 X\rceil$ fractional bits per sample before allowing for arithmetic error. At $q=1$ this grows as $\Theta(X\log X)$. Computing the samples and carrying out the recursion can cost more than direct sieving. No speedup follows from the reduced sample count.

## Reproduction

Use the Lean and Mathlib versions in [ONE-SAMPLE.md](ONE-SAMPLE.md). From the repository root run

~~~sh
lake build
lake env lean -DwarningAsError=true Audit.lean
python -B verify_high.py
~~~

[Audit.lean](Audit.lean) includes 15 axiom reports for this extension. All use only propext, Classical.choice and Quot.sound. [verify_high.py](verify_high.py) requires Python 3 and python-flint 0.9.0. It performs local ball arithmetic for 30 parameter choices and three scenarios per choice. The scenarios use rounded logarithms, an error aligned at a single residue and an error concentrated on one character. Independent primality tests and enumeration check every decoded set after all three runs. The [recorded results](high-checks.json) include the following choices at $X=127$. In each case all 31 primes and all 602 ordered pairs across the 128 targets were recovered.

| Modulus | Argument | Characters | Tolerance bits | Working bits |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 255 | 1 | 1786 | 1866 |
| 2 | 128 | 1 | 898 | 978 |
| 6 | 44 | 2 | 311 | 391 |
| 30 | 10 | 8 | 73 | 153 |
| 128 | 3 | 64 | 24 | 104 |
