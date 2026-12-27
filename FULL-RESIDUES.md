# Doubling the recovered interval at the same sample point

The half-interval theorem in [ONE-SAMPLE.md](ONE-SAMPLE.md) tests integers $a\le q/2$. Its threshold can fail outside that range. Two refinements below use the same logarithms at $s=2$ to handle **every** unit $1\le a<q$. For powers of two, this halves the number of characters needed for a fixed dyadic interval of the form $0\le N<2^e$ once $e\ge8$. It also tightens the tolerance for sample errors.

## Results

Keep the principal logarithms $V_\chi=\log L(2,\chi)$ and write
$$
D_U(a)=\frac{a^2}{\varphi(q)}
\Re\sum_{\chi\bmod q}\overline{\chi(a)}U_\chi .
$$
Assume $q>0$, $1\le a<q$, $(a,q)=1$ and
$$
 648q^2\sum_{\chi\bmod q}|U_\chi-V_\chi|\le\varphi(q).
$$

* For every modulus, $a$ is prime if and only if $a$ is not a square and $D_U(a)>323/324$.
* For $q\ge244$ with $3\nmid q$ and $3\nmid a$, the single inequality $D_U(a)>323/324$ is equivalent to primality. A multiple of three is prime exactly when it equals three.

In particular, with a single power-of-two modulus $q\ge256$ one can declare 2 and 3 prime, reject the remaining multiples of 2 or 3, then use the threshold on every other positive integer below $q$. This determines all ordered prime pairs for every $0\le N<q$, including diagonal pairs. The two tests are [FullResidues.prime_iff_sq and FullResidues.prime_iff_three](FullResidues.lean). FullResidues.recover_all implements the second conclusion for all targets and FullResidues.recover_exact instantiates exact data.

## Proof

Let $b(n)=\Lambda(n)/\log n$ for $n\ge2$, with $b(1)=0$. Character inversion at the unit $a$ gives
$$
 D_V(a)=b(a)+T,\qquad T=\sum_{h\ge1}
 b(a+hq)\left(\frac{a}{a+hq}\right)^2 .
$$
This identity, including the choice of logarithm, is proved in [OneSample.lean](OneSample.lean). The new error budget gives $|D_U(a)-D_V(a)|\le 1/648$. A prime has $D_V(a)\ge1$. It suffices to bound $D_V(a)\le161/162$ for each admissible nonprime since $323/324$ is midway between these bounds.

For every $h\ge1$ the ratio is at most $1/(h+1)$. Thus $T\le\zeta(2)-1$. For a nonsquare nonprime $b(a)\le1/3$ because every contributing exponent is at least three. Hence
$$
 D_V(a)\le\tfrac13+\tfrac{\pi^2}{6}-1<161/162.
$$
This proves the first test.

For the second test, take $r\in\{1,2\}$ with $3\mid a+rq$. If $h=r+3k$ with $k\ge0$, then $a+hq$ is divisible by 3 and exceeds $3^5=243$. Its coefficient is zero or is the reciprocal of an exponent at least six. Compared with the full majorant, the saving on these indices is at least
$$
 \frac56\sum_{k\ge0}\frac1{(r+3k+1)^2}
 \ge \frac5{54}\zeta(2).
$$
Consequently
$$
 T\le\frac{49}{54}\zeta(2)-1
 =\frac{49\pi^2}{324}-1 < \frac{40}{81}
$$
using $\pi<22/7$. Any nonprime has $b(a)\le1/2$, so $D_V(a)\le1/2+40/81=161/162$. The separation proves the assertion.

## Why the original test cannot be extended verbatim

Take $q=10$, $a=9$. The contributions at $9,19,29,49,59,79,89$ alone yield
$$
D_V(9)\ge \frac12+\frac{81}{19^2}+\frac{81}{29^2}+
\frac{81}{2\cdot49^2}+\frac{81}{59^2}+\frac{81}{79^2}+\frac{81}{89^2}
>\frac78.
$$
Thus a composite passes the original threshold at an input beyond its guaranteed range. [Boundary.lean](Boundary.lean) proves this strict inequality directly for the principal logarithms of the actual Dirichlet $L$-values. The example makes no claim about failure inside the original interval.

## Reproducibility

[Audit.lean](Audit.lean) checks the eleven declarations for this extension, including the counterexample. All reported axioms are propext, Classical.choice and Quot.sound. The scripts below use Lean 4.36.0 and Mathlib [fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) in an initialized project containing the indicated source files.

~~~sh
lake build
lake env lean -DwarningAsError=true Audit.lean
python -B verify_full.py
~~~

The independent [interval test](verify_full.py) uses Python 3 and python-flint 0.9.0. [Recorded output](full-checks.json) checks every unit at moduli 10, 30, 210, 244, 256, 512, 1024 and 2310, spending $255/256$ of the aggregate budget on a single character before allowing for tiny numerical rounding errors. At $q=1024$, 512 logarithms recover all 172 primes below the modulus and all 17,305 ordered pairs over the 1,024 targets. For $q=10$ the computed exact-data enclosure for $D_V(9)$ is centered at approximately 0.919414.

These are extraction and sensitivity results. They do not establish positivity for every even target, supply a faster prime sieve, or imply a new analytic estimate for prime-pair correlations.
