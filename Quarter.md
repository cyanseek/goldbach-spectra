# A quarter of the characters for a whole interval

[Lean proof](Quarter.lean) · [Axiom report](check.log) · [A different input using one value of each L-function](ONE-SAMPLE.md)

Take $q=4m$, $m>1$, and set $k=1+2m$. Let $U$ be the units represented by integers in $[1,m)$ and put

$$
\mathcal C=\{\chi\bmod q\mid\chi(-1)=\chi(k)=-1\}.
$$

For an arbitrary real signal $f$ on $U$ put $A_\chi=\sum_{n\in U}f(n)\chi(n)$. Then $4|\mathcal C|=\varphi(q)$ and, for every $a\in U$,

$$
 f(a)=\frac4{\varphi(q)}\sum_{\chi\in\mathcal C}\overline{\chi(a)}A_\chi.
$$

In particular the mean absolute error over just these characters bounds the worst absolute error of any recovered entry, with constant one. That constant is attained by changing a single real signal entry and using the resulting transform as the perturbed input.

**Proof.** For an odd representative $b$, $kb\equiv b+2m\bmod q$. The four residues $b,-b,kb,-kb$ have representatives $b,4m-b,2m+b,2m-b$ when $0<b<m$. Only the first lies in the input interval. The factor $(1-\chi(-1))(1-\chi(k))$ is four on $\mathcal C$ and zero elsewhere. Expand it and use character orthogonality. Taking both indices equal to 1 counts the characters. The triangle inequality proves the stability claim.

Every unit has exactly one representative of its four-element orbit in $U$. Multiples of $m$ are nonunits. Thus the transform is square on this support. When $q$ is a power of two, $\mathcal C$ consists exactly of the odd primitive characters. Indeed reduction to modulus $q/2$ has kernel $\{1,k\}$, and every proper divisor divides $q/2$. This orbit interpretation and the dimension statement are elementary observations accompanying the Lean identities.

## From the von Mangoldt function to actual pairs

Fix $X<m$ and take $w(n)=1$ for $3\le n\le X$. Elsewhere on $U$ its values can be arbitrary real numbers. Apply the transform to $f(n)=w(n)\Lambda(n)$. Given data $S_\chi$ with

$$
\frac4{\varphi(q)}\sum_{\chi\in\mathcal C}|S_\chi-A_\chi|<\frac{\log 3}4,
$$

let $D(a)$ be the real part of the inverse formula evaluated on $S$. For $a\in U$, $3\le a\le X$,

$$
D(a)>\tfrac34\log a\quad\Longleftrightarrow\quad a\text{ is prime}.
$$

At a prime, $\Lambda(a)=\log a$. At a proper prime power $p^j$ it is $(\log a)/j\le(\log a)/2$. At other composite numbers it is zero. In particular the decision needs no list of prime powers. If $q$ is a power of two, every odd number through $X$ is a unit. Include 2 explicitly, reject 0 and 1, and reject all even integers greater than 2. The same data now identify **every ordered pair** of primes of sum $N$ simultaneously for $0\le N\le X$.

The Lean declarations `Quarter.kernel`, `sector_size`, `exact_entry`, `stable_entry`, `detect` and `recover_all` prove the inversion, stability and pair-set assertions. The input condition is explicit. It describes a finite transform, which differs from the logarithmic samples in [OneSample.lean](OneSample.lean). Neither recovery theorem implies positivity of every even count.
