# A lower bound for stable Fourier sampling with known support

Let $N=2^s$. Use $\widehat y(j)=\sum_{t\bmod N} y(t)e^{2\pi ijt/N}$.
The set $S$ of possible signal coordinates is given to the sampler.
The measured signal is $y=z+e$ with $z$ supported on $S$ and
$\|e\|_\infty\le1$. The selected Fourier coefficients of $y$ may
be read exactly. A decoder is required to approximate $z$ in maximum
norm in the worst case over these complex signals and errors.

**Theorem.** For $s\ge8$, set $k=\lfloor N/\log N\rfloor$
with a natural logarithm. There is an explicit $S$ of size $k$ such
that, for **every** choice of $1\le M<N$ measured indices and **every**
decoder, its worst-case error is at least
$$
 \boxed{\displaystyle \left(1-\frac MN\right)\frac NM\,\sqrt L},
 \qquad
 L=\left\lfloor\frac{s}{\lceil2\log_2 s\rceil}\right\rfloor .
 \tag{1}
$$
In particular, if $M=O(k)$ this is
$\Omega((N/k)\sqrt{\log k/\log\log k})$. Even for known support, the factor
multiplying $N/k$ cannot be bounded by a universal constant. This
narrows the gap with the [upper bound](SparseFourier.md), which has
a factor $O(\log k)$. It does not prove that the full logarithm is
necessary. The obstruction applies also to nonlinear decoders and
to deterministic adaptive queries by using the sequence of indices
queried when all answers are zero.

The statement concerns a worst-case support. The arithmetic cover in
[the prime application](SparseGaussian.md) is a particular set, and
the true arithmetic errors satisfy additional constraints. No lower
bound for recovering primes is implied here.

## 1. An explicit universal support

Use the dyadic specialization of the binary-block construction in
[Alon, Bukh and Sudakov, Theorem 2.1](https://arxiv.org/pdf/0711.1604#page=6).
Say that $S$ contains all patterns of size $L$ if every subset of
$\mathbb Z/N\mathbb Z$ of size at most $L$ has a translate contained
in $S$. Put $d=\lceil2\log_2 s\rceil$ and $L=\lfloor s/d\rfloor$.
Write a residue using $s$ binary digits. Take $S_0$ to consist of
residues having an all-zero block among the first $L$ disjoint blocks
of $d$ digits, starting with the least significant block. Its size is
at most $LN/2^d\le N/(sd)\le k$ for $s\ge8$. Pad it to $k$ by
adding the first unused residues.

Given $t_1,\ldots,t_h$, $h\le L$, construct the common translate
$a$ from low to high blocks. At step $j$ specify block $j$ of $a$
so that block $j$ of $a+t_j$ is zero. The incoming carry is already
known, and later blocks cannot disturb the earlier ones. Set the
unused digits to zero. Then $a+t_j\in S_0$ for every $j$. This proves
the pattern property directly.

## 2. A short vector with a small projection off its support

Let $\Omega$ be any set of $M$ measured indices in the cyclic group.
Start with $p=\mathbf 1_{\{0\}}$, $U=\{0\}$, and write
$$
 P(t)=\sum_{j\in\Omega}\widehat p(j)e^{-2\pi i jt/N},
 \qquad \mathcal E=\sum_{j\in\Omega}|\widehat p(j)|^2.
$$
Initially $\mathcal E=M$. As long as there is some $b\notin U$ with
$|P(b)|>M/\sqrt L$, set
$$
 p\ \longleftarrow\ p-\frac{P(b)}{M}\mathbf 1_{\{b\}},\qquad
 U\ \longleftarrow\ U\cup\{b\}.
$$
Recompute $P$ and $\mathcal E$ after the update. By orthogonal projection
against the vector $(e^{2\pi i jb/N})_{j\in\Omega}$ of squared norm
$M$, the energy drops by exactly $|P(b)|^2/M>M/L$.
There are therefore fewer than $L$ updates. At termination
$$
 \begin{aligned}
 &p(0)=1,\qquad \operatorname{supp}p\subseteq U,\quad |U|\le L,\\
 &|P(0)|\le\sqrt{M\mathcal E}\le M,\qquad
       |P(t)|\le M/\sqrt L\quad(t\notin U).
 \end{aligned} \tag{2}
$$
No condition on $P$ at the other points of $U$ is needed. In
particular there is no need to control the correlations at earlier
selected indices when adding another coordinate.

## 3. Indistinguishable inputs

Translate $U$ to $a+U\subseteq S$. Define
$$
 y(t)=p(t-a)-P(t-a)/N .
$$
Its Fourier coefficients vanish on $\Omega$ by inversion. Put
$z=\mathbf1_S y$ and $e=\mathbf1_{S^c}y$. By (2),
$$
 \|e\|_\infty\le M/(N\sqrt L),\qquad
 |z(a)|=|1-P(0)/N|\ge1-M/N .
$$
Multiplying both components by $N\sqrt L/M$ gives an admissible input,
as does its negative. The two inputs give identical zero data. Their
target vectors differ by at least twice the right side of (1) at
coordinate $a$, so one error is at least that large.
The argument works even when the errors must vanish on $S$.
For deterministic adaptive queries, take $\Omega$ to contain the
indices on the zero-response path, padding to $M$ if needed. Both
constructed inputs follow precisely that path.

The explicit $L$ in (1) is asymptotic to $\log N/(2\log\log N)$.
For other densities one can take any $L,d$ from §1 with
$L=\lfloor s/d\rfloor$ and $LN/2^d\le k$. For example, for $k$ a
fixed fraction of $N$ the same growth in $\sqrt L$ is necessary
even when $M$ is a larger fixed fraction of $N$ strictly below $N$.

## 4. Other support sizes and nonnegative data

For a general cyclic group of order $N$, the support construction in
§1 can be replaced by [Alon, Bukh and Sudakov, Theorem 1.3(a)](https://arxiv.org/pdf/0711.1604).
They obtain a set containing all translated patterns of size $L$
of cardinality at most $72 N^{1-1/L}$. Thus for sufficiently large
$N$ and $1\le k<N$ we can take
$$
 L=\left\lfloor\frac{\log N}{\log(72N/k)}\right\rfloor
$$
whenever this is positive. The proof of (1) in §§2–3 requires only
this translation property, so the same lower bound holds with this
choice of $L$. For $k$ a fixed positive fraction of $N$ this improves
the factor to order $\sqrt{\log N}$. The universal-set construction
is prior work. Its role here is to place the support of a short vector
chosen *after* the set of Fourier measurements is known.

For nonnegative real amplitudes and nonnegative ambient errors
supported off $S$, fix $1\le M<N/2$. A lower bound is
$$
 \left(1-\frac{2M}{N}\right)\frac{N\sqrt L}{4M}.
 \tag{3}
$$
To show it for deterministic adaptive queries as well, put
$\alpha=N\sqrt L/(4M)$. Run the decoder on the baseline
$2\alpha\,\mathbf1_S+\frac12\mathbf1_{S^c}$. Include the queried
indices and their negatives in a symmetric set $\Omega$ of size
$M'\le2M$ (use $\{0\}$ if there were no queries). The construction
of §2 for this set gives real vectors, since the projection preserves
reality. At every update $|P(b)|\le M'$ by Cauchy–Schwarz and the
energy bound. Each new coordinate is used once, so $\|p\|_\infty\le1$.
Consequently the vectors in §3, before scaling, satisfy
$\|z\|_\infty\le2$ and $\|e\|_\infty\le 2M/(N\sqrt L)$.
Perturb the baseline by $\pm\alpha(z+e)$. Both signals remain
nonnegative, both errors lie between zero and one, and the answers on
the chosen path remain unchanged. Their separation at $a$ proves (3).

## 5. Finite checks

[verify_obstruction.py](verify_obstruction.py) checks the block
translation, the projection update and the error constraints for
three concrete sets of consecutive measured indices. For $N=1024$
it recomputes every measured coefficient directly. The first two
examples use the general block construction with $d=3$. The last
one also checks the specified $d$ and the padding to size $k$ in (1).
An interval FFT verifies residuals below $2^{-90}$ at all 10,472
measured frequencies in the three examples. The [output](verify_obstruction.log) is from 160-bit Arb arithmetic.
These are finite illustrations. The quantified adversarial result is
proved above.

~~~sh
python -m pip install python-flint==0.9.0
python -B verify_obstruction.py > verify_obstruction.log
~~~
