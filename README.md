# Goldbach spectra

[简体中文](README.zh-CN.md) · [Lean proof audit](check.log) · [Sampling and capacity](Capacity.md)

How much information about binary prime sums survives a smooth cutoff? The finite counting identity here holds separately for each even integer $N\ge4$. A positive lower bound for every $N$ remains open in this work.

## From arithmetic cohomology to a finite zero formula

[The two constructions and their proofs](Seams.md) extract the ordered representation count from disjoint arithmetic windows in the new OpenAI framework. Independently, for $q=2^s\ge64$, the nontrivial zeros through height $4s+44$ of just $q/8$ odd primitive characters recover **every pair** for all sums up to $q/12$. A common additive term disappears under projection. The [Lean](SeamCount.lean) [proofs](QuarterZeros.lean) handle the finite transfer, with the analytic estimates and cohomology inputs identified separately. [Interval certificates](sector-results.json) · [Reproduce](certify_sector.py)

## How many Fourier powers determine a count?

On odd positions below $N=2^a\ge8$, [one exact algebraic power](DyadicCounts.md) determines the ordered count for binary inputs of known size. Two suffice without that information, and for $N\ge32$ two are necessary even for presence or absence. For normalized measurements of fixed rows bounded by 1, errors $2^{-d_i}$ and population $2\le M\le N/4$, even the decision requires $\log_2\binom{N/4}{\lfloor M/2\rfloor}\le 2\sum_i(d_i+2)$. Prime masks satisfy the exact formulas. The lower bounds are for arbitrary bit sets.

[Free real or complex weights](FreeGuard.md) have different sharp thresholds. At $N=64$ real inputs need 16 powers. Adding the full extra half-window raises this to 34, even with adaptive choices and strict positivity. The last section connects this obstruction to positive interpolation.

[Lean recovery criteria](Recoverability.lean) · [Indispensable queries](PowerWitness.lean) · [Dyadic counts](DyadicPower.lean) · [Precision bound](PairPacking.lean) · [Integer checks](verify_powers.py)

## One conductor, logarithmically many periods

For sufficiently large $q=2^s$ and $1\le K\le 10^{-14}\log q$, [height $7/8$](HeightSevenEighths.md) at conductor $q$ suffices to recover every prime through $X=Kq$ and hence all ordered pairs of sum at most $X$. No zero location hypothesis is used. The [successive rounding algorithm](LogPeriod.md) costs $O(X/\log X)$ weighted sums, $O(X)$ aggregate bits and $O(X)$ zero evaluations including repetitions. It uses elementary divisibility checks through $(2X)^{1/8}$. The same height works with no preliminary sieve at higher cost. The theorem is asymptotic. The interval certificates cover the constants and the tests use synthetic moment errors.

[Lean localization and rounding](DyadicKernel.lean) · [Height certificate](verify_seven_eighths.log) · [Checks](verify_log_period.py) · [Which argument stops at a logarithm?](GapBoundary.md) · [A height obstruction for positive translations](TranslationLimit.md) · [Fourier error quantiles](FourierQuantiles.md) · [Effects of the sieve](SievedGains.md)

## Beyond a full period with zeros below height one

For sufficiently large $q=2^s$, take $X=Kq$ with $1\le K\le 10^{-12}\sqrt{\log q}$. The [new reconstruction](BeyondPeriod.md) uses **height $19/20$ at that single conductor**. Odd and even primitive characters separate the signs. Polynomial moments separate repeated residues. A preliminary divisibility filter through $(2X)^{1/8}$ gives $O(X/\log X)$ weighted sums and $O(X)$ aggregated bits in total. A second version omits the filter with a shorter range and a larger bit budget. These bounds are asymptotic.

[Lean moment and cost bounds](AliasMoments.lean) · [Finite tests with synthetic errors](verify_beyond.py) · [Sparse Fourier sampling](SparseFourier.md) · [Lower bound for arbitrary known supports](SparseObstruction.md) · [One common height-eight test](SparseGaussian.md)

## How low can the zeros be?

* **Height 3, with no GRH.** For $q=2^s\ge64$ recover all ordered pairs up to $q/8$ from the $q/8$ odd primitive characters. The [proof](HeightThree.md) centers the signed errors of two residue progressions and permits extra mean error $B/128$. [Lean decision rule](HeightThree.lean) · [247 root brackets](height-three.json) · [Independent replay](height_three.py)

* **Height 8, with no GRH.** For every $q=2^s\ge64$ the same $q/8$ characters recover all primes and ordered pairs through $q/8$. A [Gaussian test](Gaussian.md) introduces an inverse residue. A [two-equation decoder in Lean](Reflected.lean) removes it. [Interval checks](verify_gaussian.py) cover $q=64,128,256,512$ with [775 directly enclosed zeros](gaussian-results.json).
* **Below height 1.** [Positive translates](GaussianBarrier.md) give height $19/20$ through $q/2^{20}$ for $s\ge6000$. A harmonic-measure bound rules out height at most $0.64$ under the stated polynomial growth and uniform absolute tail requirements. [Constant checks](verify_band.py)
* **Fewer characters.** To recover through $q$, [one real test](Aliasing.md) needs $O(q/\log q)$ characters, height $O(\log q)$ and $O(\log q)$ bits per packet. The lower bound is for independent binary labels. [Finite decoding checks](verify_alias.py)

## Moving intervals and local restrictions

The [two translated spectra](ShiftedGoldbach.md) give a uniform second moment for a rational phase and intervals chosen separately for each target. With the Dirichlet case of [OpenAI, Theorem 1.1](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Artin-holomorphy-and-positive-interpolation-December-25-2026/paper.pdf), thirteen public comparisons hold outside $O(\sqrt X\log^C X)$ targets, and four neighbours of a single pair can be sifted up to a power of $N$ outside $O_\epsilon(X^{1/2+\epsilon})$ targets. A second route to the comparisons uses a larger exceptional set. [Circle estimate in Lean](Shifted.lean) · [Exact local identity](Matched.lean) · [Arithmetic checks](verify_shifted.py)

The [sharp denominator threshold](Resonance.md) extends the formula to every fixed real frequency by choosing a nearby rational. For the original rational main term, denominators up to $X^{3/4-\epsilon}$ are admissible under the same hypothesis. For every fixed $B$ the range $X^{3/4}/(\log X)^B$ fails **unconditionally**. A primorial product gives the transition including the endpoint. [Local mean square and nearby fractions in Lean](Resonance.lean) · [Exact checks](verify_resonance.py)

## What can a Goldbach summand generate?

Put $A=\{p-1:p,\ N-p\ \text{prime}\}$. For any fixed $B>0$, outside $O_B(X/\log^B X)$ even $N\in[X,2X]$, the [set of values $ab+c$](PredecessorExpansion.md) differs by $o(N^2)$ integers from the allowable classes through $N^2$. If $3\mid N$ these are the even numbers. If $N\equiv1,2\pmod3$, these are respectively the classes $2,0\bmod6$. This gives densities **1/2 and 1/6**. A logarithmic phase estimate with the frequency chosen separately for each target bridges the scales $N$ and $N^2$.

The same exceptional count allows [ratios and multiplicative collisions](Predecessor.md), a [joint Erdős–Kac law for both shifted endpoints](Kac.md), [geometric progressions of gaps and rough complements](PacketModel.md), and [three bounds for radicals on every coprime splitting](Radicals.md). These and [the seven simultaneous tests](Contact.md) reach the numerical thresholds of 19 linked questions **on a density-one set**. None of these deductions needs GRH. [Finite expansion and moment identities](PrimeExpansion.lean) · [Ratio reductions](Predecessor.lean) · [Packet checks](verify_packets.py) · [Inversion checks](verify_sumproduct.py)

## Quadratic residues of the summands

[An exact rank test](ResidueWindow.md) includes prime-power lifts and the contribution of a prime equal to the modulus. For almost all even $N$, every shift of a square-root window for $p(N-p)\bmod q$ has the expected count to any fixed relative accuracy, apart from $O_\epsilon(\sqrt Q)$ primes per block $q\in[Q,2Q)$ in $[N^{1/4},\sqrt N]$. The [sieve proof](WindowSieve.md) attains the right order for large reflected subsets and explains the distinction from the entire sample. [Lean rank and lifts](ResidueWindow.lean) · [Finite sieve estimates](ResidueBudget.lean) · [Rank checks](verify_residue.py) · [Moment checks](verify_budget.py)

## Several tests on the same Goldbach pair

For almost every even target one can impose squarefree conditions on both predecessors, sieve four neighbours and avoid square divisors of the product minus one, **all on the same central pairs**. [The joint estimate](Contact.md) and [three pair-energy expansions](PairEnergy.md) allow a common exceptional set of size $O_A(X/\log^A X)$ in $[X,2X]$ for any fixed $A$. The exact laws at moduli 2, 3 and 4 under the stated divisibility conditions, and the [parabolic identity](PairEnergy.lean), hold even on the exceptional set. [Arithmetic](Contact.lean) · [Finite sieve](ContactSieve.lean) · [Checks](verify_contact.py)

## Prime squares in Schemmel's inverse problem

**No prime square is a record for any order $r\ge1$.** This proves [Defant's Conjecture 1 (2015)](https://math.colgate.edu/~integers/p18/p18.pdf#page=8). The [proof](DefantSquare.md) constructs a larger semiprime with no greater cost. Both the [prime interval lemma](DefantPrime.lean) and the [universal theorem](DefantSquare.lean) are proved in Lean. Higher powers were already excluded in the original paper. [Cross-check](verify_defant.py)

## The largest prime of a sparsely totient integer

[Proof and generalization](PrimeCap.md) · [Deterministic exchanges](CubeSwitch.md) · [Equal sums](Switches.md) · [Fourier argument](RecordCount.md) · [Arithmetic checks](verify_cap.py)

The limit points of $P_1(n)/\log n$ form $[1,2]$. For fixed $R=n/\operatorname{rad}(n)$ the interval is $[1,1+1/R]$. The second largest prime factor and the smallest missing prime both have ratio tending to 1. This yields (A.2) and (A.3) of [Masser and Shiu (1986)](https://msp.org/pjm/1986/121-2/pjm-v121-n2-p11-s.pdf#page=19) without their additional hypothesis on balanced semiprimes. These are paper proofs with [finite Lean checks](PrimeCap.lean) including a reduction to two explicit totient comparisons.

The [limits of all ordered repeated prime factors](RepeatSpectrum.md) form an infinite simplex after logarithmic normalization. It is possible that $R\sim\log n$ but every fixed normalized coordinate tends to zero. The note also classifies the joint limits by exact multiplicity. [Finite inequalities, limits and the $\ell^1$ distance in Lean](RepeatBudget.lean)

## How many genuine records occur near a primorial?

The [lower bound](RecordLowerPairs.md) gives $\log F(x)\gg(\log\log x/\log\log\log x)^2$ for Euler records. In particular the count eventually exceeds every fixed power of $\log x$. A [finite Gram-matrix criterion](RecordGram.lean) is proved in Lean, including the passage from a nearby product to an actual record. The sieve and asymptotic estimates are on paper. [Exact example with 403 possible supports](verify_gram.py)

An [upper bound by order reversal](VCBounds.md) gives $\log F(x)\ll(\log x)^{0.246}$ using the Baker–Harman–Pintz short-interval estimate. The note also derives exponents $0.244$ with Li's lower count and $0.237$ with classical RH. The [exchange and finite support bound](VCExchange.lean) and [denominator comparison](Harmonic.lean) are checked in Lean. The Fourier argument is on paper.

## The cube of the largest prime factor

**The cube of the largest prime never divides a record, at any order.** The [unconditional proof](DEFANT-CUBE-UNCONDITIONAL.md) of [Defant's Conjecture 2](https://math.colgate.edu/~integers/p18/p18.pdf#page=12) gives more for $p\ge3\cdot10^9$. The product of all repeated factors $n/\operatorname{rad}(n)$ is then less than $p^2$. A short interval containing both present and missing primes makes the exchanges possible. The [Lean proof](DefantWindow.lean) exposes two external inputs, the [analytic construction](DEFANT-CUBE.md) with the new interval argument and the [finite check](check_defant_cube.cpp). [Numerical bounds](verify_defant_window.py) · [Independent route using RH](DEFANT-CUBE-RH.md) · [Shorter prime-product intervals](PRIME-PRODUCT-WINDOWS.md)

## Which products are records?

For primes $5\le p<v$, the primorial through $v$ with $p$ removed is a record if $(v-p)^2<2(p-1)$. [Square window](Holes.md) · [Lean](SquareWindow.lean) · [5,459,732 certified pairs](verify_square.py)

A [separating polynomial](Holes.md) gives a record after prescribed omissions from a primorial. A [second exact test](EqualCountRecord.lean) covers a whole interval with the same number of prime factors, with [matching local counting estimates](RecordLocalScale.md) on paper. For Schemmel records, the [sharp exponent criterion](DEFANT-SHARP.md) gives a record whose largest prime $p>r$ occurs twice exactly when the next prime is greater than $p+r$. [Complete Lean proof](DefantSharp.lean)

## A sharp boundary and a three-prime counterexample

For a prime $v$ let $l$ be the previous prime and omit $5\le p\le l$ from the primorial through $v$. Suppose $v-p<p-1$. The [sharper test](FixedPrimeWindows.md) gives a totient record if $(v-p)(l-p)<2(p-1)$. At equality it fails **exactly when $l+(v-p)+2$ is prime**. [Complete Lean proof](PrimeBoundary.lean) · [Finite tests at 3,113,843 starts](verify_gap_endpoints.py)

The [square condition for one or two deletions](GapRigidity.md) has a [formal counterexample with three deletions](ThreeGaps.lean) at $v=826957$. The same paper derives exceptional counts for two questions on consecutive primes. The exceptional set has size $O_\epsilon(X^{0.07+\epsilon})$ using a published prime-interval estimate and its computation. Both all-start assertions remain open.

## A negative answer to a sum-product question

Can $x+y$ and $xy$ both be sparsely totient? **No.** This answers [Das, Eyyunni and Patil, Question 8](https://arxiv.org/pdf/1907.09923#page=20) for their full set $N_1$. The [complete Lean proof](SumProduct.lean) gives a stronger obstruction for any two records. The key quantity $xy/\operatorname{rad}(xy)$ would have to be both below 2310 and at least 2310. [Proof in five sections](SumProduct.md) · [Independent finite checks](verify_sum_product.py)

## Infinitely many values in the third prime window

For the second part of [Question 7 in the same paper](https://arxiv.org/pdf/1907.09923#page=20), the answer is **yes**. The set $Y_3$ is infinite. [The original proof](ThirdWindow.md) gives $O(X^{2/3})$ exceptional starting primes through $X$, improved to $O(\sqrt X)$ by the [square window](Holes.md#a-square-window-for-one-omission). [Lean](ThirdWindow.lean) proves infinitude and a finite bound before dyadic summation. The first part, about every starting prime for $Y_2$, remains open in this work.

## A related counting result

How many times does the cheapest full family change? [Counting sparsely totient integers](SparseTotient.md) proves in Lean that even a single necessary comparison leaves at most $\exp(O(\sqrt{\log x/\log\log x}))$ candidates through $x$. This sharpens the bound in Masser and Shiu's Theorem 4 and applies to the distinct values of an extremal density for admissible tuples. [The final Lean theorem](SparseCount.lean) uses only Mathlib and this repository. A [matching lower bound on paper](SharpComparison.md) applies to the larger comparison class. [Exact enumeration](verify_sparse.py) gives 150 records among 278 local candidates through one million.

## Results and dependencies

| Question | Result | Evidence |
| --- | --- | --- |
| Can one set of data recover many sums? | One principal logarithm $\log L(2,\chi)$ per character recovers every ordered pair up to $q/2$ for a power of two $q$. Mean absolute input error $1/(4q^2)$ is allowed. | [Full Lean proof and interval checks](ONE-SAMPLE.md) |
| Can the whole period be used? | For any $q>X$ recover all sums through $X$ from $\varphi(q)$ samples, the factors of $q$ and a square check. A constructive choice uses $o(X)$ samples, within a factor tending to 1 of the minimum over these moduli. | [Full interval and counterexample](FULL-RESIDUES.md) · [Modulus selection](SmoothModulus.md) |
| What if we increase the evaluation point? | Any modulus works with a sufficiently large integer argument and a precision budget. At modulus 1 a single principal logarithm of $\zeta(2X+1)$ suffices at a cost of order $X\log X$ bits. | [Lean proof and interval checks](HIGH-SAMPLES.md) |
| What survives on the original Li–Liu window? | Two families of odd characters cancel the common diagonal. For the fixed smooth weight a height of order $(\log\log N)^2$ suffices to transfer a specified critical-line gap, conditional on that lower-height gap. | [Odd moments](Energy.md) · [New cutoffs and assumptions](FixedWindow.md) |
| How do missing rows affect a Gram determinant? | In a family of mixed Vandermonde blocks the zero order separates repeated nodes from the loss due to too few rows. | [Matrix formula and stability](LocalRank.md) |
| Can we restrict to odd primitive characters? | At $q=4m$ a quarter of the characters recover a compact von Mangoldt transform on the first quarter of the period. These are exactly the odd primitive characters for a power of two. | [Finite Lean proof](Quarter.md) |
| How far up the zero lists do we need to go? | For one even $N$ use actual zeros through $24(\lceil\log_2(2N)\rceil+6)$, local corrections and one midpoint bit. A linear map removes all higher prime powers. | [Analytic proof and interval checks](FiniteHeight.md) · [Lean from the raw error bound](PowerFilter.lean) |
| What does positive interpolation control? | General labelled tests of fixed mass and fixed zero energy can still realize arbitrary coherent sums with conjugation symmetry. | [Paper argument using the new preprint](PositiveBoundary.md) |
| How uniform are the summands? | A relative Gram determinant has an explicit first correction for almost all even integers, uniformly through any fixed power of $\log N$. Three values of the regularized potential control two further statistics. | [Analytic proof with exceptional set](Comparison.md) · [Conditional Lean implications](Profiles.md) |

The recovery statements specify different inputs. The prime-pair sets need not be supplied to the algorithms. No computational advantage over a sieve is claimed.

## Exact counts with room to smooth

Write $R(N)$ for the number of **ordered** prime pairs with sum $N$. Take real weights with $w(p)=1$ for primes up to $N$. For a Dirichlet character modulo $2N$ put

$$
S_\chi=\sum_{\substack{2p<3N,\ p\ \mathrm{prime}\\(p,2N)=1}}w(p)\chi(p).
$$

[DoubledGoldbach.exact_count](DoubledGoldbach.lean) proves

$$
R(N)=\mathbf 1_{\mathbb P}(N/2)
+\frac{1}{\varphi(2N)}\sum_{\chi\bmod 2N}\Re\chi(N-1)\,|S_\chi|^2.
$$

* **Why double the modulus?** On odd residues multiplication by $N-1$ sends $p$ to $N-p$ modulo $2N$. Orthogonality selects sums congruent to $N$ modulo $2N$. The next possible sum is $3N$, outside the support. The weight can taper over the extra half-interval without changing the count.
* **Why add the midpoint?** Distinct prime summands are units. The repeated prime divides $N$. For $N=10$, the signed energy counts $(3,7)$ and $(7,3)$, and the bit restores $(5,5)$.
* **How accurate must the data be?** If $|w|\le1$ on the sample and the mean squared error of the complex inputs is at most $1/(64N)$, the result differs from $R(N)$ by at most $25/64$. Round to the nearest integer. See `stable_count` and `threshold_iff`.

Direct prime summation is one way to generate the spectral data. The identity alone gives no speedup.

## From sampling to a determinant

[Capacity.norming_capacity](Capacity.lean) turns a polynomial sampling bound on a finite set into a lower bound on its Vandermonde product. Applied to normalized Goldbach summands, a sampling bound through degree $(\log N)^3$ gives the requested capacity bound even through size $(\log N)^3+1$. [The proof](Capacity.md) states the arithmetic hypothesis explicitly.

## Reproduce

Install Lean via [elan](https://github.com/leanprover/elan). The toolchain and Mathlib revision are pinned. From the repository root run

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean
```

The [audit](Audit.lean) lists the key declarations. The [recorded output](check.log) includes SHA-256 hashes of the Lean files. Axioms are checked separately from the hypotheses in each theorem type.

## Context and credit

Jiamin Li and Jianya Liu use character parity to extract a weighted prime correlation in [their projection method](https://mrc.sdu.edu.cn/english/info/1018/1544.htm). The questions about reconstruction and relative volumes were also motivated by [OpenAI's December 25 manuscripts](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/history.md). The finite proofs use Mathlib and require neither BSD nor GRH. The two arithmetic prompts in [Capacity.lean](Capacity.lean) come from the [Goldbach research platform](https://www.goldbach.tech/), with links and statement hashes in the note.

Developed with AI assistance. [Apache-2.0](LICENSE).
