# From polynomial sampling to Vandermonde capacity

[Lean source](Capacity.lean) · [Compiler and axiom report](check.log)

**Pointwise transfer theorem.** Let $S$ be any finite set of labels and let $g:S\to\mathbb R$ be any coordinates. Suppose every real polynomial $P$ of degree less than $d$ satisfies

$$
\max_{u\in[0,1]} |P(u)| \le 2\max_{x\in S}|P(g(x))|.
$$

Then there is a subset $T\subseteq S$ of size $d$ with

$$
\prod_{i\in T}\prod_{j\in T\setminus\{i\}} |g(i)-g(j)|\ \ge\ 4^{-d(d-1)}.
$$

For $d=0$ take the empty set without any hypothesis. For $d>0$ the constant polynomial already requires a sample. The formal statement uses witnesses instead of maxima, so it also covers the empty case.

**Construction.** Start with any sample. Given $k\ge1$ selected labels $T_k$, let $P_k(u)=\prod_{y\in T_k}(u-g(y))$. The rescaled polynomial $Q_k(t)=2^kP_k((1+t)/2)$ is monic. The Chebyshev leading coefficient bound implies $\|Q_k\|_{\infty,[-1,1]}\ge 2^{1-k}$. Thus $\|P_k\|_{\infty,[0,1]}\ge2\cdot4^{-k}$. Sampling supplies a new label with $|P_k(g(x))|\ge4^{-k}$. All old coordinates give zero. Inserting that label multiplies the ordered product by $|P_k(g(x))|^2$ because both orientations occur. Multiplication over $1\le k<d$ gives the stated bound. This also constructs nested choices. No assumption about the distribution of the samples enters the argument.

**Application.** At fixed even $N$ let $S$ be all $1\le p<N$ for which $p$ and $N-p$ are prime and $g(p)=p/N$. Write $L=\log N$. The [polynomial norming task](https://www.goldbach.tech/?lang=en&lemma=L-goldbach-alpoge-research-polynomial-norming-set) supplies sampling with loss $1+1/L$ through degree $L^3$. For $L\ge1$ the theorem covers every integer $0\le d\le L^3+1$, including the whole interval $L\le d\le L^2$ of the [Fekete capacity task](https://www.goldbach.tech/?lang=en&lemma=L-goldbach-alpoge-research-fekete-reflected-capacity).

The independent Lean file proves the finite theorem and the implication between the exact two task statements. The all-even arithmetic sampling premise remains open in this work. This is a support result.

**Reproduction.** Use Lean 4.36.0 with Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. From a project with that manifest run

```sh
lake env lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false --tstack=131072 Capacity.lean
```

The proof uses [Mathlib's Chebyshev extremal theorem](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Chebyshev/Extremal.lean#L194-L212). All six reports use only `propext`, `Classical.choice` and `Quot.sound`. The last theorem is explicitly an implication. Its two task definitions have the following SHA-256 values for the UTF-8 text after `:= `.

| Statement | SHA-256 |
| --- | --- |
| `normingPrompt` | `2136dc8a906c79e1dca5311c9105032884ccb5e29a950c88d9deeafa04f9d062` |
| `capacityPrompt` | `60d92cc95e018f9ba04970c794572c463bd32229faba33e3a7f380807c957102` |

Original code and note released under the [Apache License 2.0](https://www.apache.org/licenses/LICENSE-2.0).
